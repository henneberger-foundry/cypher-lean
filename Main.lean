import CypherLean.Frontend
import CypherLean.Render
import CypherLean.Sql.Portable
import CypherLean.Sql.RenderDml
import CypherLean.MappedResults
import CypherLean.TemporalResults
import CypherLean.Cypher.Parser
import CypherLean.Cypher.Snapshot
import CypherLean.SExpr
import CypherLean.Optimize.Cost
import CypherLean.Optimize.SkewRewrite
import CypherLean.Optimize.StreamSkewSalting
import CypherLean.Materialize.StreamStateOpt
import CypherLean.Materialize.StreamStatOpt
import CypherLean.Materialize.StreamWorkloadOpt
import CypherLean.Materialize.StreamWindowAndAntiOpt
import Lean.Data.Json
import CypherLean.Optimize.QueryEquiv
import CypherLean.Optimize.PgLint
import CypherLean.Sql.PgLower
import CypherLean.Materialize.RenderPlainPg
import CypherLean.StreamSql
import CypherLean.UnifiedIR

open CypherLean
open CypherLean.Cypher

private def readInput : IO String := do
  let stdin ← IO.getStdin
  let mut input := ""
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    input := input ++ line
  pure input

private def errorWire (key msg : String) : WireValue := WireValue.mkObj [(key, toWire msg)]

private def scenario (msg : WireValue) : WireValue := Id.run do
  let parse := fun j => j.getStr? >>= Cypher.parseWire
  let setup ← match ((Wire.arr msg "setup").toOption.getD #[]).mapM parse with
    | .ok setup => pure setup
    | .error e => return errorWire "setup_error" e
  let query := (Wire.str msg "query").mapError (fun e => Cypher.SyntaxFailure.mk "UnexpectedSyntax" e) >>=
    Cypher.parseWireDiagnostic
  match query with
  | .error e => return WireValue.mkObj [("parse_error", toWire e.message), ("parse_error_code", toWire e.code)]
  | .ok query =>
    let controls ← match ((Wire.arr msg "controls").toOption.getD #[]).mapM parse with
      | .ok controls => pure controls
      | .error e => return errorWire "setup_error" e
    match Cypher.specRun (WireValue.mkObj [("setup", .arr setup), ("query", query),
        ("controls", .arr controls), ("observe_writes", (Wire.opt msg "observe_writes").getD (.bool false)),
        ("seed", (Wire.opt msg "seed").getD (toWire (0 : Nat))),
        ("params", (Wire.opt msg "params").getD .null),
        ("procedures", (Wire.opt msg "procedures").getD .null)]) with
    | .ok result => return result
    | .error e => return errorWire "error" e

private def specReply (msg : WireValue) : WireValue :=
  match Wire.str msg "op" with
  | .ok "scenario" => scenario msg
  | .ok "ast" =>
    match Wire.str msg "query" >>= Cypher.parseWire with
    | .ok ast => WireValue.mkObj [("ast", ast)]
    | .error e => errorWire "parse_error" e
  | _ => errorWire "error" "unknown op"

private def specServer : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    unless line.trim.isEmpty do
      let reply := match SExpr.decode line with
        | .ok msg => specReply msg
        | .error e => errorWire "error" e
      stdout.putStrLn (SExpr.encode reply)
      stdout.flush

private inductive Emit where
  | ast | explain | graph | ir | sql
  deriving BEq

private structure CliOptions where
  emit : Emit := .ir
  language : GraphIR.Language := .cypher
  params : WireValue := WireValue.mkObj []
  reportStage : Bool := false
  exactTemporalResults : Bool := false
  /-- Let Lean fold closed temporal expressions into constants in native SQL. -/
  fold : Bool := true
  procedures : List Cypher.TableProc := []
  dialect : Sql.Dialect := .postgres
  /-- Optional statistics: they choose among plans proved to return the same rows. -/
  statistics : Statistics := {}
  statisticsPath : Option String := none
  /-- Apply formally verified data-skew rewrites (`nullSkewJoinFilter`, `skewAggSplit`, `skewJoinSplit`). -/
  skewRewrite : Bool := false

private def parseLanguage (name : String) : Except String GraphIR.Language :=
  match name.toLower with
  | "cypher" => pure .cypher
  | "gremlin" => pure .gremlin
  | "sparql" => pure .sparql
  | "gql" => pure .gql
  | _ => throw s!"unknown query language {name}"

private def options : List String → CliOptions → Except String CliOptions
  | [], opts => pure opts
  | "--lean-frontend" :: rest, opts => options rest opts
  | "--lang" :: name :: rest, opts => do
    let language ← parseLanguage name
    options rest { opts with language }
  | "--emit" :: format :: rest, opts => do
    let emit ← match format with
      | "ast" => pure .ast | "graph" => pure .graph | "explain" => pure .explain
      | "ir" => pure .ir | "sql" => pure .sql
      | _ => throw s!"unknown output format {format}"
    options rest { opts with emit }
  | "--params" :: raw :: rest, opts => do
    let parsed ← SExpr.decode raw
    let .obj fields := parsed | throw "--params must be a (map ...) expression"
    let params := (WireValue.foldFields fields) (fun acc k v => acc.setObjVal! k v) opts.params
    options rest { opts with params }
  | "--dialect" :: name :: rest, opts => do
    let some dialect := Sql.Dialect.ofString? name | throw s!"unknown SQL dialect {name}"
    options rest { opts with dialect }
  | "--no-fold" :: rest, opts => options rest { opts with fold := false }
  | "--skew-rewrite" :: rest, opts => options rest { opts with skewRewrite := true }
  | "--statistics" :: path :: rest, opts => options rest { opts with statisticsPath := some path }
  | ["--lang"], _ => throw "missing value for --lang"
  | ["--statistics"], _ => throw "missing value for --statistics"
  | ["--dialect"], _ => throw "missing value for --dialect"
  | ["--emit"], _ => throw "missing value for --emit"
  | ["--params"], _ => throw "missing value for --params"
  | arg :: _, _ => throw s!"unknown argument {arg}"

private def astTag (k : String) (fields : List (String × WireValue)) : WireValue :=
  WireValue.mkObj (("k", toWire k) :: fields)

private partial def paramExpr (j : WireValue) : WireValue := Id.run do
  let lit k v := astTag "lit" [("v", astTag k [("v", v)])]
  match j with
  | .null => return lit "null" .null
  | .bool _ => return lit "bool" j
  | .num n => return if n.exponent == 0 then lit "int" (toWire (toString n.mantissa)) else lit "float" j
  | .str _ => return lit "string" j
  | .arr xs => return astTag "list" [("items", .arr (xs.map paramExpr))]
  | .obj fields =>
    if let [(key, .str value)] := (WireValue.foldFields fields) (fun xs k v => (k,v) :: xs) [] then
      let temporal := ["$date", "$datetime", "$localdatetime", "$time", "$localtime", "$duration"]
      if temporal.contains key then
        let name := String.mk (key.toList.drop 1)
        let name := if key == "$datetime" && !value.endsWith "Z" && !value.contains '[' &&
            !(value.toList.drop 10).any (fun c => c == '+' || c == '-') then "localdatetime" else name
        return astTag "fn" [("name", toWire name), ("distinct", toWire false),
          ("args", .arr #[lit "string" (toWire value)])]
    let entries := (WireValue.foldFields fields) (fun acc k v => acc.push (WireValue.arr #[toWire k, paramExpr v])) #[]
    return astTag "map" [("entries", .arr entries)]

private partial def bindParams (params : WireValue) (j : WireValue) : Except String WireValue := do
  match j with
  | .arr xs => return .arr (← xs.mapM (bindParams params))
  | .obj fields =>
    if (Wire.str j "k").toOption == some "param" then
      let name ← Wire.str j "name"
      let .ok v := Wire.field params name | throw s!"unbound parameter ${name}"
      return paramExpr v
    (WireValue.foldFields fields) (fun acc k v => do
      let obj ← acc
      pure (obj.setObjVal! k (← bindParams params v))) (pure (WireValue.mkObj []))
  | _ => pure j

private def compileAst (opts : CliOptions) (m : Mapping) (ast : WireValue) : Except String String := do
  let context (stage message : String) := if opts.reportStage then s!"{stage}: {message}" else message
  let bound ← (bindParams opts.params ast).mapError (context "parameters")
  let loweredAst := if opts.exactTemporalResults then packExactTemporal m bound else bound
  let params ← Wire.params opts.params
  let plan ← (elaborateCypher m loweredAst opts.procedures params (if opts.reportStage then some ast else none)).mapError (context "elaboration")
  if opts.emit == .graph then return SExpr.encode (toWire plan)
  if opts.emit == .explain then return reprStr plan.root
  let request : Request := ⟨plan, m⟩
  opts.statistics.validate m
  let choice := opts.statistics.planChoice m
  let applySkew (q : Sql.Query) : Sql.Query :=
    if opts.skewRewrite then Sql.skewRewriteQuery opts.statistics {} q else q
  -- Native SQL: the first lowering whose IR the portable renderer accepts.
  let portable (d : Sql.Dialect) : Except String String := do
    let render := fun sql => (Sql.renderPortable d m (applySkew sql) opts.fold).mapError (context "render")
    let lowerings := [compileChosenUnchecked request choice, compileMappedResults request choice]
    -- Report the first render refusal, else the last lowering error (as `<|>` did).
    let mut refused := none
    let mut lowerError := "no lowering"
    for lowered in lowerings do
      match lowered with
      | .error e => lowerError := context "lowering" e
      | .ok sql =>
        match render sql with
        | .ok text => return text
        | .error e => if refused.isNone then refused := some e
    throw (refused.getD lowerError)
  -- Without exact temporal transport, PostgreSQL also uses the shared renderer for
  -- queries inside its profile, so no temporal value is folded by Lean.
  if opts.emit == .sql && opts.dialect == .postgres && !opts.exactTemporalResults then
    if let .ok sql := portable .postgres then
      return sql
  if opts.emit == .sql && opts.dialect != .postgres then
    return ← portable opts.dialect
  let useExactCarrier := opts.exactTemporalResults && (loweredAst != bound ||
    m.hasJsonColumns)
  let lowered := if opts.emit == .sql && useExactCarrier then
      compileMappedResults request choice <|> compileChosen request choice
    else match compileChosen request choice with
      | .ok sql => .ok sql
      | .error error =>
        if opts.emit == .sql then
          match compileMappedResults request choice with
          | .ok sql => .ok sql
          | .error mapped => .error s!"{error} (mapped PostgreSQL: {mapped})"
        else .error error
  let sql := applySkew (← lowered.mapError (context "lowering"))
  if opts.emit == .sql then
    let sql := if opts.exactTemporalResults then exactTemporalProjection m bound sql else sql
    return ← (Sql.renderPostgres m sql).mapError (context "render")
  return SExpr.encode (sql.wireWithJoins ⟨Sql.planJoinPredicates, some m⟩ [])

private def renderCompiledStatement (opts : CliOptions) (m : Mapping) (stmt : Sql.Statement) :
    Except String String := do
  let context (stage message : String) := if opts.reportStage then s!"{stage}: {message}" else message
  if opts.emit == .sql then
    if opts.dialect == .postgres then
      return ← (Sql.renderPostgresStatement m stmt).mapError (context "render")
    else
      return ← (Sql.renderPortableStatement opts.dialect m stmt opts.fold).mapError (context "render")
  return SExpr.encode (stmt.wireWithJoins ⟨Sql.planJoinPredicates, some m⟩)

private def compileText (opts : CliOptions) (mapping source : String) : Except String String := do
  match opts.language with
  | .gremlin =>
    let m : Mapping ← SExpr.decode mapping >>= fromWire?
    opts.statistics.validate m
    let choice := opts.statistics.planChoice m
    let stmt ← compileGremlin m choice source
    renderCompiledStatement opts m stmt
  | .sparql =>
    let m : Mapping ← SExpr.decode mapping >>= fromWire?
    opts.statistics.validate m
    let choice := opts.statistics.planChoice m
    let stmt ← compileSparql m choice source
    renderCompiledStatement opts m stmt
  | _ =>
    let ast ← Cypher.parseWire source
    if opts.emit == .ast then return SExpr.encode ast
    let m : Mapping ← SExpr.decode mapping >>= fromWire?
    compileAst opts m ast

private def requestProcedures (request : WireValue) : Except String (List Cypher.TableProc) :=
  match Wire.opt request "procedures" with
  | none => pure []
  | some values => do (← values.getArr?).toList.mapM Wire.tableProc

private def validateRequest (input : String) : Except String String := do
  let request ← SExpr.decode input
  let source ← Wire.str request "query"
  let result ← match Cypher.parseWireDiagnostic source with
    | .error e => pure (WireValue.mkObj [("parse_error", toWire e.message),
        ("parse_error_code", toWire e.code)])
    | .ok ast => do
      let q ← Wire.query ast
      let procedures ← requestProcedures request
      let params ← Wire.params ((Wire.opt request "params").getD .null)
      let signatures : Cypher.ProcSigs := fun name =>
        (procedures.find? (·.name.toLower == name)).map fun p => (p.inputs, p.inputTypes, p.outputs)
      match Cypher.checkWithParams signatures (params.map Prod.fst) q with
      | .error code => pure (errorWire "compile_error" code)
      | .ok _ => pure (WireValue.mkObj [])
  let fields := ["parse_error", "parse_error_code", "compile_error"].filterMap fun key =>
    (Wire.str result key).toOption.map fun message => (key, WireValue.str message)
  pure (SExpr.encode (WireValue.mkObj fields))

private def compileRequest (input : String) : Except String String := do
  let request ← SExpr.decode input
  let source ← Wire.str request "query"
  let language ← match Wire.opt request "language" with
    | some value => value.getStr? >>= parseLanguage
    | none => pure .cypher
  let mapping : Mapping ← (request.getObjValAs? _ "mapping").mapError ("mapping: " ++ ·)
  let dialect ← match Wire.opt request "dialect" with
    | some value => do
      let name ← value.getStr?
      (Sql.Dialect.ofString? name).getDM (throw s!"dialect: unknown SQL dialect {name}")
    | none => pure .postgres
  let fold ← match Wire.opt request "fold" with
    | some value => (value.getBool?).mapError (s!"fold: {·}")
    | none => pure true
  let statistics ← match Wire.opt request "statistics" with
    | some value => (fromWire? value : Except String Statistics).mapError (s!"statistics: {·}")
    | none => pure {}
  let skewRewrite ← match Wire.opt request "skew_rewrite" with
    | some value => (value.getBool?).mapError (s!"skew_rewrite: {·}")
    | none => pure false
  if language == .gremlin || language == .sparql then
    statistics.validate mapping
    let choice := statistics.planChoice mapping
    let stmt ← if language == .gremlin then compileGremlin mapping choice source
      else compileSparql mapping choice source
    let opts : CliOptions := { emit := .sql, language, reportStage := true, dialect, fold, statistics }
    return ← renderCompiledStatement opts mapping stmt
  let ast ← (Cypher.parseWireDiagnostic source).mapError fun e => s!"parse: {e.code}: {e.message}"
  let params := (Wire.opt request "params").getD (WireValue.mkObj [])
  let .obj _ := params | throw "parameters: expected a (map ...) expression"
  let exactTemporalResults ← match Wire.opt request "exact_temporal_results" with
    | some value => value.getBool?
    | none => pure false
  let procedures ← requestProcedures request
  let opts : CliOptions :=
    { emit := .sql, language, params, reportStage := true, exactTemporalResults, procedures, dialect, fold, skewRewrite }
  compileAst { opts with statistics } mapping ast

private def fixtureRequest (input : String) : Except String String := do
  let request ← SExpr.decode input
  let params ← Wire.params ((Wire.opt request "params").getD .null)
  let setup ← (← Wire.arr request "setup").toList.mapM fun source => do
    source.getStr? >>= Cypher.parseWire >>= Wire.query
  let graph ← Cypher.setupGraph params (fun _ _ => none) setup
  let props := fun entries => WireValue.mkObj (entries.map fun (k, v) => (k, Wire.render graph v))
  let nodes := graph.nodes.map fun n => WireValue.mkObj [
    ("id", toWire n.id), ("labels", toWire n.labels), ("properties", props n.props)]
  let edges := graph.rels.map fun e => WireValue.mkObj [
    ("id", toWire e.id), ("label", toWire e.type), ("src", toWire e.src),
    ("dst", toWire e.dst), ("properties", props e.props)]
  return SExpr.encode (WireValue.mkObj [("nodes", toWire nodes), ("edges", toWire edges)])

private partial def jsonToWire : Lean.Json → WireValue
  | .null => .null
  | .bool b => .bool b
  | .num n => .num ⟨n.mantissa, n.exponent⟩
  | .str s => .str s
  | .arr xs => .arr (xs.map jsonToWire)
  | .obj kvs => WireValue.mkObj (kvs.fold (fun acc k v => (k, jsonToWire v) :: acc) [])

private partial def wireToJson : WireValue → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num ⟨n.mantissa, n.exponent⟩
  | .str s => .str s
  | .arr xs => .arr (xs.map wireToJson)
  | .obj kvs => Lean.Json.mkObj (kvs.map fun (k, v) => (k, wireToJson v))

private def decodeWireAuto (input : String) : Except String (WireValue × Bool) :=
  let trimmed := input.trimLeft
  if trimmed.startsWith "{" || trimmed.startsWith "[" then
    match Lean.Json.parse input with
    | .ok j => .ok (jsonToWire j, true)
    | .error e => .error s!"json parse error: {e}"
  else
    match SExpr.decode input with
    | .ok w => .ok (w, false)
    | .error e => .error e

private def encodeWireAuto (isJson : Bool) (v : WireValue) : String :=
  if isJson then (wireToJson v).compress else SExpr.encode v

private def pgOptRequest (input : String) : Except String String := do
  let (wv, isJson) ← decodeWireAuto input
  let m : Mapping ← fromWire? (← wv.getObjVal? "mapping")
  let statistics ← match Wire.opt wv "statistics" with
    | some value => (fromWire? value : Except String Statistics).mapError (s!"statistics: {·}")
    | none => pure {}
  let skewRewrite ← match Wire.opt wv "skewRewrite" with
    | some value => (value.getBool?).mapError (s!"skewRewrite: {·}")
    | none => pure false
  statistics.validate m
  let choice := statistics.planChoice m
  let sqls ← wv.getObjValAs? (List String) "queries"
  let results ← sqls.mapM fun sql => do
    match Sql.PgLower.parseAndLowerPg m sql with
    | .ok q =>
      let opt := Sql.optimizeUnchecked m choice q
      let opt := if skewRewrite then Sql.skewRewriteQuery statistics {} opt else opt
      let rendered := match CypherLean.Materialize.PlainPg.render opt with
        | .ok s => s
        | .error _ => sql
      pure (WireValue.mkObj [
        ("ok", .bool true),
        ("sql", .str rendered)
      ])
    | .error e =>
      pure (WireValue.mkObj [
        ("ok", .bool false),
        ("sql", .str sql),
        ("error", .str e)
      ])
  pure (encodeWireAuto isJson (WireValue.mkObj [("results", .arr results.toArray)]))

private def pgLintRequest (input : String) : Except String String := do
  let (wv, isJson) ← decodeWireAuto input
  let m : Mapping ← fromWire? (← wv.getObjVal? "mapping")
  let targetStr := (wv.getObjValAs? String "target").toOption.getD "pg16"
  let target ← match Sql.PgTarget.ofString? targetStr with
    | some t => pure t
    | none => throw s!"unknown PostgreSQL target '{targetStr}' (expected pg15|pg16|pg17)"
  let disabledPasses := (wv.getObjValAs? (List String) "disabledPasses").toOption.getD []
  let candidateKeys : List Sql.CandidateKey :=
    (wv.getObjValAs? (List Sql.CandidateKey) "candidateKeys").toOption.getD []
  let queriesVal ← wv.getObjVal? "queries"
  let queryItems ← queriesVal.getArr?
  let results ← queryItems.toList.mapM fun item => do
    let (name, sql) ← match item with
      | .str s => pure ("", s)
      | .obj _ =>
        let nm := (item.getObjValAs? String "name").toOption.getD ""
        let sq ← item.getObjValAs? String "sql"
        pure (nm, sq)
      | _ => throw "each entry in 'queries' must be a SQL string or {name, sql} object"
    match Sql.PgLower.parseAndLowerPg m sql with
    | .ok q =>
      let (opt, findings) := Sql.pgLintRun target disabledPasses m candidateKeys q
      if findings.isEmpty then
        pure (WireValue.mkObj [
          ("name", .str name),
          ("status", .str "optimal"),
          ("findings", .arr #[])
        ])
      else
        match CypherLean.Materialize.PlainPg.render opt with
        | .ok rendered =>
          let findingWires := findings.map fun f =>
            WireValue.mkObj [
              ("passId", .str f.passId),
              ("category", .str f.category),
              ("title", .str f.title),
              ("reason", .str f.reason)
            ]
          pure (WireValue.mkObj [
            ("name", .str name),
            ("status", .str "suboptimal"),
            ("findings", .arr findingWires.toArray),
            ("suggestedSql", .str rendered)
          ])
        | .error e =>
          pure (WireValue.mkObj [
            ("name", .str name),
            ("status", .str "unsupported"),
            ("findings", .arr #[]),
            ("error", .str ("render: " ++ e))
          ])
    | .error e =>
      pure (WireValue.mkObj [
        ("name", .str name),
        ("status", .str "unsupported"),
        ("findings", .arr #[]),
        ("error", .str e)
      ])
  pure (encodeWireAuto isJson (WireValue.mkObj [
    ("target", .str target.toString),
    ("results", .arr results.toArray)
  ]))

private def pgEquivRequest (input : String) : Except String String := do
  let (wv, isJson) ← decodeWireAuto input
  let m : Mapping ← fromWire? (← wv.getObjVal? "mapping")
  let pairsArr ← wv.getObjVal? "pairs"
  let results ← (WireValue.decodeList (fun p => do
    let name ← p.getObjValAs? String "name"
    let beforeSql ← p.getObjValAs? String "beforeSql"
    let afterSql ← p.getObjValAs? String "afterSql"
    match Sql.PgLower.parseAndLowerPg m beforeSql, Sql.PgLower.parseAndLowerPg m afterSql with
    | .ok before, .ok after =>
      let eq := Sql.equivByNormalize m {} before after
      let bOpt := Sql.optimizeUnchecked m {} before
      let aOpt := Sql.optimizeUnchecked m {} after
      let bSql := (CypherLean.Materialize.PlainPg.render bOpt).toOption.getD ""
      let aSql := (CypherLean.Materialize.PlainPg.render aOpt).toOption.getD ""
      pure (WireValue.mkObj [
        ("name", .str name),
        ("status", .str (if eq then "proved" else "different")),
        ("provedEqual", .bool eq),
        ("beforeNormSql", .str bSql),
        ("afterNormSql", .str aSql)
      ])
    | .error e, _ =>
      pure (WireValue.mkObj [
        ("name", .str name),
        ("status", .str "parse_error"),
        ("provedEqual", .bool false),
        ("error", .str ("before: " ++ e))
      ])
    | _, .error e =>
      pure (WireValue.mkObj [
        ("name", .str name),
        ("status", .str "parse_error"),
        ("provedEqual", .bool false),
        ("error", .str ("after: " ++ e))
      ]))) pairsArr
  pure (encodeWireAuto isJson (WireValue.mkObj [("results", .arr results.toArray)]))

private def flinkSkewPlanRequest (input : String) : Except String String := do
  let wv ← SExpr.decode input
  let stats : Statistics ← (fromWire? (← wv.getObjVal? "statistics")).mapError (s!"statistics: {·}")
  let mode ← wv.getObjValAs? String "mode"
  let table ← wv.getObjValAs? String "table"
  let col ← wv.getObjValAs? String "column"
  let buckets := (wv.getObjValAs? Nat "buckets").toOption.getD 4
  let isBatch := (wv.getObjValAs? Bool "isBatch").toOption.getD false
  let hotLits := (stats.heavyHitterLits table col {}).map fun
    | .int i => toString i
    | .string s => "'" ++ s.replace "'" "''" ++ "'"
    | .bool b => if b then "TRUE" else "FALSE"
    | _ => "NULL"
  let hints := Sql.chooseSkewBranchHints stats table col
    ((wv.getObjValAs? String "rightAlias").toOption) isBatch buckets {}
  let mbCfg := Materialize.chooseMiniBatchConfig stats table col (mode == "salted_agg") {}
  let mbSets := Materialize.renderMiniBatchFlinkSets mbCfg
  let sql ← match mode with
    | "salted_agg" =>
      let saltCol := (wv.getObjValAs? String "saltColumn").toOption.getD "id"
      pure (Sql.renderSaltedSkewAggFlinkSql table col saltCol hotLits buckets)
    | "salted_distinct" =>
      let distinctCol ← wv.getObjValAs? String "distinctColumn"
      pure (Sql.renderSaltedCountDistinctFlinkSql table col distinctCol hotLits buckets)
    | "salted_join" =>
      let rightTable ← wv.getObjValAs? String "rightTable"
      let rightKey ← wv.getObjValAs? String "rightKey"
      let saltCol := (wv.getObjValAs? String "saltColumn").toOption.getD "id"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "l.*, r.*"
      pure (Sql.renderSaltedSkewJoinFlinkSql table rightTable col rightKey saltCol selectCols hotLits buckets)
    | "join_state_prune" =>
      let rightTable ← wv.getObjValAs? String "rightTable"
      let rightKey ← wv.getObjValAs? String "rightKey"
      let leftCols ← wv.getObjValAs? (List String) "leftCols"
      let rightCols ← wv.getObjValAs? (List String) "rightCols"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "l.*, r.*"
      let lFilt := (wv.getObjValAs? String "leftFilter").toOption
      let rFilt := (wv.getObjValAs? String "rightFilter").toOption
      pure (Materialize.renderJoinStatePruneFlinkSql table rightTable col rightKey leftCols rightCols selectCols lFilt rFilt)
    | "interval_join" =>
      let rightTable ← wv.getObjValAs? String "rightTable"
      let rightKey ← wv.getObjValAs? String "rightKey"
      let leftTs ← wv.getObjValAs? String "leftTs"
      let rightTs ← wv.getObjValAs? String "rightTs"
      let loInt ← wv.getObjValAs? String "loInterval"
      let hiInt ← wv.getObjValAs? String "hiInterval"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "l.*, r.*"
      pure (Materialize.renderIntervalJoinFlinkSql table rightTable col rightKey leftTs rightTs selectCols loInt hiInt)
    | "keep_first_dedup" =>
      let orderCol ← wv.getObjValAs? String "orderColumn"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "*"
      pure (Materialize.renderKeepFirstDedupFlinkSql table col orderCol selectCols)
    | "stat_join_order" =>
      let tableB ← wv.getObjValAs? String "tableB"
      let tableC ← wv.getObjValAs? String "tableC"
      let bKeyL ← wv.getObjValAs? String "bKeyL"
      let bKeyR ← wv.getObjValAs? String "bKeyR"
      let cKey ← wv.getObjValAs? String "cKey"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "a.*, b.*, c.*"
      let ord := Materialize.chooseThreeWayStreamJoinOrder stats table tableB tableC col bKeyL bKeyR cKey
      pure (Materialize.renderOrderedThreeWayJoinFlinkSql ord table tableB tableC col bKeyL bKeyR cKey selectCols)
    | "stat_window_topn" =>
      let partCols := (wv.getObjValAs? String "partCols").toOption.getD ""
      let orderCol ← wv.getObjValAs? String "orderColumn"
      let saltCol := (wv.getObjValAs? String "saltColumn").toOption.getD "id"
      let k := (wv.getObjValAs? Nat "k").toOption.getD 10
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "*"
      match Materialize.chooseWindowTopNPlan stats table col k buckets with
      | .twoStageSalted b =>
        pure (Materialize.renderTwoStageTopNFlinkSql table partCols orderCol saltCol k b selectCols)
      | .singleStage =>
        let partClause := if partCols.isEmpty then "" else s!"PARTITION BY {partCols} "
        pure s!"SELECT {selectCols}\nFROM (\n  SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {orderCol} DESC) AS __rn\n  FROM {table}\n) WHERE __rn <= {k}"
    | "stat_preagg_lookup" =>
      let dimTable ← wv.getObjValAs? String "dimTable"
      let dimKey ← wv.getObjValAs? String "dimKey"
      let dimAttr ← wv.getObjValAs? String "dimAttr"
      let plan := Materialize.choosePreAggLookupPlan stats table col dimTable
      pure (Materialize.renderPreAggAsyncLookupFlinkSql table col dimTable dimKey dimAttr plan)
    | "stat_join_ttl" =>
      let rightTable ← wv.getObjValAs? String "rightTable"
      let rightKey ← wv.getObjValAs? String "rightKey"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "l.*, r.*"
      let ttlPlan := Materialize.chooseAsymmetricJoinTtl stats table rightTable "l" "r"
      let ttlHint := Materialize.renderAsymmetricStateTtlHint ttlPlan
      pure s!"SELECT {ttlHint} {selectCols}\nFROM {table} AS l\nJOIN {rightTable} AS r ON l.{col} = r.{rightKey}"
    | "stat_distinct_strategy" =>
      let distinctCol ← wv.getObjValAs? String "distinctColumn"
      match Materialize.chooseDistinctStrategy stats table col distinctCol buckets {} with
      | .hotBranchSalted b _ =>
        pure (Sql.renderSaltedCountDistinctFlinkSql table col distinctCol hotLits b)
      | .nullFilteredSingle =>
        pure s!"SELECT {col}, COUNT(DISTINCT {distinctCol}) AS dcnt\nFROM {table}\nWHERE {distinctCol} IS NOT NULL\nGROUP BY {col}"
      | .globalSplit _ =>
        pure s!"SELECT {col}, COUNT(DISTINCT {distinctCol}) AS dcnt\nFROM {table}\nGROUP BY {col}"
      | .singleStage =>
        pure s!"SELECT {col}, COUNT(DISTINCT {distinctCol}) AS dcnt\nFROM {table}\nGROUP BY {col}"
    | "stat_mat_cut" =>
      let readQps := (wv.getObjValAs? Nat "readQps").toOption.getD 50 |>.toFloat
      let cut := Materialize.chooseMatCut stats table col readQps 1.0
      let cutName := match cut with
        | .fullMaterialize => "full_materialize"
        | .preAggAndResidual => "pre_agg_and_residual"
        | .keepInPg => "keep_in_pg"
      pure s!"-- mat_cut={cutName}\nSELECT {col}, COUNT(*) AS cnt FROM {table} GROUP BY {col}"
    | "rolling_time_bucket" =>
      let tsCol ← wv.getObjValAs? String "tsColumn"
      let unit := (wv.getObjValAs? String "bucketUnit").toOption.getD "HOUR"
      pure (Materialize.renderRollingTimeBucketFlinkSql table tsCol col unit)
    | "param_sink_lift" =>
      pure (Materialize.renderParamSinkLiftFlinkSql table col)
    | "exists_stream_lower" =>
      let childTable ← wv.getObjValAs? String "childTable"
      let childKey ← wv.getObjValAs? String "childKey"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "p.*"
      let useCount := (wv.getObjValAs? Bool "useCountAgg").toOption.getD false
      let orderCol := (wv.getObjValAs? String "orderColumn").toOption.getD "proc_time"
      pure (Materialize.renderExistsStreamLowerFlinkSql table childTable col childKey selectCols useCount orderCol)
    | "window_tvf_hop" =>
      let tsCol ← wv.getObjValAs? String "tsColumn"
      let slideInt ← wv.getObjValAs? String "slideInterval"
      let sizeInt ← wv.getObjValAs? String "sizeInterval"
      pure (Materialize.renderWindowTvfHopFlinkSql table tsCol col slideInt sizeInt)
    | "not_exists_zero_count" =>
      let childTable ← wv.getObjValAs? String "childTable"
      let childKey ← wv.getObjValAs? String "childKey"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "p.*"
      pure (Materialize.renderNotExistsZeroCountFlinkSql table childTable col childKey selectCols)
    | "union_distinct_dedup" =>
      let tableB ← wv.getObjValAs? String "tableB"
      let orderCol := (wv.getObjValAs? String "orderColumn").toOption.getD "proc_time"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "*"
      pure (Materialize.renderUnionDistinctDedupFlinkSql table tableB col orderCol selectCols)
    | "or_join_split" =>
      let rightTable ← wv.getObjValAs? String "rightTable"
      let k1R ← wv.getObjValAs? String "k1R"
      let k2L ← wv.getObjValAs? String "k2L"
      let k2R ← wv.getObjValAs? String "k2R"
      let selectCols := (wv.getObjValAs? String "selectCols").toOption.getD "l.*, r.*"
      pure (Materialize.renderOrJoinSplitFlinkSql table rightTable col k1R k2L k2R selectCols)
    | other => throw s!"unknown flink-skew-plan mode '{other}'"
  let hintStr := match hints.hotJoinHint with
    | some h => CypherLean.Optimize.Hints.renderFlinkHintBlock [h]
    | none => ""
  pure (SExpr.encode (WireValue.mkObj [
    ("ok", .bool true),
    ("hotKeys", toWire hotLits),
    ("buckets", toWire hints.saltBuckets),
    ("hotJoinHint", .str hintStr),
    ("miniBatchSets", toWire mbSets),
    ("stateTtlMs", match hints.stateTtlMs with | some t => toWire t | none => .null),
    ("sql", .str sql)
  ]))

private def runUnifiedCli (srcName dstName : String) (mappingText? : Option String) (source : String) :
    Except String String := do
  let baseMapping : Mapping ← match mappingText? with
    | some txt => SExpr.decode txt >>= fromWire?
    | none => pure { tables := [], nodes := [], edges := [], computed := [] }
  let (m, plan) ← match srcName.toLower with
    | "cypher" => do
      let ast ← Cypher.parseWire source
      let p ← elaborateCypher baseMapping ast
      pure (baseMapping, p)
    | "gremlin" => do
      let stmt ← compileGremlin baseMapping {} source
      match stmt with
      | .query q => pure (baseMapping, ← Unified.liftSqlToGraph baseMapping q)
      | _ => throw "unified CLI currently expects a read query for gremlin"
    | "sparql" => do
      let stmt ← compileSparql baseMapping {} source
      match stmt with
      | .query q => pure (baseMapping, ← Unified.liftSqlToGraph baseMapping q)
      | _ => throw "unified CLI currently expects a read query for sparql"
    | other =>
      match StreamSql.Dialect.ofString? other with
      | some d => Unified.parseAndElaborateStreamSql d source baseMapping
      | none => throw s!"unknown unified source '{srcName}' (expected cypher|gremlin|sparql|flink|spark|spark-streaming|postgres|duckdb|trino|clickhouse|mysql|sqlite)"
  match dstName.toLower with
  | "plan" | "ir" => pure (Unified.renderUnifiedPlan plan)
  | "cypher" =>
    if plan.root.isGraphOnly then Unified.renderUnifiedCypher plan
    else do
      let sql ← Unified.lowerAndOptimizeUnified m plan
      let gp ← Unified.liftSqlToGraph m sql
      Unified.renderUnifiedCypher gp
  | "flink" =>
    if plan.root.isGraphOnly then do
      let sql ← Unified.lowerAndOptimizeUnified m plan
      let lifted := Unified.liftSqlToStream m sql
      match lifted.streamPlan with
      | some sp => Unified.renderUnifiedFlink m sp
      | none => throw "could not lift query to a Flink streaming plan (check StreamMeta in mapping)"
    else Unified.renderUnifiedFlink m plan
  | "spark-streaming" | "sss" =>
    if plan.root.isGraphOnly then do
      let sql ← Unified.lowerAndOptimizeUnified m plan
      let lifted := Unified.liftSqlToStream m sql
      match lifted.streamPlan with
      | some sp => Unified.renderUnifiedSparkStreaming sp.root
      | none => throw "could not lift query to a Spark Structured Streaming plan"
    else Unified.renderUnifiedSparkStreaming plan.root
  | other =>
    match Sql.Dialect.ofString? other with
    | some d => Unified.renderUnifiedBatchSql d m plan
    | none => throw s!"unknown unified target '{other}' (expected plan|cypher|flink|spark-streaming|postgres|duckdb|trino|spark|clickhouse|mysql|sqlite)"

private def usage := "usage: cypher-lean MAPPING.sexp [--lang cypher|gremlin|sparql] [--emit ast|explain|graph|ir|sql] [--dialect postgres|duckdb|trino|mysql|sqlite|spark|clickhouse] [--no-fold] [--params SEXP] [--statistics STATS.sexp] [--skew-rewrite] < query\n       cypher-lean --compile-request < request.sexp\n       cypher-lean --pg-opt < workload.sexp|workload.json\n       cypher-lean --pg-lint < lint.json|lint.sexp\n       cypher-lean --pg-equiv < pairs.sexp|pairs.json\n       cypher-lean --flink-skew-plan < plan.sexp\n       cypher-lean --stream-sql <flink|spark|spark-streaming|postgres|duckdb|trino|clickhouse|mysql|sqlite> <flink|spark|spark-streaming|postgres|duckdb|trino|clickhouse|mysql|sqlite> < query.sql\n       cypher-lean --unified <cypher|gremlin|sparql|flink|spark|spark-streaming|postgres|duckdb|trino|clickhouse|mysql|sqlite> <plan|cypher|flink|spark-streaming|postgres|duckdb|trino|spark|clickhouse|mysql|sqlite> [MAPPING.sexp] < query"

private def report (r : Except String String) : IO UInt32 := do
  match r with
  | .ok result => IO.println result; pure 0
  | .error error => IO.eprintln error; pure 1

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--help"] => report (.ok usage)
    | ["--spec-server"] => specServer; pure 0
    | ["--validate-request"] => report (validateRequest (← readInput))
    | ["--compile-request"] => report (compileRequest (← readInput))
    | ["--pg-opt"] => report (pgOptRequest (← readInput))
    | ["--pg-lint"] => report (pgLintRequest (← readInput))
    | ["--pg-equiv"] => report (pgEquivRequest (← readInput))
    | ["--flink-skew-plan"] => report (flinkSkewPlanRequest (← readInput))
    | ["--stream-sql", srcName, dstName] =>
      match StreamSql.Dialect.ofString? srcName, StreamSql.Dialect.ofString? dstName with
      | some src, some dst => report (StreamSql.convertSql src dst (← readInput))
      | none, _ => report (.error s!"unknown source dialect '{srcName}' (expected flink|spark|postgres)")
      | _, none => report (.error s!"unknown target dialect '{dstName}' (expected flink|spark|postgres)")
    | ["--unified", srcName, dstName] =>
      report (runUnifiedCli srcName dstName none (← readInput))
    | ["--unified", srcName, dstName, mappingPath] =>
      let mappingText ← IO.FS.readFile mappingPath
      report (runUnifiedCli srcName dstName (some mappingText) (← readInput))
    | ["--fixture-request"] => report (fixtureRequest (← readInput))
    | ["--execute-snapshot"] =>
      report ((SExpr.decode (← readInput) >>= executeSnapshotRequest).map SExpr.encode)
    | [] =>
      let input ← readInput
      report (SExpr.decode input >>= decode >>= compileResponse |>.map SExpr.encode)
    | mapping :: flags =>
      match options flags {} with
      | .error e => report (.error e)
      | .ok opts =>
        let mappingText ← if opts.emit == .ast then pure "" else IO.FS.readFile mapping
        let opts ← match opts.statisticsPath with
          | none => pure opts
          | some path => do
            let text ← IO.FS.readFile path
            match SExpr.decode text >>= fromWire? with
            | .ok statistics => pure { opts with statistics }
            | .error e => throw (IO.userError s!"statistics: {e}")
        report (compileText opts mappingText (← readInput))
  catch e =>
    report (.error e.toString)
