import CypherLean.Sql

/-!
# Plain PostgreSQL rendering of SQL-workload queries

`Sql.renderPostgres` renders Cypher semantics (byte-wise `COLLATE "C"` text comparison,
Cypher null ordering, JSON-encoded graph values). A query that came from a PostgreSQL
workload must instead keep PostgreSQL's own semantics, so the serving queries emitted for a
materialized plan are rendered here as ordinary PostgreSQL:

- column comparisons stay on the native column types (indexes stay usable),
- bind parameters are emitted exactly as written in the source workload
  (`$1`, `@name`, `sqlc.arg(name)`, `sqlc.narg(name)::uuid[]`, ...), carried as the
  third argument of `__pg_param`,
- `FROM` entries are joined with `CROSS JOIN` so a later `LEFT JOIN ... ON` may refer to
  any earlier entry.

Graph-only items (`recTrail`, `reach`, `magicRecTrail`) are rejected.
-/

namespace CypherLean.Materialize.PlainPg

open CypherLean Sql

private def isPlainIdent (s : String) : Bool :=
  !s.isEmpty &&
  (s.front.isLower || s.front == '_') &&
  s.all (fun c => c.isLower || c.isDigit || c == '_')

private def reserved : List String :=
  ["all", "and", "any", "array", "as", "asc", "both", "case", "cast", "check", "collate", "column",
   "constraint", "create", "default", "desc", "distinct", "do", "else", "end", "except", "false",
   "for", "foreign", "from", "grant", "group", "having", "in", "into", "leading", "limit", "not",
   "null", "offset", "on", "only", "or", "order", "primary", "references", "select", "table",
   "then", "to", "true", "union", "unique", "user", "using", "when", "where", "window", "with"]

/-- Quote an identifier only when PostgreSQL requires it. -/
def ident (s : String) : String :=
  if isPlainIdent s && !reserved.contains s then s
  else "\"" ++ s.replace "\"" "\"\"" ++ "\""

private def strLit (s : String) : String :=
  "'" ++ s.replace "'" "''" ++ "'"

private def renderLit : GraphIR.Lit → Except String String
  | .null => pure "NULL"
  | .bool b => pure (if b then "TRUE" else "FALSE")
  | .int i => pure (toString i)
  | .float bits =>
    let f := Float.ofBits (UInt64.ofNat bits)
    if f.isNaN || f.isInf then throw "non-finite float literal" else pure (toString f)
  | .string s => pure (strLit s)

private def cmpOp : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

private def arithOp : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^"

/-- Alias of `From` position `pos` in the query nested `depth` levels deep. -/
def alias (depth pos : Nat) : String := s!"t{depth}_{pos}"

/-- Escape `%`, `_` and `\` in a constant LIKE pattern fragment. -/
private def likeEscape (s : String) : String :=
  (s.replace "\\" "\\\\").replace "%" "\\%" |>.replace "_" "\\_"

mutual
partial def renderExpr (base depth : Nat) : Sql.Expr → Except String String
  | .col l p c =>
    -- Levels count from the enclosing query root at depth `base` (0 = that root): correlated
    -- subqueries share their parent's root, a derived table in FROM is a root of its own.
    if base + l > depth then throw s!"column reference escapes the query: level {l} at depth {depth}"
    else pure s!"{alias (base + l) p}.{ident c}"
  | .lit v => renderLit v
  | .cmp op a b => do pure s!"({← renderExpr base depth a} {cmpOp op} {← renderExpr base depth b})"
  | .arith op a b => do pure s!"({← renderExpr base depth a} {arithOp op} {← renderExpr base depth b})"
  | .and a b => do pure s!"({← renderExpr base depth a} AND {← renderExpr base depth b})"
  | .or a b => do pure s!"({← renderExpr base depth a} OR {← renderExpr base depth b})"
  | .not a => do pure s!"(NOT {← renderExpr base depth a})"
  | .isNull a => do pure s!"({← renderExpr base depth a} IS NULL)"
  | .isNotNull a => do pure s!"({← renderExpr base depth a} IS NOT NULL)"
  | .caseWhen arms d => do
    let armStrs ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderExpr base depth c} THEN {← renderExpr base depth v}"
    pure s!"(CASE {String.intercalate " " armStrs} ELSE {← renderExpr base depth d} END)"
  | .size a => do pure s!"cardinality({← renderExpr base depth a})"
  | .abs a => do pure s!"abs({← renderExpr base depth a})"
  | .strPred op a b => do
    let x ← renderExpr base depth a
    match op, b with
    | .startsWith, .lit (.string s) => pure s!"({x} LIKE {strLit (likeEscape s ++ "%")})"
    | .endsWith, .lit (.string s) => pure s!"({x} LIKE {strLit ("%" ++ likeEscape s)})"
    | .contains, .lit (.string s) => pure s!"({x} LIKE {strLit ("%" ++ likeEscape s ++ "%")})"
    | .startsWith, _ => do pure s!"starts_with({x}, {← renderExpr base depth b})"
    | .endsWith, _ => do
      let y ← renderExpr base depth b
      pure s!"(right({x}, char_length({y})) = {y})"
    | .contains, _ => do pure s!"(strpos({x}, {← renderExpr base depth b}) > 0)"
  | .fn name args => renderFn base depth name args
  | .countStar => pure "count(*)"
  | .agg fn a => do
    let x ← renderExpr base depth a
    match fn with
    | .countStar => pure "count(*)"
    | .count => pure s!"count({x})"
    | .countDistinct => pure s!"count(DISTINCT {x})"
    | .sum => pure s!"sum({x})"
    | .avg => pure s!"avg({x})"
    | .min => pure s!"min({x})"
    | .max => pure s!"max({x})"
    | .collect | .collectList => pure s!"array_agg({x})"
    | .collectDistinct => pure s!"array_agg(DISTINCT {x})"
  | .exists q => do pure s!"EXISTS ({← renderSelect base (depth + 1) q})"
  | .sub q => do pure s!"({← renderSelect base (depth + 1) q})"
  | .array xs => do
    let rs ← xs.mapM (renderExpr base depth)
    pure s!"ARRAY[{String.intercalate ", " rs}]"

partial def renderFn (base depth : Nat) (name : String) (args : List Sql.Expr) : Except String String := do
  let rs ← args.mapM (renderExpr base depth)
  let argList := String.intercalate ", " rs
  match name, args, rs with
  | "__pg_param", [_, _, .lit (.string raw)], _ => pure raw
  | "__pg_param", .lit (.int idx) :: _, _ => pure s!"${idx}"
  | "__pg_cast", [_, .lit (.string ty)], [a, _] => pure s!"CAST({a} AS {ty})"
  | "__pg_interval", [.lit (.string s)], _ => pure s!"INTERVAL '{s}'"
  | "__pg_real", [.lit (.string s)], _ => pure s
  | "__pg_row", _, _ => pure s!"({argList})"
  | "__pg_count_star_filter", [_], [c] => pure s!"count(*) FILTER (WHERE {c})"
  | "__pg_win", .lit (.string fnName) :: .array parts :: .array ords :: .array dirs :: rest, _ => do
    let rParts ← parts.mapM (renderExpr base depth)
    let rOrds ← ords.mapM (renderExpr base depth)
    let rDirs := dirs.map fun
      | .lit (.string s) => s
      | _ => "ASC"
    let rArgs ← rest.mapM (renderExpr base depth)
    let partClause := if rParts.isEmpty then "" else "PARTITION BY " ++ String.intercalate ", " rParts
    let ordPairs := rOrds.zipWith (fun o d => s!"{o} {d}") rDirs
    let ordClause := if ordPairs.isEmpty then "" else "ORDER BY " ++ String.intercalate ", " ordPairs
    let overBody := match partClause, ordClause with
      | "", "" => ""
      | p, "" => p
      | "", o => o
      | p, o => p ++ " " ++ o
    let callStr := if fnName == "count_star" then "count(*)" else s!"{fnName}({String.intercalate ", " rArgs})"
    pure s!"{callStr} OVER ({overBody})"
  | "__pg_quant", [_, _, .lit (.string opq)], [a, b, _] => pure s!"({a} {opq} ({b}))"
  | "__pg_like", _, [a, b] => pure s!"({a} LIKE {b})"
  | "__pg_like", _, [a, b, e] => pure s!"({a} LIKE {b} ESCAPE {e})"
  | "__pg_ilike", _, [a, b] => pure s!"({a} ILIKE {b})"
  | "__pg_ilike", _, [a, b, e] => pure s!"({a} ILIKE {b} ESCAPE {e})"
  | "__pg_regex", _, [a, b] => pure s!"({a} ~ {b})"
  | "__pg_iregex", _, [a, b] => pure s!"({a} ~* {b})"
  | "__pg_concat", _, [a, b] => pure s!"({a} || {b})"
  | "__pg_jsonb_text", _, [a, b] => pure s!"({a} ->> {b})"
  | "__pg_jsonb_get", _, [a, b] => pure s!"({a} -> {b})"
  | "__pg_subscript", _, [a, b] => pure s!"({a})[{b}]"
  | "__flink_cast_str", [_], [a] => pure s!"CAST({a} AS TEXT)"
  | "current_timestamp", [], _ => pure "CURRENT_TIMESTAMP"
  | "current_date", [], _ => pure "CURRENT_DATE"
  | "extract", [.lit (.string field), _], [_, x] => pure s!"EXTRACT({field} FROM {x})"
  | n, _, _ =>
    if n.startsWith "__pg_op_" then
      let op := n.drop "__pg_op_".length
      match rs with
      | [a, b] => pure s!"({a} {op} {b})"
      | _ => throw s!"operator '{op}' expects 2 arguments"
    else if n.startsWith "__pg_any_" then
      let op := n.drop "__pg_any_".length
      match rs with
      | [a, b] => pure s!"({a} {op} ANY({b}))"
      | _ => throw s!"ANY operator '{op}' expects 2 arguments"
    else if n.startsWith "__pg_all_" then
      let op := n.drop "__pg_all_".length
      match rs with
      | [a, b] => pure s!"({a} {op} ALL({b}))"
      | _ => throw s!"ALL operator '{op}' expects 2 arguments"
    else if n.startsWith "__pg_agg_filter_distinct_" then
      let fnName := n.drop "__pg_agg_filter_distinct_".length
      match rs.reverse with
      | condStr :: revArgs =>
        let innerArgs := String.intercalate ", " revArgs.reverse
        pure s!"{fnName}(DISTINCT {innerArgs}) FILTER (WHERE {condStr})"
      | [] => throw s!"function '{n}' missing arguments"
    else if n.startsWith "__pg_agg_distinct_" then
      let fnName := n.drop "__pg_agg_distinct_".length
      pure s!"{fnName}(DISTINCT {argList})"
    else if n.startsWith "__pg_distinct___pg_filter_" then
      let fnName := n.drop "__pg_distinct___pg_filter_".length
      match rs.reverse with
      | condStr :: revArgs =>
        pure s!"{fnName}(DISTINCT {String.intercalate ", " revArgs.reverse}) FILTER (WHERE {condStr})"
      | [] => throw s!"function '{n}' missing arguments"
    else if n.startsWith "__pg_filter_" then
      let fnName := n.drop "__pg_filter_".length
      match rs.reverse with
      | condStr :: revArgs =>
        pure s!"{fnName}({String.intercalate ", " revArgs.reverse}) FILTER (WHERE {condStr})"
      | [] => throw s!"function '{n}' missing arguments"
    else if n.startsWith "__pg_distinct_" then
      let fnName := n.drop "__pg_distinct_".length
      pure s!"{fnName}(DISTINCT {argList})"
    else if n.startsWith "__" then throw s!"function '{n}' has no PostgreSQL rendering"
    else pure s!"{n}({argList})"

partial def renderItem (base depth pos : Nat) : Sql.Item → Except String String
  | .table n => pure s!"{ident n} AS {alias depth pos}"
  | .derived q => do pure s!"({← renderSelect (depth + 1) (depth + 1) q}) AS {alias depth pos}"
  | .lateral q => do pure s!"LATERAL ({← renderSelect base (depth + 1) q}) AS {alias depth pos}"
  | .unnest (.fn "__pg_jsonb_elements" [e]) => do
    pure s!"LATERAL jsonb_array_elements(CAST({← renderExpr base depth e} AS jsonb)) AS {alias depth pos}(val)"
  | .unnest (.fn "__pg_tvf" (.lit (.string fnName) :: args)) => do
    let rs ← args.mapM (renderExpr base depth)
    pure s!"LATERAL {fnName}({String.intercalate ", " rs}) AS {alias depth pos}"
  | .unnest (.fn "__pg_rec_cte_all" [.lit (.string cteName), .sub bQ, .sub sQ]) => do
    let rBase ← renderSelect (depth + 1) (depth + 1) bQ
    let rStep ← renderSelect (depth + 1) (depth + 1) sQ
    pure s!"LATERAL (WITH RECURSIVE {ident cteName} AS (\n  {rBase}\n  UNION ALL\n  {rStep}\n) SELECT * FROM {ident cteName}) AS {alias depth pos}"
  | .unnest (.fn "__pg_rec_cte" [.lit (.string cteName), .sub bQ, .sub sQ]) => do
    let rBase ← renderSelect (depth + 1) (depth + 1) bQ
    let rStep ← renderSelect (depth + 1) (depth + 1) sQ
    pure s!"LATERAL (WITH RECURSIVE {ident cteName} AS (\n  {rBase}\n  UNION\n  {rStep}\n) SELECT * FROM {ident cteName}) AS {alias depth pos}"
  | .unnest e => do
    pure s!"LATERAL unnest({← renderExpr base depth e}) AS {alias depth pos}(value)"
  | .reach et near far tt tk sk => do
    let keyStrs ← sk.mapM (renderExpr base depth)
    let edge := ident "_e"
    let target := ident "_t"
    let recA := ident "_r"
    let cols := String.intercalate ", " (tk.map fun c => ident ("t." ++ c))
    let startCond := String.intercalate " AND " (near.zipWith (fun c k => s!"{edge}.{ident c} = ({k})") keyStrs)
    let farEq := String.intercalate " AND " (far.zipWith (fun fc tc => s!"{edge}.{ident fc} = {target}.{ident tc}") tk)
    let stepCond := String.intercalate " AND " (tk.zipWith (fun tc nc => s!"{recA}.{ident ("t." ++ tc)} = {edge}.{ident nc}") near)
    let proj := String.intercalate ", " (tk.map fun c => s!"{target}.{ident c}")
    let body :=
      s!"WITH RECURSIVE \"__reach\" ({cols}) AS (\n" ++
      s!"  SELECT {proj}\n  FROM {ident et} AS {edge}\n  INNER JOIN {ident tt} AS {target} ON {farEq}\n  WHERE {startCond}\n  UNION\n" ++
      s!"  SELECT {proj}\n  FROM \"__reach\" AS {recA}\n  INNER JOIN {ident et} AS {edge} ON {stepCond}\n  INNER JOIN {ident tt} AS {target} ON {farEq}\n)\n" ++
      s!"SELECT {cols} FROM \"__reach\""
    pure s!"LATERAL ({body}) AS {alias depth pos}"
  | .minDepthReach et near far tt tk sk => do
    let keyStrs ← sk.mapM (renderExpr base depth)
    let edge := ident "_e"
    let target := ident "_t"
    let recA := ident "_r"
    let cols := String.intercalate ", " (tk.map fun c => ident ("t." ++ c))
    let startCond := String.intercalate " AND "
      ((if keyStrs.isEmpty then ["FALSE"] else keyStrs.map fun k => s!"({k}) IS NOT NULL") ++
        near.zipWith (fun c k => s!"{edge}.{ident c} = ({k})") keyStrs)
    let farEq := String.intercalate " AND " (far.zipWith (fun fc tc => s!"{edge}.{ident fc} = {target}.{ident tc}") tk)
    let stepCond := String.intercalate " AND " (tk.zipWith (fun tc nc => s!"{recA}.{ident ("t." ++ tc)} = {edge}.{ident nc}") near)
    let projCols := tk.map fun c => s!"{target}.{ident c}"
    let proj := String.intercalate ", " projCols
    let nodeKey := "to_jsonb(ARRAY[" ++ String.intercalate ", " (projCols.map fun c => s!"CAST({c} AS TEXT)") ++ "])::TEXT"
    let body :=
      s!"WITH RECURSIVE \"__sp\" (\"_depth\", \"_visited\", {cols}) AS (\n" ++
      s!"  SELECT 1::BIGINT, ARRAY[{nodeKey}], {proj}\n  FROM {ident et} AS {edge}\n  INNER JOIN {ident tt} AS {target} ON {farEq}\n  WHERE {startCond}\n  UNION ALL\n" ++
      s!"  SELECT {recA}.\"_depth\" + 1, {recA}.\"_visited\" || ({nodeKey}), {proj}\n  FROM \"__sp\" AS {recA}\n  INNER JOIN {ident et} AS {edge} ON {stepCond}\n  INNER JOIN {ident tt} AS {target} ON {farEq}\n  WHERE NOT (({nodeKey}) = ANY({recA}.\"_visited\"))\n)\n" ++
      s!"SELECT {cols}, MIN(\"_depth\") AS \"_depth\" FROM \"__sp\" GROUP BY {cols}"
    pure s!"LATERAL ({body}) AS {alias depth pos}"
  | .windowAgg tbl partCols winFn winAlias => do
    let overClause := if partCols.isEmpty then "OVER ()"
      else s!"OVER (PARTITION BY {String.intercalate ", " (partCols.map ident)})"
    let winExpr := match winFn with
      | none => s!"COUNT(*) {overClause}"
      | some (fn, argCol) =>
        let colSql := ident argCol
        match fn with
        | .countStar => s!"COUNT(*) {overClause}"
        | .count => s!"COUNT({colSql}) {overClause}"
        | .countDistinct => s!"COUNT(DISTINCT {colSql}) {overClause}"
        | .sum => s!"COALESCE(SUM({colSql}) {overClause}, 0)"
        | .avg => s!"AVG({colSql}) {overClause}"
        | .min => s!"MIN({colSql}) {overClause}"
        | .max => s!"MAX({colSql}) {overClause}"
        | .collect => s!"COALESCE(ARRAY_AGG({colSql}) FILTER (WHERE {colSql} IS NOT NULL) {overClause}, " ++ "'{}')"
        | .collectDistinct => s!"COALESCE(ARRAY_AGG(DISTINCT {colSql}) FILTER (WHERE {colSql} IS NOT NULL) {overClause}, " ++ "'{}')"
        | .collectList => s!"COALESCE(ARRAY_AGG({colSql}) {overClause}, " ++ "'{}')"
    pure s!"(SELECT *, {winExpr} AS {ident winAlias} FROM {ident tbl}) AS {alias depth pos}"
  | _ => throw "graph traversal items have no plain PostgreSQL rendering"

partial def renderFroms (base depth : Nat) (froms : List Sql.From) : Except String String := do
  let rec go (pos : Nat) (fs : List Sql.From) (first : Bool) (acc : List String) :
      Except String (List String) := do
    match fs with
    | [] => pure acc.reverse
    | .item i :: rest =>
      let r ← renderItem base depth pos i
      go (pos + 1) rest false ((if first then r else s!"CROSS JOIN {r}") :: acc)
    | .leftJoin is on :: rest =>
      let rendered ← (is.zip (List.range is.length)).mapM fun (i, k) => renderItem base depth (pos + k) i
      let body :=
        match rendered with
        | [one] => one
        | many => "(" ++ String.intercalate " CROSS JOIN " many ++ ")"
      let onStr ← renderExpr base depth on
      if first then throw "LEFT JOIN cannot be the first FROM entry"
      go (pos + is.length) rest false (s!"LEFT JOIN {body} ON {onStr}" :: acc)
  let parts ← go 0 froms true []
  pure (String.intercalate "\n  " parts)

partial def renderSelect (base depth : Nat) : Sql.Select → Except String String
  | .unionAll _ a b => do
    pure s!"({← renderSelect base depth a})\nUNION ALL\n({← renderSelect base depth b})"
  | .mk distinct items froms filter grp orderBy offset limit => do
    let visible := items.filter fun (_, n) => !n.startsWith "__ord_"
    let itemStrs ← visible.mapM fun (e, n) => do pure s!"{← renderExpr base depth e} AS {ident n}"
    let sel := if itemStrs.isEmpty then "1" else String.intercalate ",\n  " itemStrs
    let fromStr ←
      if froms.isEmpty then pure ""
      else do pure s!"\nFROM\n  {← renderFroms base depth froms}"
    let distinctOnKeys : List Sql.Expr := filter.flatMap fun e =>
      match e with
      | .fn "__pg_distinct_on" ks => ks
      | _ => []
    let realFilter := filter.filter fun e =>
      match e with
      | .fn "__pg_distinct_on" _ => false
      | _ => true
    let distinctPrefix ←
      if !distinctOnKeys.isEmpty then do
        let ks ← distinctOnKeys.mapM (renderExpr base depth)
        pure s!"DISTINCT ON ({String.intercalate ", " ks}) "
      else if distinct then pure "DISTINCT "
      else pure ""
    let whereStr ←
      if realFilter.isEmpty then pure ""
      else do
        let fs ← realFilter.mapM (renderExpr base depth)
        pure s!"\nWHERE {String.intercalate "\n  AND " fs}"
    let grpStr ← match grp with
      | none => pure ""
      | some [] => pure ""
      | some gs => do
        let rs ← gs.mapM (renderExpr base depth)
        pure s!"\nGROUP BY {String.intercalate ", " rs}"
    let ordStrs ← orderBy.mapM fun (i, dir, nulls) => do
      let some (e, n) := items[i]? | throw "ORDER BY ordinal out of range"
      let key ← if n.startsWith "__ord_" then renderExpr base depth e
        else pure (toString (((items.take i).filter fun (_, name) => !name.startsWith "__ord_").length + 1))
      let d := match dir with | .asc => " ASC" | .desc => " DESC"
      let nl := match dir, nulls with
        | .asc, .first => " NULLS FIRST"
        | .desc, .last => " NULLS LAST"
        | _, _ => ""
      pure s!"{key}{d}{nl}"
    let ordStr := if ordStrs.isEmpty then "" else s!"\nORDER BY {String.intercalate ", " ordStrs}"
    let limStr := match limit with | some n => s!"\nLIMIT {n}" | none => ""
    let offStr := if offset == 0 then "" else s!"\nOFFSET {offset}"
    pure s!"SELECT {distinctPrefix}{sel}{fromStr}{whereStr}{grpStr}{ordStr}{limStr}{offStr}"
end

/-- Render workload queries with hidden sort expressions only in ORDER BY. -/
def render (q : Sql.Select) : Except String String :=
  renderSelect 0 0 q

end CypherLean.Materialize.PlainPg
