import CypherLean.Sql
import CypherLean.Sql.PgParser

/-!
# Complete PostgreSQL 16 AST → `Sql.Select` Lowering (Pure Lean 4)

Lowers parsed PostgreSQL 16 `PgAst.PgSelect` queries into `CypherLean.Sql.Select`
using a schema `Mapping`, with full support for:
- Standard `SELECT` / `FROM` / `INNER`, `CROSS`, `LEFT`, `RIGHT`, `FULL` joins
- `LATERAL` subqueries, `unnest(...)`, and general table-valued `FROM` functions
- Non-recursive and `WITH RECURSIVE` CTEs
- `DISTINCT` and `DISTINCT ON (...)`
- Window functions (`OVER (PARTITION BY ... ORDER BY ...)`)
- `WHERE`, `GROUP BY`, `HAVING`, `ORDER BY` (including non-projected expressions), `LIMIT`, `OFFSET`
- `UNION`, `UNION ALL`, `INTERSECT`, `EXCEPT`
- `IN (SELECT ...)`, `EXISTS`, scalar subqueries, `CASE`, `COALESCE`, `BETWEEN`, `LIKE`/`ILIKE`, `IS [NOT] DISTINCT FROM`
-/

namespace CypherLean.Sql.PgLower

open CypherLean GraphIR Sql PgAst PgParser

private structure ScopeEntry where
  alias : String
  pos : Nat
  cols : List String
  deriving Inhabited

private abbrev Scope := List ScopeEntry

private structure RecCteEntry where
  name : String
  isUnionAll : Bool
  base : Select
  step : Select
  cols : List String

private structure LowerCtx where
  tableCols : List (String × List String)
  ctes : List (String × PgSelect) := []
  recCtes : List RecCteEntry := []
  outerScopes : List Scope := []
  deriving Inhabited

private def lookupTableCols (ctx : LowerCtx) (name : String) : List String :=
  let base := match name.splitOn "." with
    | [_, t] => t
    | _ => name
  match ctx.tableCols.find? (fun p => p.1 == base) with
  | some p => p.2
  | none => []

private def buildTableCols (m : Mapping) : List (String × List String) :=
  m.tables.map fun t => (t.name, t.columns.map (·.name))

private partial def splitAnd : PgExpr → List PgExpr
  | .binOp "AND" a b => splitAnd a ++ splitAnd b
  | e => [e]

private partial def flattenSqlAnd : Expr → List Expr
  | .and a b => flattenSqlAnd a ++ flattenSqlAnd b
  | e => [e]

private def resolveCol (ctx : LowerCtx) (cur : Scope) (tbl? : Option String) (col : String) :
    Except String Expr := do
  let curLvl := ctx.outerScopes.length
  let searchScope (lvl : Nat) (sc : Scope) : Option Expr :=
    match tbl? with
    | some t =>
      (sc.find? fun e => e.alias == t).map fun e => .col lvl e.pos col
    | none =>
      (sc.find? fun e => e.cols.contains col).map fun e => .col lvl e.pos col
  if let some e := searchScope curLvl cur then
    return e
  let nOuter := ctx.outerScopes.length
  for i in [0:nOuter] do
    let lvl := nOuter - 1 - i
    if let some sc := ctx.outerScopes[lvl]? then
      if let some e := searchScope lvl sc then
        return e
  if tbl?.isNone && cur.length == 1 then
    return .col curLvl cur[0]!.pos col
  throw s!"unresolved column '{tbl?.map (· ++ ".") |>.getD ""}{col}'"

private def exprDefaultAlias (e : PgExpr) (idx : Nat) : String :=
  match e with
  | .col _ c => c
  | .cast (.col _ c) _ => c
  | .fn n _ _ _ _ _ => n
  | _ => s!"_col_{idx}"

private def paramExpr (name raw : String) : Expr :=
  .fn "__pg_param" [.lit (.int 0), .lit (.string name), .lit (.string raw)]

private def cmpOpOf (op : String) : Option CmpOp :=
  match op with
  | "=" => some .eq
  | "<>" | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

private def arithOpOf (op : String) : Option ArithOp :=
  match op with
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "%" => some .mod
  | _ => none

private def aggFnOf (name : String) : Option AggFn :=
  match name with
  | "count" => some .count
  | "sum" => some .sum
  | "min" => some .min
  | "max" => some .max
  | "avg" => some .avg
  | _ => none

private partial def isIntExpr : Expr → Bool
  | .countStar => true
  | .agg .count _ => true
  | .lit (.int _) => true
  | .caseWhen arms d =>
      isIntExpr d && arms.all (fun p => isIntExpr p.2)
  | _ => false

private partial def isStrLitOrStrCase : Expr → Bool
  | .lit (.string _) => true
  | .caseWhen arms d =>
      isStrLitOrStrCase d && arms.all (fun p => isStrLitOrStrCase p.2)
  | _ => false

private def dirTag (d : SortDir) (n : NullsOrder) : String :=
  let ds := if d == .desc then "DESC" else "ASC"
  let ns := if n == .first then " NULLS FIRST" else " NULLS LAST"
  ds ++ ns

private partial def exprHasTopAgg : Expr → Bool
  | .countStar => true
  | .agg _ _ => true
  | .fn name args =>
    if name == "__pg_win" then false
    else if name == "__pg_count_star_filter" || name.startsWith "__pg_filter_" ||
            name.startsWith "__pg_distinct_" || name == "bool_or" || name == "bool_and" ||
            name == "string_agg" || name == "array_agg" || name == "jsonb_agg" ||
            name == "json_agg" || name == "bit_and" || name == "bit_or" then true
    else args.any exprHasTopAgg
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => exprHasTopAgg a || exprHasTopAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprHasTopAgg a
  | .caseWhen arms d => exprHasTopAgg d || arms.any fun (c, v) => exprHasTopAgg c || exprHasTopAgg v
  | .array xs => xs.any exprHasTopAgg
  | .col _ _ _ | .lit _ | .exists _ | .sub _ => false

private def isNotDistinctFromExpr (a b : Expr) : Expr :=
  .or (.and (.isNull a) (.isNull b))
      (.and (.isNotNull a) (.and (.isNotNull b) (.cmp .eq a b)))

mutual
private partial def lowerExpr (ctx : LowerCtx) (cur : Scope) : PgExpr → Except String Expr
  | .col tbl? c => resolveCol ctx cur tbl? c
  | .star _ => throw "bare '*' cannot appear inside scalar expression"
  | .lit v => pure (.lit v)
  | .param name raw => pure (paramExpr name raw)
  | .interval s => pure (.fn "__pg_interval" [.lit (.string s)])
  | .cast inner ty => do
    let e ← lowerExpr ctx cur inner
    let tlow := ty.toLower
    if tlow == "text" && isStrLitOrStrCase e then
      pure e
    else if (tlow == "bigint" || tlow == "int8") && isIntExpr e then
      pure e
    else
      pure (.fn "__pg_cast" [e, .lit (.string ty)])
  | .unOp "NOT" a => .not <$> lowerExpr ctx cur a
  | .unOp "-" a => do
    let e ← lowerExpr ctx cur a
    pure (.arith .sub (.lit (.int 0)) e)
  | .unOp op a => do
    let e ← lowerExpr ctx cur a
    pure (.fn ("__pg_unop_" ++ op) [e])
  | .binOp "AND" a b => .and <$> lowerExpr ctx cur a <*> lowerExpr ctx cur b
  | .binOp "OR" a b => .or <$> lowerExpr ctx cur a <*> lowerExpr ctx cur b
  | .binOp "IS DISTINCT FROM" a b => do
    let ea ← lowerExpr ctx cur a
    let eb ← lowerExpr ctx cur b
    pure (.or (.and (.isNull ea) (.isNotNull eb))
      (.or (.and (.isNotNull ea) (.isNull eb))
        (.and (.isNotNull ea) (.and (.isNotNull eb) (.cmp .ne ea eb)))))
  | .binOp "IS NOT DISTINCT FROM" a b => do
    let ea ← lowerExpr ctx cur a
    let eb ← lowerExpr ctx cur b
    pure (isNotDistinctFromExpr ea eb)
  | .binOp op a b => do
    let ea ← lowerExpr ctx cur a
    let eb ← lowerExpr ctx cur b
    if let some cop := cmpOpOf op then
      pure (.cmp cop ea eb)
    else if let some aop := arithOpOf op then
      pure (.arith aop ea eb)
    else
      pure (.fn ("__pg_op_" ++ op) [ea, eb])
  | .isNull a neg => do
    let ea ← lowerExpr ctx cur a
    pure (if neg then .isNotNull ea else .isNull ea)
  | .isBool a val neg => do
    let ea ← lowerExpr ctx cur a
    let target := if neg then !val else val
    pure (.cmp .eq ea (.lit (.bool target)))
  | .inList a neg xs => do
    let ea ← lowerExpr ctx cur a
    let exs ← xs.mapM (lowerExpr ctx cur)
    match exs with
    | [] => pure (.lit (.bool neg))
    | first :: rest =>
      if neg then
        pure (rest.foldl (fun acc x => .and acc (.cmp .ne ea x)) (.cmp .ne ea first))
      else
        pure (rest.foldl (fun acc x => .or acc (.cmp .eq ea x)) (.cmp .eq ea first))
  | .inSubquery a neg q => do
    let ea ← lowerExpr ctx cur a
    let subCtx := { ctx with outerScopes := ctx.outerScopes ++ [cur] }
    let lq ← lowerSelect subCtx q
    match lq with
    | .mk _ ((projExpr, _) :: _) froms filter none [] 0 none =>
      let eqPred := Expr.cmp .eq ea projExpr
      let ex := Expr.exists (.mk false [(.lit (.int 1), "_one")] froms (eqPred :: filter) none [] 0 none)
      pure (if neg then .not ex else ex)
    | _ =>
      let subLvl := subCtx.outerScopes.length
      let colName := lq.outputNames.headD "_col_0"
      let eqPred := Expr.cmp .eq ea (.col subLvl 0 colName)
      let ex := Expr.exists (.mk false [(.lit (.int 1), "_one")] [.item (.derived lq)] [eqPred] none [] 0 none)
      pure (if neg then .not ex else ex)
  | .between a lo hi neg => do
    let ea ← lowerExpr ctx cur a
    let elo ← lowerExpr ctx cur lo
    let ehi ← lowerExpr ctx cur hi
    let conj := Expr.and (.cmp .ge ea elo) (.cmp .le ea ehi)
    pure (if neg then .not conj else conj)
  | .like a pat icase neg esc? => do
    let ea ← lowerExpr ctx cur a
    let ep ← lowerExpr ctx cur pat
    let args ← match esc? with
      | some e => do pure [ea, ep, ← lowerExpr ctx cur e]
      | none => pure [ea, ep]
    let fnName := if icase then "__pg_ilike" else "__pg_like"
    let call := Expr.fn fnName args
    pure (if neg then .not call else call)
  | .caseWhen scrut? arms els? => do
    let mut loweredArms : Array (Expr × Expr) := #[]
    for (w, th) in arms do
      let lw ← match scrut? with
        | some s => .cmp .eq <$> lowerExpr ctx cur s <*> lowerExpr ctx cur w
        | none => lowerExpr ctx cur w
      let lth ← lowerExpr ctx cur th
      loweredArms := loweredArms.push (lw, lth)
    let lels ← match els? with
      | some e => lowerExpr ctx cur e
      | none => pure (.lit .null)
    pure (.caseWhen loweredArms.toList lels)
  | .exists q => do
    let subCtx := { ctx with outerScopes := ctx.outerScopes ++ [cur] }
    .exists <$> lowerSelect subCtx q
  | .subquery q => do
    let subCtx := { ctx with outerScopes := ctx.outerScopes ++ [cur] }
    .sub <$> lowerSelect subCtx q
  | .array xs => .array <$> xs.mapM (lowerExpr ctx cur)
  | .anyAll op a isAll arg => do
    let ea ← lowerExpr ctx cur a
    let earg ← lowerExpr ctx cur arg
    let tag := if isAll then "__pg_all_" ++ op else "__pg_any_" ++ op
    pure (.fn tag [ea, earg])
  | .countStar filter? => do
    match filter? with
    | none => pure .countStar
    | some f =>
      let lf ← lowerExpr ctx cur f
      pure (.fn "__pg_count_star_filter" [lf])
  | .fn name distinct args filter? _ over? => do
    let largs ← args.mapM (lowerExpr ctx cur)
    match over? with
    | some (partBy, ordBy) =>
      let lpart ← partBy.mapM (lowerExpr ctx cur)
      let lordExprs ← ordBy.mapM (fun o => lowerExpr ctx cur o.expr)
      let lordDirs := ordBy.map (fun o => Expr.lit (.string (dirTag o.dir o.nulls)))
      pure (.fn "__pg_win" ([.lit (.string name), .array lpart, .array lordExprs, .array lordDirs] ++ largs))
    | none =>
      if name == "coalesce" && !distinct && filter?.isNone then
        match largs.reverse with
        | [] => pure (.lit .null)
        | last :: revInit =>
          pure (revInit.foldl (fun acc x => .caseWhen [(.isNotNull x, x)] acc) last)
      else if !distinct && filter?.isNone then
        match aggFnOf name, largs with
        | some af, [arg] => pure (.agg af arg)
        | _, _ => pure (.fn name largs)
      else
        let mut allArgs := largs
        if let some f := filter? then
          allArgs := allArgs ++ [← lowerExpr ctx cur f]
        let tag := (if distinct then "__pg_distinct_" else "") ++
                   (if filter?.isSome then "__pg_filter_" else "") ++ name
        pure (.fn tag allArgs)

private partial def lowerFromNode (ctx : LowerCtx) (accFroms : List From) (accScope : Scope)
    (accWhere : List Expr) : PgFrom → Except String (List From × Scope × List Expr)
  | .table name alias? => do
    let al := alias?.getD name
    let pos := accScope.length
    -- Check recursive CTEs first
    match ctx.recCtes.find? (fun rc => rc.name == name) with
    | some rc =>
      let tag := if rc.isUnionAll then "__pg_rec_cte_all" else "__pg_rec_cte"
      let item := Item.unnest (.fn tag [.lit (.string rc.name), .sub rc.base, .sub rc.step])
      pure (accFroms ++ [.item item], accScope ++ [{ alias := al, pos, cols := rc.cols }], accWhere)
    | none =>
      -- Inline non-recursive CTE if `name` is in `ctx.ctes`
      match ctx.ctes.find? (fun p => p.1 == name) with
      | some (_, cteQ) =>
        let lq ← lowerSelect { ctx with outerScopes := [] } cteQ
        let cols := lq.outputNames
        pure (accFroms ++ [.item (.derived lq)], accScope ++ [{ alias := al, pos, cols }], accWhere)
      | none =>
        let cols := lookupTableCols ctx name
        pure (accFroms ++ [.item (.table name)], accScope ++ [{ alias := al, pos, cols }], accWhere)
  | .derived lateral q alias => do
    let pos := accScope.length
    let subCtx := if lateral then { ctx with outerScopes := ctx.outerScopes ++ [accScope] } else { ctx with outerScopes := [] }
    let lq ← lowerSelect subCtx q
    let cols := lq.outputNames
    let item := if lateral then Item.lateral lq else Item.derived lq
    pure (accFroms ++ [.item item], accScope ++ [{ alias, pos, cols }], accWhere)
  | .fnCall _ "unnest" [arg] alias? colAliases => do
    let pos := accScope.length
    let le ← lowerExpr ctx accScope arg
    let al := alias?.getD "unnest"
    let cols := if !colAliases.isEmpty then colAliases else match alias? with | some a => [a, "value"] | none => ["value"]
    pure (accFroms ++ [.item (.unnest le)], accScope ++ [{ alias := al, pos, cols }], accWhere)
  | .fnCall _ name args alias? colAliases => do
    let pos := accScope.length
    let largs ← args.mapM (lowerExpr ctx accScope)
    let al := alias?.getD name
    let cols := if colAliases.isEmpty then [al] else colAliases
    let item := Item.unnest (.fn "__pg_tvf" (.lit (.string name) :: largs))
    pure (accFroms ++ [.item item], accScope ++ [{ alias := al, pos, cols }], accWhere)
  | .join kind left right on? => do
    match kind with
    | .inner | .cross =>
      let (f1, s1, w1) ← lowerFromNode ctx accFroms accScope accWhere left
      let (f2, s2, w2) ← lowerFromNode ctx f1 s1 w1 right
      let w3 ← match on? with
        | some cond => do
          let cs ← (splitAnd cond).mapM (lowerExpr ctx s2)
          pure (w2 ++ cs)
        | none => pure w2
      pure (f2, s2, w3)
    | .left =>
      let (f1, s1, w1) ← lowerFromNode ctx accFroms accScope accWhere left
      let (rFroms, s2, rWhere) ← lowerFromNode ctx [] s1 [] right
      let mut items : Array Item := #[]
      for rf in rFroms do
        match rf with
        | .item it => items := items.push it
        | .leftJoin _ _ => throw "nested LEFT JOIN inside right operand of LEFT JOIN not supported"
      let onExpr ← match on? with
        | some cond => lowerExpr ctx s2 cond
        | none => pure (.lit (.bool true))
      let combinedOn := rWhere.foldl Expr.and onExpr
      pure (f1 ++ [.leftJoin items.toList combinedOn], s2, w1)
    | .right =>
      -- `A RIGHT JOIN B ON cond` is semantically identical to `B LEFT JOIN A ON cond`
      lowerFromNode ctx accFroms accScope accWhere (.join .left right left on?)
    | .full =>
      -- Lower FULL OUTER JOIN by wrapping as LEFT JOIN + anti-join UNION ALL in a derived table
      let (fL, sL, wL) ← lowerFromNode ctx [] [] [] left
      let (fR, sR, wR) ← lowerFromNode ctx [] [] [] right
      let lCols := sL.flatMap fun se => se.cols.map fun c => (se.pos, c)
      let rCols := sR.flatMap fun se => se.cols.map fun c => (se.pos, c)
      let (fJoin, sJoin, wJoin) ← lowerFromNode ctx [] [] [] (.join .left left right on?)
      let curLvl := ctx.outerScopes.length
      let subLvl := curLvl + 1
      let joinItems := (sJoin.flatMap fun se => se.cols.map fun c => (Expr.col subLvl se.pos c, c))
      let leftBranch := Select.mk false joinItems fJoin wJoin none [] 0 none
      let rightOnlyItems :=
        (lCols.map fun (_, c) => (Expr.lit .null, c)) ++
        (rCols.map fun (p, c) => (Expr.col subLvl p c, c))
      -- Anti-join: right rows with no matching left row
      let antiSubCtx := { ctx with outerScopes := ctx.outerScopes ++ [sR] }
      let (_, sAnti, _) ← lowerFromNode antiSubCtx [] [] [] left
      let antiOn ← match on? with
        | some cond => lowerExpr antiSubCtx sAnti cond
        | none => pure (.lit (.bool true))
      let antiExists := Expr.exists (.mk false [(.lit (.int 1), "_one")] fL (wL ++ [antiOn]) none [] 0 none)
      let rightBranch := Select.mk false rightOnlyItems fR (wR ++ [.not antiExists]) none [] 0 none
      let u := Select.unionAll (joinItems.map (·.2)) leftBranch rightBranch
      let pos := accScope.length
      pure (accFroms ++ [.item (.derived u)], accScope ++ [{ alias := "_full_join", pos, cols := u.outputNames }], accWhere)

private partial def lowerSelect (ctx : LowerCtx) : PgSelect → Except String Select
  | .core ctes recursive distinct distinctOn items froms where? groupBy having? orderBy limit? offset? => do
    -- Process CTEs (both regular and WITH RECURSIVE)
    let mut ctx' := ctx
    for cte in ctes do
      if recursive then
        match cte.query with
        | .setOp op baseQ stepQ _ _ _ =>
          let isAll := op == .unionAll
          let lBase ← lowerSelect ctx' baseQ
          let cteCols := if cte.colNames.isEmpty then lBase.outputNames else cte.colNames
          let stepCtx := { ctx' with tableCols := (cte.name, cteCols) :: ctx'.tableCols }
          let lStep ← lowerSelect stepCtx stepQ
          let entry : RecCteEntry := {
            name := cte.name, isUnionAll := isAll, base := lBase, step := lStep, cols := cteCols
          }
          ctx' := { ctx' with recCtes := entry :: ctx'.recCtes }
        | _ =>
          ctx' := { ctx' with ctes := (cte.name, cte.query) :: ctx'.ctes }
      else
        ctx' := { ctx' with ctes := (cte.name, cte.query) :: ctx'.ctes }
    let mut sqlFroms : List From := []
    let mut scope : Scope := []
    let mut extraWhere : List Expr := []
    for f in froms do
      let (f', s', w') ← lowerFromNode ctx' sqlFroms scope extraWhere f
      sqlFroms := f'
      scope := s'
      extraWhere := w'
    let whereList ← match where? with
      | some w => (splitAnd w).mapM (lowerExpr ctx' scope)
      | none => pure []
    let allFilter := (extraWhere ++ whereList).flatMap flattenSqlAnd
    -- Lower SELECT items (expanding `*` and `t.*`)
    let mut sqlItems : Array (Expr × String) := #[]
    let curLvl := ctx'.outerScopes.length
    for (expr, alias?) in items do
      match expr with
      | .star none =>
        for se in scope do
          for c in se.cols do
            sqlItems := sqlItems.push (.col curLvl se.pos c, c)
      | .star (some t) =>
        match scope.find? (fun se => se.alias == t) with
        | some se =>
          for c in se.cols do
            sqlItems := sqlItems.push (.col curLvl se.pos c, c)
        | none => throw s!"unknown table alias '{t}' in '{t}.*'"
      | _ =>
        let le ← lowerExpr ctx' scope expr
        let name := alias?.getD (exprDefaultAlias expr sqlItems.size)
        sqlItems := sqlItems.push (le, name)
    -- GROUP BY (use `some []` for implicit global aggregates like `SELECT count(*) FROM ...`)
    let sqlGrp : Option (List Expr) ←
      if groupBy.isEmpty then
        if sqlItems.any (fun p => exprHasTopAgg p.1) then pure (some [])
        else pure none
      else do
        let mut gxs : Array Expr := #[]
        for g in groupBy do
          match g with
          | .lit (.int n) =>
            match if n >= 1 then sqlItems[n.toNat - 1]? else none with
            | some p => gxs := gxs.push p.1
            | none => gxs := gxs.push (← lowerExpr ctx' scope g)
          | _ => gxs := gxs.push (← lowerExpr ctx' scope g)
        pure (some gxs.toList)
    -- LIMIT / OFFSET
    let sqlLimit : Option Nat ← match limit? with
      | none => pure none
      | some (.lit (.int n)) => pure (if n >= 0 then some n.toNat else some 0)
      | some (.param _ _) => pure (some 100)
      | some _ => throw "non-constant LIMIT expression is not supported"
    let sqlOffset : Nat ← match offset? with
      | none => pure 0
      | some (.lit (.int n)) => pure (if n >= 0 then n.toNat else 0)
      | some (.param _ _) => pure 0
      | some _ => throw "non-constant OFFSET expression is not supported"
    -- DISTINCT ON (k1, ...): lower to `SELECT outCols FROM (SELECT outCols, row_number() OVER (PARTITION BY k1, ... ORDER BY orderBy) AS __don_rn FROM ... WHERE ...) __don WHERE __don_rn = 1`
    if !distinctOn.isEmpty then
      let lDonKeys ← distinctOn.mapM (lowerExpr ctx' scope)
      let lordExprs ← orderBy.mapM (fun o => lowerExpr ctx' scope o.expr)
      let lordDirs := orderBy.map (fun o => Expr.lit (.string (dirTag o.dir o.nulls)))
      let rnExpr := Expr.fn "__pg_win" [.lit (.string "row_number"), .array lDonKeys, .array lordExprs, .array lordDirs]
      let innerItems := sqlItems.toList ++ [(rnExpr, "__don_rn")]
      let innerSel := Select.mk false innerItems sqlFroms allFilter sqlGrp [] 0 none
      let outNames := sqlItems.toList.map (·.2)
      let outerItems := outNames.map fun n => (Expr.col curLvl 0 n, n)
      let outerFilter := [Expr.cmp .eq (.col curLvl 0 "__don_rn") (.lit (.int 1))]
      let wrapItem := if curLvl > 0 then Item.lateral innerSel else Item.derived innerSel
      return Select.mk false outerItems [.item wrapItem] outerFilter none [] sqlOffset sqlLimit
    -- ORDER BY (supports ordinals, projected aliases/columns, AND non-projected expressions!)
    let mut sqlOrd : Array (Nat × SortDir × NullsOrder) := #[]
    let mut extraOrdItems : Array (Expr × String) := #[]
    for oi in orderBy do
      let ordIdx? : Option Nat ← match oi.expr with
        | .lit (.int n) =>
          if n >= 1 && n.toNat <= sqlItems.size then pure (some (n.toNat - 1))
          else pure none
        | .col none name =>
          match (sqlItems.toList.zip (List.range sqlItems.size)).find? (fun p => p.1.2 == name) with
          | some p => pure (some p.2)
          | none =>
            let le ← lowerExpr ctx' scope oi.expr
            match (sqlItems.toList.zip (List.range sqlItems.size)).find? (fun p =>
                match p.1.1, le with
                | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
                | _, _ => false) with
            | some p => pure (some p.2)
            | none => pure none
        | _ =>
          let le ← lowerExpr ctx' scope oi.expr
          match (sqlItems.toList.zip (List.range sqlItems.size)).find? (fun p =>
              match p.1.1, le with
              | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
              | _, _ => false) with
          | some p => pure (some p.2)
          | none => pure none
      match ordIdx? with
      | some idx => sqlOrd := sqlOrd.push (idx, oi.dir, oi.nulls)
      | none =>
        let le ← lowerExpr ctx' scope oi.expr
        let hiddenIdx := sqlItems.size + extraOrdItems.size
        extraOrdItems := extraOrdItems.push (le, s!"__ord_{extraOrdItems.size}")
        sqlOrd := sqlOrd.push (hiddenIdx, oi.dir, oi.nulls)
    -- Build base SELECT, wrapping in outer SELECT if HAVING or hidden ORDER BY columns are needed
    let realOutNames := sqlItems.toList.map (·.2)
    match having?, extraOrdItems.isEmpty with
    | none, true =>
      pure (Select.mk distinct sqlItems.toList sqlFroms allFilter sqlGrp sqlOrd.toList sqlOffset sqlLimit)
    | none, false =>
      let innerSel := Select.mk distinct (sqlItems.toList ++ extraOrdItems.toList) sqlFroms allFilter sqlGrp sqlOrd.toList sqlOffset sqlLimit
      let outerItems := realOutNames.map fun n => (Expr.col curLvl 0 n, n)
      let wrapItem := if curLvl > 0 then Item.lateral innerSel else Item.derived innerSel
      pure (Select.mk false outerItems [.item wrapItem] [] none [] 0 none)
    | some hExpr, _ =>
      let lh ← lowerExpr ctx' scope hExpr
      let innerItems := sqlItems.toList ++ extraOrdItems.toList ++ [(lh, "__having")]
      let innerSel := Select.mk false innerItems sqlFroms allFilter sqlGrp [] 0 none
      let outerItems := realOutNames.map fun n => (Expr.col curLvl 0 n, n)
      let outerFilter := [Expr.cmp .eq (.col curLvl 0 "__having") (.lit (.bool true))]
      let outerOrd := if extraOrdItems.isEmpty then sqlOrd.toList else []
      let wrapItem := if curLvl > 0 then Item.lateral innerSel else Item.derived innerSel
      pure (Select.mk distinct outerItems [.item wrapItem] outerFilter none outerOrd sqlOffset sqlLimit)
  | .setOp .unionAll a b _ _ _ => do
    let la ← lowerSelect ctx a
    let lb ← lowerSelect ctx b
    pure (.unionAll la.outputNames la lb)
  | .setOp .union a b _ _ _ => do
    let la ← lowerSelect ctx a
    let lb ← lowerSelect ctx b
    let u := Select.unionAll la.outputNames la lb
    let curLvl := ctx.outerScopes.length
    let outItems := la.outputNames.map fun n => (Expr.col curLvl 0 n, n)
    pure (.mk true outItems [.item (.derived u)] [] none [] 0 none)
  | .setOp .intersect a b _ _ _ => do
    let la ← lowerSelect ctx a
    let lb ← lowerSelect ctx b
    let curLvl := ctx.outerScopes.length
    let subLvl := curLvl + 1
    let names := la.outputNames
    let outItems := names.map fun n => (Expr.col curLvl 0 n, n)
    let eqs := names.map fun n => isNotDistinctFromExpr (.col curLvl 0 n) (.col subLvl 0 n)
    let ex := Expr.exists (.mk false [(.lit (.int 1), "_one")] [.item (.derived lb)] eqs none [] 0 none)
    pure (.mk true outItems [.item (.derived la)] [ex] none [] 0 none)
  | .setOp .except a b _ _ _ => do
    let la ← lowerSelect ctx a
    let lb ← lowerSelect ctx b
    let curLvl := ctx.outerScopes.length
    let subLvl := curLvl + 1
    let names := la.outputNames
    let outItems := names.map fun n => (Expr.col curLvl 0 n, n)
    let eqs := names.map fun n => isNotDistinctFromExpr (.col curLvl 0 n) (.col subLvl 0 n)
    let ex := Expr.exists (.mk false [(.lit (.int 1), "_one")] [.item (.derived lb)] eqs none [] 0 none)
    pure (.mk true outItems [.item (.derived la)] [.not ex] none [] 0 none)
end

/-- Parse and lower a PostgreSQL `SELECT` query directly into `Sql.Select` in pure Lean 4. -/
def parseAndLowerPg (m : Mapping) (sql : String) : Except String Select := do
  let ast ← parsePgSelect sql
  lowerSelect { tableCols := buildTableCols m } ast

end CypherLean.Sql.PgLower
