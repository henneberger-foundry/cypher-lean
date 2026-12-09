import CypherLean.GraphIR

/-!
# PostgreSQL SQL Parser (Pure Lean 4)

A self-contained recursive-descent parser for PostgreSQL 16 `SELECT` queries
(including CTEs, `WITH RECURSIVE`, `DISTINCT ON`, `JOIN`/`LATERAL`, `CASE`,
`EXISTS`, `IN (SELECT ...)`, `CAST`/`::`, `FILTER (WHERE ...)`, `OVER (...)`,
JSONB operators `->`/`->>`, `ANY`/`ALL`, `ARRAY[...]`, `UNION`/`INTERSECT`/`EXCEPT`,
and positional/named bind parameters `$1`, `@name`, `sqlc.arg`/`sqlc.narg`/`sqlc.embed`).
-/

namespace CypherLean.Sql.PgAst

open CypherLean.GraphIR

inductive PgJoinKind where
  | inner | left | right | full | cross
  deriving BEq, Repr, Inhabited

inductive PgSetOp where
  | union | unionAll | intersect | except
  deriving BEq, Repr, Inhabited

mutual
inductive PgExpr where
  | col (table? : Option String) (name : String)
  | star (table? : Option String)
  | lit (value : Lit)
  | param (name : String) (raw : String)
  | cast (e : PgExpr) (typeName : String)
  | binOp (op : String) (a b : PgExpr)
  | unOp (op : String) (a : PgExpr)
  | isNull (a : PgExpr) (neg : Bool)
  | isBool (a : PgExpr) (val : Bool) (neg : Bool)
  | inList (a : PgExpr) (neg : Bool) (xs : List PgExpr)
  | inSubquery (a : PgExpr) (neg : Bool) (q : PgSelect)
  | between (a lo hi : PgExpr) (neg : Bool)
  | like (a pat : PgExpr) (icase : Bool) (neg : Bool) (esc? : Option PgExpr)
  | caseWhen (scrut? : Option PgExpr) (arms : List (PgExpr × PgExpr)) (els? : Option PgExpr)
  | exists (q : PgSelect)
  | subquery (q : PgSelect)
  | array (xs : List PgExpr)
  | anyAll (op : String) (a : PgExpr) (isAll : Bool) (arg : PgExpr)
  | fn (name : String) (distinct : Bool) (args : List PgExpr)
       (filter? : Option PgExpr) (orderBy : List PgOrderItem)
       (over? : Option (List PgExpr × List PgOrderItem))
  | countStar (filter? : Option PgExpr)
  | interval (val : String)
  deriving Inhabited

structure PgOrderItem where
  expr : PgExpr
  dir : SortDir := .asc
  nulls : NullsOrder := .last

inductive PgFrom where
  | table (name : String) (alias? : Option String)
  | derived (lateral : Bool) (q : PgSelect) (alias : String)
  | fnCall (lateral : Bool) (name : String) (args : List PgExpr)
           (alias? : Option String) (colAliases : List String)
  | join (kind : PgJoinKind) (left right : PgFrom) (on? : Option PgExpr)
  deriving Inhabited

structure PgCte where
  name : String
  colNames : List String := []
  query : PgSelect

inductive PgSelect where
  | core (ctes : List PgCte) (recursive : Bool)
         (distinct : Bool) (distinctOn : List PgExpr)
         (items : List (PgExpr × Option String))
         (froms : List PgFrom)
         (where? : Option PgExpr)
         (groupBy : List PgExpr)
         (having? : Option PgExpr)
         (orderBy : List PgOrderItem)
         (limit? : Option PgExpr)
         (offset? : Option PgExpr)
  | setOp (op : PgSetOp) (left right : PgSelect)
          (orderBy : List PgOrderItem)
          (limit? : Option PgExpr)
          (offset? : Option PgExpr)
  deriving Inhabited
end

instance : Inhabited PgOrderItem := ⟨{ expr := .lit .null, dir := .asc, nulls := .last }⟩
instance : Inhabited PgCte := ⟨{ name := "", query := default }⟩

end CypherLean.Sql.PgAst

namespace CypherLean.Sql.PgParser

open CypherLean.GraphIR
open CypherLean.Sql.PgAst

/-! ## Tokenizer -/

private inductive TokKind where
  | word | qident | str | intLit | realLit | param | sym | eof
  deriving BEq, Inhabited

private structure Tok where
  kind : TokKind
  text : String
  pos : Nat
  deriving Inhabited

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

private partial def skipBlockComment (cs : Array Char) (i depth : Nat) : Except String Nat := do
  if i + 1 >= cs.size then throw "unterminated /* block comment"
  if cs[i]! == '/' && cs[i + 1]! == '*' then
    skipBlockComment cs (i + 2) (depth + 1)
  else if cs[i]! == '*' && cs[i + 1]! == '/' then
    if depth == 1 then pure (i + 2) else skipBlockComment cs (i + 2) (depth - 1)
  else
    skipBlockComment cs (i + 1) depth

private partial def skipLineComment (cs : Array Char) (i : Nat) : Nat :=
  if i >= cs.size then i
  else if cs[i]! == '\n' then i + 1
  else skipLineComment cs (i + 1)

private partial def readQuoted (cs : Array Char) (q : Char) (i : Nat) (acc : String := "") :
    Except String (String × Nat) := do
  let some c := cs[i]? | throw s!"unterminated quoted literal at {i}"
  if c == q then
    if cs[i + 1]? == some q then
      readQuoted cs q (i + 2) (acc.push q)
    else
      pure (acc, i + 1)
  else
    readQuoted cs q (i + 1) (acc.push c)

private partial def readWhile (cs : Array Char) (p : Char → Bool) (i : Nat) (acc : String := "") :
    String × Nat :=
  match cs[i]? with
  | some c => if p c then readWhile cs p (i + 1) (acc.push c) else (acc, i)
  | none => (acc, i)

private partial def tokenizeLoop (cs : Array Char) (i : Nat) (acc : Array Tok) :
    Except String (Array Tok) := do
  if i >= cs.size then
    return acc.push { kind := .eof, text := "", pos := i }
  let c := cs[i]!
  if c.isWhitespace then
    tokenizeLoop cs (i + 1) acc
  else if c == '-' && cs[i + 1]? == some '-' then
    tokenizeLoop cs (skipLineComment cs (i + 2)) acc
  else if c == '/' && cs[i + 1]? == some '*' then
    let j ← skipBlockComment cs (i + 2) 1
    tokenizeLoop cs j acc
  else if c == '\'' then
    let (s, j) ← readQuoted cs '\'' (i + 1)
    tokenizeLoop cs j (acc.push { kind := .str, text := s, pos := i })
  else if (c == 'E' || c == 'e') && cs[i + 1]? == some '\'' then
    let (s, j) ← readQuoted cs '\'' (i + 2)
    tokenizeLoop cs j (acc.push { kind := .str, text := s, pos := i })
  else if c == '"' then
    let (s, j) ← readQuoted cs '"' (i + 1)
    tokenizeLoop cs j (acc.push { kind := .qident, text := s, pos := i })
  else if c == '$' && (cs[i + 1]?.map Char.isDigit).getD false then
    let (digits, j) := readWhile cs Char.isDigit (i + 1)
    tokenizeLoop cs j (acc.push { kind := .param, text := "$" ++ digits, pos := i })
  else if c == '@' && (cs[i + 1]?.map isIdentStart).getD false then
    let (name, j) := readWhile cs isIdentCont (i + 1)
    tokenizeLoop cs j (acc.push { kind := .param, text := "@" ++ name, pos := i })
  else if c.isDigit then
    let (intPart, j) := readWhile cs Char.isDigit i
    if cs[j]? == some '.' && (cs[j + 1]?.map Char.isDigit).getD false then
      let (fracPart, k) := readWhile cs Char.isDigit (j + 1)
      tokenizeLoop cs k (acc.push { kind := .realLit, text := intPart ++ "." ++ fracPart, pos := i })
    else
      tokenizeLoop cs j (acc.push { kind := .intLit, text := intPart, pos := i })
  else if isIdentStart c then
    let (w, j) := readWhile cs isIdentCont i
    tokenizeLoop cs j (acc.push { kind := .word, text := w, pos := i })
  else
    -- Multi-char operators
    let c2 := cs[i + 1]?
    let c3 := cs[i + 2]?
    let two : Option String :=
      match c, c2, c3 with
      | '-', some '>', some '>' => some "->>"
      | '#', some '>', some '>' => some "#>>"
      | ':', some ':', _ => some "::"
      | '<', some '>', _ => some "<>"
      | '!', some '=', _ => some "!="
      | '<', some '=', _ => some "<="
      | '>', some '=', _ => some ">="
      | '|', some '|', _ => some "||"
      | '-', some '>', _ => some "->"
      | '#', some '>', _ => some "#>"
      | '@', some '>', _ => some "@>"
      | '<', some '@', _ => some "<@"
      | '?', some '&', _ => some "?&"
      | '?', some '|', _ => some "?|"
      | _, _, _ => none
    match two with
    | some op => tokenizeLoop cs (i + op.length) (acc.push { kind := .sym, text := op, pos := i })
    | none => tokenizeLoop cs (i + 1) (acc.push { kind := .sym, text := String.singleton c, pos := i })

private def tokenize (s : String) : Except String (Array Tok) :=
  tokenizeLoop s.toList.toArray 0 #[]

/-! ## Parser State & Combinators -/

private structure PState where
  toks : Array Tok
  idx : Nat := 0

private abbrev PM := StateT PState (Except String)

private def peek : PM Tok := do
  let st ← get
  pure (st.toks[st.idx]?.getD { kind := .eof, text := "", pos := 0 })

private def peekN (n : Nat) : PM Tok := do
  let st ← get
  pure (st.toks[st.idx + n]?.getD { kind := .eof, text := "", pos := 0 })

private def advance : PM Tok := do
  let t ← peek
  modify fun st => { st with idx := st.idx + 1 }
  pure t

private def isKw (kw : String) : PM Bool := do
  let t ← peek
  pure (t.kind == .word && t.text.toUpper == kw)

private def isKwAt (n : Nat) (kw : String) : PM Bool := do
  let t ← peekN n
  pure (t.kind == .word && t.text.toUpper == kw)

private def isSym (s : String) : PM Bool := do
  let t ← peek
  pure (t.kind == .sym && t.text == s)

private def eatKw (kw : String) : PM Bool := do
  if ← isKw kw then
    let _ ← advance
    pure true
  else
    pure false

private def expectKw (kw : String) : PM Unit := do
  if ← eatKw kw then pure ()
  else
    let t ← peek
    throw s!"expected keyword '{kw}' at pos {t.pos}, got '{t.text}'"

private def eatSym (s : String) : PM Bool := do
  if ← isSym s then
    let _ ← advance
    pure true
  else
    pure false

private def expectSym (s : String) : PM Unit := do
  if ← eatSym s then pure ()
  else
    let t ← peek
    throw s!"expected '{s}' at pos {t.pos}, got '{t.text}'"

/-- Keywords that cannot be used as implicit (un-`AS`ed) table or column aliases. -/
private def isClauseKw (u : String) : Bool :=
  u ∈ ["FROM", "WHERE", "GROUP", "HAVING", "ORDER", "LIMIT", "OFFSET",
       "JOIN", "INNER", "LEFT", "RIGHT", "FULL", "CROSS", "OUTER", "ON", "USING",
       "UNION", "INTERSECT", "EXCEPT", "WHEN", "THEN", "ELSE", "END",
       "AND", "OR", "INTO", "SET", "VALUES", "FOR", "FETCH", "WINDOW", "LATERAL"]

private def parseIdent : PM String := do
  let t ← peek
  match t.kind with
  | .word => let _ ← advance; pure t.text
  | .qident => let _ ← advance; pure t.text
  | _ => throw s!"expected identifier at pos {t.pos}, got '{t.text}'"

private def parseOptAlias : PM (Option String) := do
  if ← eatKw "AS" then
    some <$> parseIdent
  else
    let t ← peek
    if t.kind == .qident then
      let _ ← advance; pure (some t.text)
    else if t.kind == .word && !isClauseKw t.text.toUpper then
      let _ ← advance; pure (some t.text)
    else
      pure none

private partial def parseTypeName : PM String := do
  let mut parts : Array String := #[]
  -- Handle multi-word PG types like `double precision`, `character varying`, `timestamp with time zone`
  let first ← parseIdent
  parts := parts.push first
  let u := first.toUpper
  if u == "DOUBLE" && (← eatKw "PRECISION") then
    parts := parts.push "precision"
  else if (u == "CHARACTER" || u == "CHAR") && (← eatKw "VARYING") then
    parts := parts.push "varying"
  else if (u == "TIMESTAMP" || u == "TIME") then
    if ← eatKw "WITH" then
      let _ ← expectKw "TIME"
      let _ ← expectKw "ZONE"
      parts := parts.push "with time zone"
    else if ← eatKw "WITHOUT" then
      let _ ← expectKw "TIME"
      let _ ← expectKw "ZONE"
      parts := parts.push "without time zone"
  -- Optional type modifier e.g. numeric(10, 2) or varchar(255)
  if ← eatSym "(" then
    let mut modParts : Array String := #[]
    repeat do
      let t ← advance
      if t.kind == .sym && t.text == ")" then break
      modParts := modParts.push t.text
    parts := parts.push ("(" ++ String.intercalate "" modParts.toList ++ ")")
  -- Optional array brackets `[]`
  let mut res := String.intercalate " " parts.toList
  while (← isSym "[") do
    let _ ← advance
    expectSym "]"
    res := res ++ "[]"
  pure res

/-! ## Expressions & Queries (Mutually Recursive) -/

mutual
private partial def parseExpr : PM PgExpr := parseOr

private partial def parseOr : PM PgExpr := do
  let mut lhs ← parseAnd
  while (← eatKw "OR") do
    let rhs ← parseAnd
    lhs := .binOp "OR" lhs rhs
  pure lhs

private partial def parseAnd : PM PgExpr := do
  let mut lhs ← parseNot
  while (← eatKw "AND") do
    let rhs ← parseNot
    lhs := .binOp "AND" lhs rhs
  pure lhs

private partial def parseNot : PM PgExpr := do
  if ← eatKw "NOT" then
    .unOp "NOT" <$> parseNot
  else
    parseCmp

private partial def parseCmp : PM PgExpr := do
  let mut lhs ← parseConcat
  repeat do
    if ← eatKw "IS" then
      let neg ← eatKw "NOT"
      if ← eatKw "NULL" then
        lhs := .isNull lhs neg
      else if ← eatKw "TRUE" then
        lhs := .isBool lhs true neg
      else if ← eatKw "FALSE" then
        lhs := .isBool lhs false neg
      else if ← eatKw "DISTINCT" then
        expectKw "FROM"
        let rhs ← parseConcat
        lhs := .binOp (if neg then "IS NOT DISTINCT FROM" else "IS DISTINCT FROM") lhs rhs
      else
        let t ← peek
        throw s!"unexpected token after IS at pos {t.pos}: '{t.text}'"
    else if (← isKw "NOT") && ((← isKwAt 1 "IN") || (← isKwAt 1 "LIKE") || (← isKwAt 1 "ILIKE") || (← isKwAt 1 "BETWEEN")) then
      let _ ← advance
      if ← eatKw "IN" then
        lhs ← parseInRhs lhs true
      else if ← eatKw "LIKE" then
        lhs ← parseLikeRhs lhs false true
      else if ← eatKw "ILIKE" then
        lhs ← parseLikeRhs lhs true true
      else if ← eatKw "BETWEEN" then
        let lo ← parseConcat
        expectKw "AND"
        let hi ← parseConcat
        lhs := .between lhs lo hi true
      else break
    else if ← eatKw "IN" then
      lhs ← parseInRhs lhs false
    else if ← eatKw "LIKE" then
      lhs ← parseLikeRhs lhs false false
    else if ← eatKw "ILIKE" then
      lhs ← parseLikeRhs lhs true false
    else if ← eatKw "BETWEEN" then
      let lo ← parseConcat
      expectKw "AND"
      let hi ← parseConcat
      lhs := .between lhs lo hi false
    else
      let t ← peek
      if t.kind == .sym && t.text ∈ ["=", "<>", "!=", "<", "<=", ">", ">=", "~", "~*", "!~", "!~*", "@>", "<@"] then
        let _ ← advance
        let op := if t.text == "!=" then "<>" else t.text
        if ← eatKw "ANY" then
          expectSym "("
          let arg ← parseExpr
          expectSym ")"
          lhs := .anyAll op lhs false arg
        else if ← eatKw "ALL" then
          expectSym "("
          let arg ← parseExpr
          expectSym ")"
          lhs := .anyAll op lhs true arg
        else
          let rhs ← parseConcat
          lhs := .binOp op lhs rhs
      else
        break
  pure lhs

private partial def parseInRhs (lhs : PgExpr) (neg : Bool) : PM PgExpr := do
  expectSym "("
  if (← isKw "SELECT") || (← isKw "WITH") then
    let q ← parseSelect
    expectSym ")"
    pure (.inSubquery lhs neg q)
  else
    let xs ← parseExprList
    expectSym ")"
    pure (.inList lhs neg xs)

private partial def parseLikeRhs (lhs : PgExpr) (icase neg : Bool) : PM PgExpr := do
  let pat ← parseConcat
  let esc? ←
    if ← eatKw "ESCAPE" then some <$> parseConcat
    else pure none
  pure (.like lhs pat icase neg esc?)

private partial def parseConcat : PM PgExpr := do
  let mut lhs ← parseAdd
  repeat do
    let t ← peek
    if t.kind == .sym && t.text ∈ ["||", "->", "->>", "#>", "#>>"] then
      let _ ← advance
      let rhs ← parseAdd
      lhs := .binOp t.text lhs rhs
    else
      break
  pure lhs

private partial def parseAdd : PM PgExpr := do
  let mut lhs ← parseMul
  repeat do
    let t ← peek
    if t.kind == .sym && (t.text == "+" || t.text == "-") then
      let _ ← advance
      let rhs ← parseMul
      lhs := .binOp t.text lhs rhs
    else
      break
  pure lhs

private partial def parseMul : PM PgExpr := do
  let mut lhs ← parseUnary
  repeat do
    let t ← peek
    if t.kind == .sym && (t.text == "*" || t.text == "/" || t.text == "%") then
      let _ ← advance
      let rhs ← parseUnary
      lhs := .binOp t.text lhs rhs
    else
      break
  pure lhs

private partial def parseUnary : PM PgExpr := do
  if ← eatSym "-" then
    let e ← parseUnary
    match e with
    | .lit (.int n) => pure (.lit (.int (-n)))
    | _ => pure (.unOp "-" e)
  else if ← eatSym "+" then
    parseUnary
  else
    parsePostfix

private partial def parsePostfix : PM PgExpr := do
  let mut e ← parsePrimary
  repeat do
    if ← eatSym "::" then
      let ty ← parseTypeName
      e := .cast e ty
    else if ← eatSym "[" then
      let idx ← parseExpr
      expectSym "]"
      e := .binOp "[]" e idx
    else
      break
  pure e

private partial def parseExprList : PM (List PgExpr) := do
  let mut acc : Array PgExpr := #[]
  let first ← parseExpr
  acc := acc.push first
  while (← eatSym ",") do
    let nxt ← parseExpr
    acc := acc.push nxt
  pure acc.toList

private partial def skipBalancedParens : PM Unit := do
  expectSym "("
  let mut depth : Nat := 1
  while depth > 0 do
    let t ← advance
    if t.kind == .eof then throw "unterminated '(' in OVER clause"
    else if t.kind == .sym && t.text == "(" then depth := depth + 1
    else if t.kind == .sym && t.text == ")" then depth := depth - 1

private partial def parsePrimary : PM PgExpr := do
  let t ← peek
  match t.kind with
  | .str =>
    let _ ← advance
    pure (.lit (.string t.text))
  | .intLit =>
    let _ ← advance
    match t.text.toInt? with
    | some n => pure (.lit (.int n))
    | none => throw s!"invalid integer literal '{t.text}'"
  | .realLit =>
    let _ ← advance
    pure (.fn "__pg_real" false [.lit (.string t.text)] none [] none)
  | .param =>
    let _ ← advance
    pure (.param t.text t.text)
  | .sym =>
    if t.text == "*" then
      let _ ← advance
      pure (.star none)
    else if t.text == "(" then
      let _ ← advance
      if (← isKw "SELECT") || (← isKw "WITH") then
        let q ← parseSelect
        expectSym ")"
        pure (.subquery q)
      else
        let e ← parseExpr
        if ← eatSym "," then
          -- Row tuple `(a, b, ...)`
          let rest ← parseExprList
          expectSym ")"
          pure (.fn "__pg_row" false (e :: rest) none [] none)
        else
          expectSym ")"
          pure e
    else
      throw s!"unexpected symbol '{t.text}' in expression at pos {t.pos}"
  | .qident =>
    let name ← parseIdent
    if ← eatSym "." then
      if ← eatSym "*" then pure (.star (some name))
      else
        let col ← parseIdent
        pure (.col (some name) col)
    else
      pure (.col none name)
  | .word =>
    let u := t.text.toUpper
    if u == "NULL" then
      let _ ← advance; pure (.lit .null)
    else if u == "TRUE" then
      let _ ← advance; pure (.lit (.bool true))
    else if u == "FALSE" then
      let _ ← advance; pure (.lit (.bool false))
    else if u == "CURRENT_DATE" || u == "CURRENT_TIMESTAMP" then
      let _ ← advance; pure (.fn u.toLower false [] none [] none)
    else if u == "INTERVAL" then
      let _ ← advance
      let s ← advance
      if s.kind != .str then throw s!"expected string after INTERVAL at pos {s.pos}"
      pure (.interval s.text)
    else if u == "EXISTS" then
      let _ ← advance
      expectSym "("
      let q ← parseSelect
      expectSym ")"
      pure (.exists q)
    else if u == "CASE" then
      parseCase
    else if u == "CAST" then
      let _ ← advance
      expectSym "("
      let inner ← parseExpr
      expectKw "AS"
      let ty ← parseTypeName
      expectSym ")"
      pure (.cast inner ty)
    else if u == "ARRAY" then
      let _ ← advance
      if ← eatSym "[" then
        if ← eatSym "]" then
          pure (.array [])
        else
          let xs ← parseExprList
          expectSym "]"
          pure (.array xs)
      else if ← eatSym "(" then
        let q ← parseSelect
        expectSym ")"
        pure (.fn "__pg_array_subquery" false [.subquery q] none [] none)
      else
        throw s!"expected '[' or '(' after ARRAY at pos {t.pos}"
    else if u == "EXTRACT" then
      let _ ← advance
      expectSym "("
      let field ← parseIdent
      expectKw "FROM"
      let arg ← parseExpr
      expectSym ")"
      pure (.fn "extract" false [.lit (.string field.toLower), arg] none [] none)
    else
      let name ← parseIdent
      -- Qualified name `a.b` or `a.*` or `sqlc.arg(...)` / `sqlc.narg(...)` / `sqlc.embed(...)`
      if ← eatSym "." then
        if ← eatSym "*" then
          pure (.star (some name))
        else
          let sub ← parseIdent
          if ← eatSym "(" then
            if name.toLower == "sqlc" && (sub.toLower == "arg" || sub.toLower == "narg") then
              let argTok ← advance
              let argName := argTok.text
              expectSym ")"
              pure (.param (sub.toLower ++ ":" ++ argName) s!"sqlc.{sub}({argName})")
            else if name.toLower == "sqlc" && sub.toLower == "embed" then
              let tbl ← parseIdent
              expectSym ")"
              pure (.star (some tbl))
            else
              parseFnCallTail (name ++ "." ++ sub)
          else
            pure (.col (some name) sub)
      else if ← eatSym "(" then
        parseFnCallTail name
      else
        pure (.col none name)
  | .eof =>
    throw s!"unexpected end of input in expression at pos {t.pos}"

private partial def parseFnCallTail (name : String) : PM PgExpr := do
  let low := name.toLower
  if low == "count" && (← eatSym "*") then
    expectSym ")"
    let filter? ← parseOptFilter
    let over? ← parseOptOver
    match over? with
    | some ov => pure (.fn "count_star" false [] filter? [] (some ov))
    | none => pure (.countStar filter?)
  else if low == "substring" then
    let first ← parseExpr
    let mut args : List PgExpr := [first]
    if ← eatKw "FROM" then
      let pat ← parseExpr
      args := args ++ [pat]
      if ← eatKw "FOR" then
        let len ← parseExpr
        args := args ++ [len]
    else
      while (← eatSym ",") do
        args := args ++ [← parseExpr]
    expectSym ")"
    let filter? ← parseOptFilter
    let over? ← parseOptOver
    pure (.fn low false args filter? [] over?)
  else
    let distinct ← eatKw "DISTINCT"
    let args ←
      if ← isSym ")" then pure []
      else parseExprList
    let ord ←
      if ← eatKw "ORDER" then
        expectKw "BY"
        parseOrderList
      else pure []
    expectSym ")"
    -- Optional `WITHIN GROUP (ORDER BY ...)`
    if ← eatKw "WITHIN" then
      expectKw "GROUP"
      skipBalancedParens
    let filter? ← parseOptFilter
    let over? ← parseOptOver
    pure (.fn low distinct args filter? ord over?)

private partial def parseOptFilter : PM (Option PgExpr) := do
  if ← eatKw "FILTER" then
    expectSym "("
    expectKw "WHERE"
    let cond ← parseExpr
    expectSym ")"
    pure (some cond)
  else
    pure none

private partial def parseOptOver : PM (Option (List PgExpr × List PgOrderItem)) := do
  if ← eatKw "OVER" then
    if ← eatSym "(" then
      let partBy ←
        if ← eatKw "PARTITION" then
          expectKw "BY"
          parseExprList
        else pure []
      let ordBy ←
        if ← eatKw "ORDER" then
          expectKw "BY"
          parseOrderList
        else pure []
      -- Skip optional frame clause (ROWS/RANGE/GROUPS ...) until matching ')'
      let mut depth : Nat := 1
      while depth > 0 do
        let t ← advance
        if t.kind == .eof then throw "unterminated '(' in OVER clause"
        else if t.kind == .sym && t.text == "(" then depth := depth + 1
        else if t.kind == .sym && t.text == ")" then depth := depth - 1
      pure (some (partBy, ordBy))
    else
      let _ ← parseIdent
      pure (some ([], []))
  else
    pure none

private partial def parseCase : PM PgExpr := do
  expectKw "CASE"
  let scrut? ←
    if ← isKw "WHEN" then pure none
    else some <$> parseExpr
  let mut arms : Array (PgExpr × PgExpr) := #[]
  while (← eatKw "WHEN") do
    let w ← parseExpr
    expectKw "THEN"
    let th ← parseExpr
    arms := arms.push (w, th)
  let els? ←
    if ← eatKw "ELSE" then some <$> parseExpr
    else pure none
  expectKw "END"
  pure (.caseWhen scrut? arms.toList els?)

private partial def parseOrderItem : PM PgOrderItem := do
  let e ← parseExpr
  let dir ←
    if ← eatKw "DESC" then pure SortDir.desc
    else
      let _ ← eatKw "ASC"
      pure SortDir.asc
  let nulls ←
    if ← eatKw "NULLS" then
      if ← eatKw "FIRST" then pure NullsOrder.first
      else
        expectKw "LAST"
        pure NullsOrder.last
    else
      pure (if dir == .desc then NullsOrder.first else NullsOrder.last)
  pure { expr := e, dir, nulls }

private partial def parseOrderList : PM (List PgOrderItem) := do
  let mut acc : Array PgOrderItem := #[]
  acc := acc.push (← parseOrderItem)
  while (← eatSym ",") do
    acc := acc.push (← parseOrderItem)
  pure acc.toList

private partial def parseFromItem : PM PgFrom := do
  let lateral ← eatKw "LATERAL"
  if ← eatSym "(" then
    if (← isKw "SELECT") || (← isKw "WITH") then
      let q ← parseSelect
      expectSym ")"
      let alias ← (← parseOptAlias).getDM (pure "_sub")
      pure (.derived lateral q alias)
    else
      let inner ← parseFromTree
      expectSym ")"
      pure inner
  else
    let first ← parseIdent
    let name ←
      if ← eatSym "." then
        let second ← parseIdent
        pure (first ++ "." ++ second)
      else
        pure first
    if ← eatSym "(" then
      let args ←
        if ← isSym ")" then pure []
        else parseExprList
      expectSym ")"
      -- Optional WITH ORDINALITY
      if ← eatKw "WITH" then
        let _ ← eatKw "ORDINALITY"
      let alias? ← parseOptAlias
      let mut colAliases : List String := []
      if ← eatSym "(" then
        let mut cs : Array String := #[]
        cs := cs.push (← parseIdent)
        while (← eatSym ",") do
          cs := cs.push (← parseIdent)
        expectSym ")"
        colAliases := cs.toList
      pure (.fnCall lateral name.toLower args alias? colAliases)
    else
      let alias? ← parseOptAlias
      pure (.table name alias?)

private partial def parseFromTree : PM PgFrom := do
  let mut lhs ← parseFromItem
  repeat do
    let kind? ←
      if ← eatKw "JOIN" then pure (some PgJoinKind.inner)
      else if ← eatKw "INNER" then expectKw "JOIN"; pure (some PgJoinKind.inner)
      else if ← eatKw "LEFT" then let _ ← eatKw "OUTER"; expectKw "JOIN"; pure (some PgJoinKind.left)
      else if ← eatKw "RIGHT" then let _ ← eatKw "OUTER"; expectKw "JOIN"; pure (some PgJoinKind.right)
      else if ← eatKw "FULL" then let _ ← eatKw "OUTER"; expectKw "JOIN"; pure (some PgJoinKind.full)
      else if ← eatKw "CROSS" then expectKw "JOIN"; pure (some PgJoinKind.cross)
      else pure none
    match kind? with
    | none => break
    | some k =>
      let rhs ← parseFromItem
      let on? ←
        if ← eatKw "ON" then some <$> parseExpr
        else if ← eatKw "USING" then
          expectSym "("
          let _ ← parseExprList
          expectSym ")"
          pure none
        else pure none
      lhs := .join k lhs rhs on?
  pure lhs

private partial def parseFromList : PM (List PgFrom) := do
  let mut acc : Array PgFrom := #[]
  acc := acc.push (← parseFromTree)
  while (← eatSym ",") do
    acc := acc.push (← parseFromTree)
  pure acc.toList

private partial def parseSelectItem : PM (PgExpr × Option String) := do
  let e ← parseExpr
  let alias? ← parseOptAlias
  pure (e, alias?)

private partial def parseSelectItems : PM (List (PgExpr × Option String)) := do
  let mut acc : Array (PgExpr × Option String) := #[]
  acc := acc.push (← parseSelectItem)
  while (← eatSym ",") do
    acc := acc.push (← parseSelectItem)
  pure acc.toList

private partial def parseCtes : PM (List PgCte × Bool) := do
  if !(← eatKw "WITH") then return ([], false)
  let recursive ← eatKw "RECURSIVE"
  let mut acc : Array PgCte := #[]
  repeat do
    let name ← parseIdent
    -- Optional CTE column list `(c1, c2)`
    let mut colNames : List String := []
    if ← eatSym "(" then
      let mut cs : Array String := #[]
      cs := cs.push (← parseIdent)
      while (← eatSym ",") do cs := cs.push (← parseIdent)
      expectSym ")"
      colNames := cs.toList
    expectKw "AS"
    if ← eatKw "NOT" then
      let _ ← expectKw "MATERIALIZED"
    else
      let _ ← eatKw "MATERIALIZED"
    expectSym "("
    let q ← parseSelect
    expectSym ")"
    acc := acc.push { name, colNames, query := q }
    if !(← eatSym ",") then break
  pure (acc.toList, recursive)

private partial def parseCoreSelect (ctes : List PgCte) (recursive : Bool) : PM PgSelect := do
  expectKw "SELECT"
  let mut distinct := false
  let mut distinctOn : List PgExpr := []
  if ← eatKw "DISTINCT" then
    if ← eatKw "ON" then
      expectSym "("
      distinctOn ← parseExprList
      expectSym ")"
    else
      distinct := true
  else
    let _ ← eatKw "ALL"
  let items ← parseSelectItems
  let froms ←
    if ← eatKw "FROM" then parseFromList
    else pure []
  let where? ←
    if ← eatKw "WHERE" then some <$> parseExpr
    else pure none
  let groupBy ←
    if ← eatKw "GROUP" then
      expectKw "BY"
      parseExprList
    else pure []
  let having? ←
    if ← eatKw "HAVING" then some <$> parseExpr
    else pure none
  -- Optional named WINDOW clause (`WINDOW w AS (...), ...`)
  if ← eatKw "WINDOW" then
    repeat do
      let _ ← parseIdent
      expectKw "AS"
      skipBalancedParens
      if !(← eatSym ",") then break
  let orderBy ←
    if ← eatKw "ORDER" then
      expectKw "BY"
      parseOrderList
    else pure []
  let mut limit? : Option PgExpr := none
  let mut offset? : Option PgExpr := none
  -- PostgreSQL allows LIMIT/OFFSET/FETCH in any order
  for _ in [0:3] do
    if ← eatKw "LIMIT" then
      if !(← eatKw "ALL") then
        limit? := some (← parseExpr)
    else if ← eatKw "OFFSET" then
      offset? := some (← parseExpr)
      let _ ← eatKw "ROWS"
      let _ ← eatKw "ROW"
    else if ← eatKw "FETCH" then
      let _ ← eatKw "FIRST"
      let _ ← eatKw "NEXT"
      if !(← isKw "ROW") && !(← isKw "ROWS") then
        limit? := some (← parseExpr)
      else
        limit? := some (.lit (.int 1))
      let _ ← eatKw "ROWS"
      let _ ← eatKw "ROW"
      if ← eatKw "ONLY" then pure ()
      else if ← eatKw "WITH" then
        let _ ← eatKw "TIES"
  -- Optional FOR [NO KEY] UPDATE / FOR [KEY] SHARE locking clauses (repeatable)
  while (← eatKw "FOR") do
    if ← eatKw "NO" then
      expectKw "KEY"
      expectKw "UPDATE"
    else if ← eatKw "KEY" then
      expectKw "SHARE"
    else
      let _ ← advance
    if ← eatKw "OF" then
      let _ ← parseIdent
      while (← eatSym ",") do let _ ← parseIdent
    let _ ← eatKw "NOWAIT"
    if ← eatKw "SKIP" then let _ ← eatKw "LOCKED"
  pure (.core ctes recursive distinct distinctOn items froms where? groupBy having? orderBy limit? offset?)

private partial def parseSelect : PM PgSelect := do
  let (ctes, recursive) ← parseCtes
  let first ←
    if ← eatSym "(" then
      let q ← parseSelect
      expectSym ")"
      pure q
    else
      parseCoreSelect ctes recursive
  let mut lhs := first
  repeat do
    let op? ←
      if ← eatKw "UNION" then
        if ← eatKw "ALL" then pure (some PgSetOp.unionAll)
        else pure (some PgSetOp.union)
      else if ← eatKw "INTERSECT" then
        let _ ← eatKw "ALL"
        pure (some PgSetOp.intersect)
      else if ← eatKw "EXCEPT" then
        let _ ← eatKw "ALL"
        pure (some PgSetOp.except)
      else pure none
    match op? with
    | none => break
    | some op =>
      let rhs ←
        if ← eatSym "(" then
          let q ← parseSelect
          expectSym ")"
          pure q
        else
          parseCoreSelect [] false
      lhs := .setOp op lhs rhs [] none none
  -- Trailing ORDER BY / LIMIT / OFFSET after a setOp
  let res := lhs
  match res with
  | .setOp op a b _ _ _ =>
    let orderBy ←
      if ← eatKw "ORDER" then
        expectKw "BY"
        parseOrderList
      else pure []
    let mut limit? : Option PgExpr := none
    let mut offset? : Option PgExpr := none
    for _ in [0:3] do
      if ← eatKw "LIMIT" then
        if !(← eatKw "ALL") then limit? := some (← parseExpr)
      else if ← eatKw "OFFSET" then
        offset? := some (← parseExpr)
        let _ ← eatKw "ROWS"
        let _ ← eatKw "ROW"
      else if ← eatKw "FETCH" then
        let _ ← eatKw "FIRST"
        let _ ← eatKw "NEXT"
        if !(← isKw "ROW") && !(← isKw "ROWS") then
          limit? := some (← parseExpr)
        else
          limit? := some (.lit (.int 1))
        let _ ← eatKw "ROWS"
        let _ ← eatKw "ROW"
        if ← eatKw "ONLY" then pure ()
        else if ← eatKw "WITH" then
          let _ ← eatKw "TIES"
    while (← eatKw "FOR") do
      if ← eatKw "NO" then
        expectKw "KEY"
        expectKw "UPDATE"
      else if ← eatKw "KEY" then
        expectKw "SHARE"
      else
        let _ ← advance
      if ← eatKw "OF" then
        let _ ← parseIdent
        while (← eatSym ",") do let _ ← parseIdent
      let _ ← eatKw "NOWAIT"
      if ← eatKw "SKIP" then let _ ← eatKw "LOCKED"
    pure (.setOp op a b orderBy limit? offset?)
  | other => pure other
end

/-- Parse a PostgreSQL `SELECT` statement into `PgAst.PgSelect`. -/
def parsePgSelect (sql : String) : Except String PgSelect := do
  let toks ← tokenize sql
  let (sel, st) ← (parseSelect).run { toks := toks, idx := 0 }
  let rem := st.toks[st.idx]?.getD { kind := .eof, text := "", pos := 0 }
  if rem.kind == .eof || (rem.kind == .sym && rem.text == ";") then
    pure sel
  else
    throw s!"unexpected trailing token '{rem.text}' at pos {rem.pos}"

end CypherLean.Sql.PgParser
