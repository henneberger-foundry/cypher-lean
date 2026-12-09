import CypherLean.Optimize.Pipeline
import CypherLean.Optimize.QueryEquiv
import CypherLean.Optimize.DateAndGcRewrite
import CypherLean.Optimize.CandidateKeys
import CypherLean.Materialize.RenderPlainPg

/-!
# Formally Verified PostgreSQL Planner-Gap Linter (`PgLint`)

Runs **only** verified optimization passes that the target PostgreSQL planner
(`pg15` / `pg16`, or `pg17`) does **not** perform automatically, as audited against
PostgreSQL's planner source (`docs/optimization-catalog/research/postgres.json`).

Supports full schema constraints:
- Table columns and `NOT NULL` constraints (`Mapping.tables`),
- Primary keys (`Mapping.nodes`) and `NOT NULL` foreign keys (`Mapping.edges`),
- Additional `UNIQUE NOT NULL` / `UNIQUE NULLS NOT DISTINCT` / non-partial `CREATE UNIQUE INDEX`
  candidate keys (`List CandidateKey`).

When a PG-gap pass fires, `pgLintCleanup` (`constFold` + `caseSimplify` + `boolAlgebraSimplify`
+ `optimizeSql`) tidies the rewritten query (e.g., folding `CASE WHEN TRUE THEN x ELSE y END`
and dropping `AND TRUE` conjuncts left behind by `notNullFold`) without ever triggering on
queries that had no PG-gap findings.

Main theorems (zero `sorry`):
- `pgLintCleanup_sound`, `pgLintCleanup_outputNames`
- `pgLintExact_sound`, `pgLintExact_outputNames`
- `pgLintRun_outputNames`, `pgLintRun_observes`
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

instance : FromWire CandidateKey where
  fromWire? j := do
    let table ← j.getObjValAs? String "table"
    let cols ← j.getObjValAs? (List String) "cols"
    let nullsNotDistinct := (j.getObjValAs? Bool "nullsNotDistinct").toOption.getD false
    pure { table, cols, nullsNotDistinct }

/-- Target PostgreSQL major version for planner-gap filtering. -/
inductive PgTarget where
  | pg15
  | pg16
  | pg17
  deriving Repr, BEq, DecidableEq, Inhabited

def PgTarget.ofString? (s : String) : Option PgTarget :=
  match s.toLower with
  | "pg15" | "15" | "postgres15" => some .pg15
  | "pg16" | "16" | "postgres16" | "postgres" | "pg" => some .pg16
  | "pg17" | "17" | "postgres17" => some .pg17
  | _ => none

def PgTarget.toString : PgTarget → String
  | .pg15 => "pg15"
  | .pg16 => "pg16"
  | .pg17 => "pg17"

/-- A single machine-checked finding produced when a PG-gap optimization rewrites a query. -/
structure PgLintFinding where
  passId : String
  category : String
  title : String
  reason : String
  deriving Repr, BEq

/-- Metadata and transformation for one PostgreSQL planner-gap pass. -/
structure PgLintPass where
  id : String
  category : String
  title : String
  reason : String
  /-- True when PostgreSQL 17 natively implements this optimization (skipped on `pg17`). -/
  fixedInPg17 : Bool := false
  apply : Mapping → Query → Query

/-- Whether a pass is active for `target` and `disabled` pass IDs. -/
def PgLintPass.isActive (target : PgTarget) (disabled : List String) (p : PgLintPass) : Bool :=
  !(disabled.contains p.id) && !(target == .pg17 && p.fixedInPg17)

/-- Exact `evalQuery`-preserving optimization passes that PostgreSQL 16 does not support,
using both PK/FK constraints from `Mapping` and additional `UNIQUE` candidate keys `extra`. -/
def pgExactGapPasses (extra : List CandidateKey := []) : List PgLintPass :=
  [ { id := "subq.scalar-decorrelate"
    , category := "subquery"
    , title := "Correlated scalar aggregate subquery"
    , reason := "PostgreSQL 16 does not decorrelate correlated scalar aggregate subqueries; they run as per-row SubPlans. Rewrite as a grouped LEFT JOIN with an empty-group fallback."
    , apply := fun _ q => countDecorrelate (subqueryDecorrelate q) }
  , { id := "subq.lateral-agg-decorrelate"
    , category := "subquery"
    , title := "Correlated aggregate LATERAL subquery"
    , reason := "PostgreSQL 16 cannot flatten aggregate LATERAL subqueries and executes them once per outer row. Rewrite as a single grouped LEFT JOIN."
    , apply := fun _ q => lateralAggDecorrelate q }
  , { id := "subq.mark-join"
    , category := "subquery"
    , title := "Correlated EXISTS inside OR / CASE"
    , reason := "PostgreSQL 16 pull_up_sublinks cannot pull up correlated EXISTS inside OR or CASE WHEN, leaving a per-row SubPlan. Decorrelate with a LEFT JOIN mark derived table."
    , apply := fun _ q => markJoinDecorrelate q }
  , { id := "subq.correlate-topn-to-rank"
    , category := "subquery"
    , title := "Self-join / correlated aggregate or NOT EXISTS top-1"
    , reason := "PostgreSQL 16 does not rewrite self-joined aggregate subqueries or NOT EXISTS top-1-per-group anti-joins into window functions. Use a single-pass OVER (PARTITION BY ...) window."
    , apply := fun _ q => notExistsTop1ToWindow (windowRewrite q) }
  , { id := "subq.unnest-uncollect"
    , category := "subquery"
    , title := "Correlated LATERAL unnest wrapper"
    , reason := "PostgreSQL 16 does not flatten correlated LATERAL (SELECT ... FROM unnest(...)) subqueries. Use LATERAL unnest(...) directly."
    , apply := fun _ q => unnestCorrelateDecorrelate q }
  , { id := "subq.delim-elim"
    , category := "subquery"
    , title := "Redundant duplicate-elimination join"
    , reason := "PostgreSQL 16 does not eliminate redundant duplicate-elimination joins when the outer key is already unique by primary key."
    , apply := fun m q => delimElim m q }
  , { id := "join.elim-fk"
    , category := "join"
    , title := "Redundant PK-FK inner join"
    , reason := "PostgreSQL 16 does not perform inner-join elimination using NOT NULL foreign keys. When only the referenced primary key is used, drop the redundant join and read the child FK column directly."
    , apply := fun m q => joinElimCount m (joinElim m q) }
  , { id := "join.elim-self"
    , category := "join"
    , title := "Redundant PK / UNIQUE self-join"
    , reason := "PostgreSQL 16 does not eliminate redundant primary-key or UNIQUE NOT NULL self-joins (added in PG 17). Merge the duplicate table scan into one."
    , fixedInPg17 := true
    , apply := fun m q => selfJoinElimCandidateKeys m extra q }
  , { id := "join.redundant-distinct"
    , category := "join"
    , title := "Redundant SELECT DISTINCT"
    , reason := "PostgreSQL 16 does not drop SELECT DISTINCT when output rows are already unique by primary key, UNIQUE constraint, or GROUP BY, causing unnecessary Sort/HashAggregate work."
    , apply := fun m q => constTableDistinctElim m (unionDistinctElim m (distinctElimCandidateKeys m extra q)) }
  , { id := "agg.groupby-elim"
    , category := "aggregate"
    , title := "Redundant GROUP BY on PK / UNIQUE key"
    , reason := "PostgreSQL 16 does not eliminate GROUP BY when grouping on a single table's primary key or UNIQUE constraint with no/singleton aggregates."
    , apply := fun m q => groupByElimCandidateKeys m extra q }
  , { id := "agg.const-keys"
    , category := "aggregate"
    , title := "Constant expression in GROUP BY"
    , reason := "PostgreSQL 16 retains literal constants in GROUP BY key lists; drop constant grouping keys."
    , apply := fun _ q => dropConstGroupByKeys q }
  , { id := "agg.scalar-aggregate-merge"
    , category := "aggregate"
    , title := "Multiple scalar aggregate subqueries over same scan"
    , reason := "PostgreSQL 16 executes separate table scans for each scalar aggregate subquery in a SELECT list. Merge identical (FROM, WHERE) scans into one aggregate query."
    , apply := fun _ q => aggScalarMerge q }
  , { id := "agg.pullup"
    , category := "aggregate"
    , title := "Aggregate pull-up over 1:1 PK join"
    , reason := "PostgreSQL 16 does not pull aggregation above 1:1 primary-key joins."
    , apply := fun m q => aggPullup m q }
  , { id := "agg.reduce-functions"
    , category := "aggregate"
    , title := "Reducible COUNT(not_null) / COUNT(DISTINCT pk)"
    , reason := "PostgreSQL 16 does not rewrite COUNT(not_null_col) or COUNT(DISTINCT pk) on a single table's primary key to COUNT(*)."
    , apply := fun m q => aggReduceFunctions m q }
  , { id := "expr.not-null-fold"
    , category := "expression"
    , title := "Redundant IS [NOT] NULL on NOT NULL column"
    , reason := "PostgreSQL 16 does not fold col IS NULL / col IS NOT NULL using NOT NULL column constraints (added in PG 17)."
    , fixedInPg17 := true
    , apply := fun m q => notNullFold m q }
  , { id := "expr.date-extract-range"
    , category := "expression"
    , title := "Non-sargable EXTRACT(YEAR/MONTH FROM ts) predicate"
    , reason := "PostgreSQL 16 does not rewrite EXTRACT(YEAR/MONTH FROM ts) = c into a half-open range predicate, preventing standard B-tree index scans."
    , apply := fun _ q => dateExtractToRange q }
  , { id := "sort.subquery-drop"
    , category := "sort"
    , title := "Redundant ORDER BY inside un-limited subquery"
    , reason := "PostgreSQL 16 retains ORDER BY inside derived tables without LIMIT and refuses to flatten (pull_up_subqueries) them."
    , apply := fun _ q => dropSubqueryOrderBy q }
  , { id := "rec.pred-pushdown"
    , category := "recursive"
    , title := "Predicate pushdown into recursive CTE"
    , reason := "PostgreSQL 16 does not push outer predicates into WITH RECURSIVE CTEs; push hop-invariant predicates directly into the recursive term."
    , apply := fun _ q => recPushdown q }
  ]

/-- Run one lint pass, recording a `PgLintFinding` iff the pass changes the SQL IR. -/
def applyLintPass (target : PgTarget) (disabled : List String) (m : Mapping)
    (p : PgLintPass) (q : Query) : Query × Option PgLintFinding :=
  if p.isActive target disabled then
    let q' := p.apply m q
    if qSelectEq q q' then (q, none)
    else (q', some { passId := p.id, category := p.category, title := p.title, reason := p.reason })
  else
    (q, none)

/-- Apply a list of lint passes sequentially, collecting every pass that fired. -/
def runLintPasses (target : PgTarget) (disabled : List String) (m : Mapping) :
    List PgLintPass → Query → Query × List PgLintFinding
  | [], q => (q, [])
  | p :: ps, q =>
    let (q1, f?) := applyLintPass target disabled m p q
    let (qFinal, rest) := runLintPasses target disabled m ps q1
    match f? with
    | some f => (qFinal, f :: rest)
    | none => (qFinal, rest)

/-- Post-cleanup pass run **only** after at least one PG-gap finding has fired, so
suggested rewrites fold `CASE WHEN TRUE THEN x ELSE y END -> x` and drop `AND TRUE`. -/
def pgLintCleanup (q : Query) : Query :=
  optimizeSql (boolAlgebraSimplify (caseSimplify (constFold q)))

/-- Run all exact `evalQuery`-preserving PG-gap passes. -/
def pgLintExact (target : PgTarget) (disabled : List String) (m : Mapping)
    (extra : List CandidateKey := []) (q : Query) : Query × List PgLintFinding :=
  runLintPasses target disabled m (pgExactGapPasses extra) q

/-- Top-level observable-preserving PG-gap passes (`joinElimTop`, `eagerAggTop`, `unionTopK`). -/
def pgTopJoinElimPass : PgLintPass :=
  { id := "join.elim-fk-top"
  , category := "join"
  , title := "Redundant leading PK-FK inner join"
  , reason := "PostgreSQL 16 does not eliminate leading PK-FK inner joins when only key columns are used."
  , apply := fun m q => joinElimTop m q }

def pgTopEagerAggPass : PgLintPass :=
  { id := "agg.eager"
  , category := "aggregate"
  , title := "Eager aggregation below PK-FK join"
  , reason := "PostgreSQL 16 does not push GROUP BY aggregation below PK-FK joins; pre-aggregate before joining."
  , apply := fun m q => eagerAggTop m q }

def pgTopUnionTopKPass : PgLintPass :=
  { id := "sort.limit-pushdown"
  , category := "sort"
  , title := "ORDER BY ... LIMIT pushdown into UNION ALL branches"
  , reason := "PostgreSQL 16 does not push ORDER BY ... LIMIT k into individual UNION ALL branches."
  , apply := fun _ q => unionTopK q }

/-- Complete PostgreSQL planner-gap lint pipeline: exact passes followed by top-level
observable-preserving passes (`joinElimTop`, `eagerAggTop`, `unionTopK`). When any
PG-gap pass fires, `pgLintCleanup` simplifies the suggested rewrite for readability. -/
def pgLintRun (target : PgTarget) (disabled : List String) (m : Mapping)
    (extra : List CandidateKey := []) (q : Query) : Query × List PgLintFinding :=
  let (q1, f1) := pgLintExact target disabled m extra q
  let (q2, f2?) := applyLintPass target disabled m pgTopJoinElimPass q1
  let (q3, f3?) := applyLintPass target disabled m pgTopEagerAggPass q2
  let (q4, f4?) := applyLintPass target disabled m pgTopUnionTopKPass q3
  let allFindings := f1 ++ [f2?, f3?, f4?].filterMap id
  if allFindings.isEmpty then (q4, [])
  else (pgLintCleanup q4, allFindings)

/-! ## Formal Soundness & Output-Name Preservation Proofs (Zero `sorry`) -/

theorem pgLintCleanup_outputNames (q : Query) :
    (pgLintCleanup q).outputNames = q.outputNames := by
  unfold pgLintCleanup
  rw [optimizeSql_outputNames, boolAlgebraSimplify_outputNames, caseSimplify_outputNames,
    constFold_outputNames]

theorem pgLintCleanup_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalQuery db (pgLintCleanup q) = evalQuery db q := by
  unfold pgLintCleanup
  rw [optimization_correct, boolAlgebraSimplify_sound, caseSimplify_sound, constFold_sound]

private theorem applyLintPass_outputNames (target : PgTarget) (disabled : List String) (m : Mapping)
    (p : PgLintPass) (q : Query)
    (hnames : ∀ q0, (p.apply m q0).outputNames = q0.outputNames) :
    (applyLintPass target disabled m p q).1.outputNames = q.outputNames := by
  unfold applyLintPass
  split
  · dsimp only
    split
    · rfl
    · exact hnames q
  · rfl

private theorem applyLintPass_eval {α : Type} [Scalar α] [DecidableEq α]
    (target : PgTarget) (disabled : List String) (m : Mapping) (db : Tables α)
    (p : PgLintPass) (q : Query)
    (hsound : ∀ q0, evalQuery db (p.apply m q0) = evalQuery db q0) :
    evalQuery db (applyLintPass target disabled m p q).1 = evalQuery db q := by
  unfold applyLintPass
  split
  · dsimp only
    split
    · rfl
    · exact hsound q
  · rfl

private theorem runLintPasses_outputNames (target : PgTarget) (disabled : List String) (m : Mapping) :
    ∀ (ps : List PgLintPass) (q : Query),
      (∀ p ∈ ps, ∀ q0, (p.apply m q0).outputNames = q0.outputNames) →
      (runLintPasses target disabled m ps q).1.outputNames = q.outputNames
  | [], _, _ => rfl
  | p :: ps, q, h => by
    simp only [runLintPasses]
    have h1 : (applyLintPass target disabled m p q).1.outputNames = q.outputNames :=
      applyLintPass_outputNames target disabled m p q (h p (List.mem_cons_self ..))
    have h2 : (runLintPasses target disabled m ps (applyLintPass target disabled m p q).1).1.outputNames =
        (applyLintPass target disabled m p q).1.outputNames :=
      runLintPasses_outputNames target disabled m ps _ (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
    cases (applyLintPass target disabled m p q).2 <;> exact h2.trans h1

private theorem runLintPasses_eval {α : Type} [Scalar α] [DecidableEq α]
    (target : PgTarget) (disabled : List String) (m : Mapping) (db : Tables α) :
    ∀ (ps : List PgLintPass) (q : Query),
      (∀ p ∈ ps, ∀ q0, evalQuery db (p.apply m q0) = evalQuery db q0) →
      evalQuery db (runLintPasses target disabled m ps q).1 = evalQuery db q
  | [], _, _ => rfl
  | p :: ps, q, h => by
    simp only [runLintPasses]
    have h1 : evalQuery db (applyLintPass target disabled m p q).1 = evalQuery db q :=
      applyLintPass_eval target disabled m db p q (h p (List.mem_cons_self ..))
    have h2 : evalQuery db (runLintPasses target disabled m ps (applyLintPass target disabled m p q).1).1 =
        evalQuery db (applyLintPass target disabled m p q).1 :=
      runLintPasses_eval target disabled m db ps _ (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
    cases (applyLintPass target disabled m p q).2 <;> exact h2.trans h1

/-- **`pgLintExact_outputNames`**: every exact PG-gap lint pass preserves output column names. -/
theorem pgLintExact_outputNames (target : PgTarget) (disabled : List String) (m : Mapping)
    (extra : List CandidateKey := []) (q : Query) :
    (pgLintExact target disabled m extra q).1.outputNames = q.outputNames := by
  apply runLintPasses_outputNames
  intro p hp q0
  simp only [pgExactGapPasses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [countDecorrelate_outputNames, subqueryDecorrelate_outputNames]
  · exact lateralAggDecorrelate_outputNames q0
  · exact markJoinDecorrelate_outputNames q0
  · rw [notExistsTop1ToWindow_outputNames, windowRewrite_outputNames]
  · exact unnestCorrelateDecorrelate_outputNames q0
  · exact delimElim_outputNames m q0
  · rw [joinElimCount_outputNames, joinElim_outputNames]
  · exact selfJoinElimCandidateKeys_outputNames m extra q0
  · rw [constTableDistinctElim_outputNames, unionDistinctElim_outputNames, distinctElimCandidateKeys_outputNames]
  · exact groupByElimCandidateKeys_outputNames m extra q0
  · exact dropConstGroupByKeys_outputNames q0
  · exact aggScalarMerge_outputNames q0
  · exact aggPullup_outputNames m q0
  · exact aggReduceFunctions_outputNames m q0
  · exact notNullFold_outputNames m q0
  · exact dateExtractToRange_outputNames q0
  · exact dropSubqueryOrderBy_outputNames q0
  · exact recPushdown_outputNames q0

/-- **`pgLintExact_sound`**: all exact PG-gap passes preserve `evalQuery db` row-for-row
(same rows, multiplicities, NULLs, and order). -/
theorem pgLintExact_sound {α : Type} [Scalar α] [DecidableEq α]
    (hDate : DateExtractLaws α) (hMax : MaxOrderLaws α)
    (target : PgTarget) (disabled : List String)
    (m : Mapping) (extra : List CandidateKey) (db : Tables α)
    (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db) (q : Query) :
    evalQuery db (pgLintExact target disabled m extra q).1 = evalQuery db q := by
  apply runLintPasses_eval
  intro p hp q0
  simp only [pgExactGapPasses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [countDecorrelate_sound, subqueryDecorrelate_sound]
  · exact lateralAggDecorrelate_sound db q0
  · exact markJoinDecorrelate_sound db q0
  · rw [notExistsTop1ToWindow_sound hMax, windowRewrite_sound]
  · exact unnestCorrelateDecorrelate_sound db q0
  · exact delimElim_sound m db hv q0
  · rw [joinElimCount_sound hv href, joinElim_sound hv href]
  · exact selfJoinElimCandidateKeys_sound hv hnn hck q0
  · rw [constTableDistinctElim_sound m db hv, unionDistinctElim_sound hv, distinctElimCandidateKeys_sound hv hnn hck]
  · exact groupByElimCandidateKeys_sound hv hnn hck q0
  · exact dropConstGroupByKeys_sound db q0
  · exact aggScalarMerge_sound db q0
  · exact aggPullup_sound m db hv q0
  · exact aggReduceFunctions_sound m db hv hnn q0
  · exact notNullFold_sound m db hnn q0
  · exact dateExtractToRange_sound hDate db q0
  · exact dropSubqueryOrderBy_sound db q0
  · exact recPushdown_sound db q0

/-- **`pgLintRun_outputNames`**: the full PG-gap lint pipeline preserves output column names. -/
theorem pgLintRun_outputNames (target : PgTarget) (disabled : List String) (m : Mapping)
    (extra : List CandidateKey := []) (q : Query) :
    (pgLintRun target disabled m extra q).1.outputNames = q.outputNames := by
  unfold pgLintRun
  dsimp only
  split
  · rw [applyLintPass_outputNames target disabled m pgTopUnionTopKPass _ (fun q0 => unionTopK_outputNames q0),
      applyLintPass_outputNames target disabled m pgTopEagerAggPass _ (fun q0 => eagerAggTop_outputNames m q0),
      applyLintPass_outputNames target disabled m pgTopJoinElimPass _ (fun q0 => joinElimTop_outputNames m q0),
      pgLintExact_outputNames target disabled m extra q]
  · rw [pgLintCleanup_outputNames,
      applyLintPass_outputNames target disabled m pgTopUnionTopKPass _ (fun q0 => unionTopK_outputNames q0),
      applyLintPass_outputNames target disabled m pgTopEagerAggPass _ (fun q0 => eagerAggTop_outputNames m q0),
      applyLintPass_outputNames target disabled m pgTopJoinElimPass _ (fun q0 => joinElimTop_outputNames m q0),
      pgLintExact_outputNames target disabled m extra q]

private theorem applyLintPass_preRows {α : Type} [Scalar α] [DecidableEq α]
    (target : PgTarget) (disabled : List String) (m : Mapping) (db : Tables α)
    (p : PgLintPass) (q : Query)
    (hpre : (preRows db [] (p.apply m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (p.apply m q) rows = finishRows q rows) :
    (preRows db [] (applyLintPass target disabled m p q).1).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (applyLintPass target disabled m p q).1 rows = finishRows q rows := by
  unfold applyLintPass
  split
  · dsimp only
    split
    · exact ⟨.refl _, fun _ => rfl⟩
    · exact hpre
  · exact ⟨.refl _, fun _ => rfl⟩

private theorem observes_of_preRows_perm {α : Type} [Scalar α] [DecidableEq α]
    (hl : Scalar.OrderLaws α) (db : Tables α) {q q' : Query}
    (hp : (preRows db [] q').Perm (preRows db [] q))
    (hf : ∀ rows : List (OutRow α), finishRows q' rows = finishRows q rows)
    (hunion : ∀ ns a b, q = .unionAll ns a b → q' = q) :
    Observes q (evalQuery db q') (evalQuery db q) := by
  cases q with
  | unionAll ns a b =>
    have hq' := hunion ns a b rfl
    rw [hq']
    exact Observes.refl hl _ _
  | mk d items froms filter grp ord off lim =>
    have heq' : evalQuery db q' = finishRows (.mk d items froms filter grp ord off lim) (preRows db [] q') := by
      simp only [evalQuery]
      rw [← finishRows_preRows db [] q', hf]
    have heq : evalQuery db (.mk d items froms filter grp ord off lim) =
        finishRows (.mk d items froms filter grp ord off lim) (preRows db [] (.mk d items froms filter grp ord off lim)) :=
      (finishRows_preRows db [] _).symm
    simp only [Observes]
    rw [heq', heq]
    exact window_orderRows_observable hl ord off lim hp

private theorem applyTopJoinElim_unionAll (target : PgTarget) (disabled : List String) (m : Mapping)
    (ns : List String) (a b : Select) :
    (applyLintPass target disabled m pgTopJoinElimPass (.unionAll ns a b)).1 = .unionAll ns a b := by
  unfold applyLintPass pgTopJoinElimPass joinElimTop joinElimTopSelect
  split
  · dsimp only; split <;> rfl
  · rfl

private theorem applyTopEagerAgg_unionAll (target : PgTarget) (disabled : List String) (m : Mapping)
    (ns : List String) (a b : Select) :
    (applyLintPass target disabled m pgTopEagerAggPass (.unionAll ns a b)).1 = .unionAll ns a b := by
  unfold applyLintPass pgTopEagerAggPass eagerAggTop eagerAggSelect
  split
  · dsimp only; split <;> rfl
  · rfl

private theorem applyTopUnion_observes {α : Type} [Scalar α] [DecidableEq α]
    (hl : Scalar.OrderLaws α) (target : PgTarget) (disabled : List String)
    (m : Mapping) (db : Tables α) (q : Query) :
    Observes q (evalQuery db (applyLintPass target disabled m pgTopUnionTopKPass q).1) (evalQuery db q) := by
  unfold applyLintPass
  split
  · dsimp only
    split
    · exact Observes.refl hl q _
    · exact unionTopK_observes hl db q
  · exact Observes.refl hl q _

/-- **`pgLintRun_observes`**: for any query `q`, the rewritten query returned by
`pgLintRun` has the same observable results (`Observes`) as `q` on every valid
database satisfying primary-key uniqueness, referential integrity, `NOT NULL`,
and declared `UNIQUE` candidate-key constraints. -/
theorem pgLintRun_observes {α : Type} [Scalar α] [DecidableEq α]
    (hl : Scalar.OrderLaws α) (hDate : DateExtractLaws α) (hMax : MaxOrderLaws α)
    (target : PgTarget) (disabled : List String)
    (m : Mapping) (extra : List CandidateKey) (db : Tables α)
    (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db) (q : Query) :
    let q1 := (pgLintExact target disabled m extra q).1
    let q2 := (applyLintPass target disabled m pgTopJoinElimPass q1).1
    let q3 := (applyLintPass target disabled m pgTopEagerAggPass q2).1
    Observes q3 (evalQuery db (pgLintRun target disabled m extra q).1) (evalQuery db q3) ∧
    Observes q1 (evalQuery db q3) (evalQuery db q) := by
  dsimp only [pgLintRun]
  generalize hq1 : (pgLintExact target disabled m extra q).1 = q1
  generalize hq2 : (applyLintPass target disabled m pgTopJoinElimPass q1).1 = q2
  generalize hq3 : (applyLintPass target disabled m pgTopEagerAggPass q2).1 = q3
  constructor
  · split
    · exact applyTopUnion_observes hl target disabled m db q3
    · dsimp only
      rw [pgLintCleanup_sound]
      exact applyTopUnion_observes hl target disabled m db q3
  · have hExact : evalQuery db q1 = evalQuery db q := by
      rw [← hq1]; exact pgLintExact_sound hDate hMax target disabled m extra db hv href hnn hck q
    obtain ⟨hp1, hf1⟩ := applyLintPass_preRows target disabled m db pgTopJoinElimPass q1
      (joinElimTop_preRows hv href q1)
    rw [hq2] at hp1 hf1
    obtain ⟨hp2, hf2⟩ := applyLintPass_preRows target disabled m db pgTopEagerAggPass q2
      (eagerAggTop_preRows hv href q2)
    rw [hq3] at hp2 hf2
    have hunion : ∀ ns a b, q1 = .unionAll ns a b → q3 = q1 := by
      intro ns a b h
      have h2 : q2 = .unionAll ns a b := by
        rw [← hq2, h]; exact applyTopJoinElim_unionAll target disabled m ns a b
      rw [← hq3, h2, h]
      exact applyTopEagerAgg_unionAll target disabled m ns a b
    have hObs : Observes q1 (evalQuery db q3) (evalQuery db q1) :=
      observes_of_preRows_perm hl db (hp2.trans hp1) (fun rows => (hf2 rows).trans (hf1 rows)) hunion
    exact hExact ▸ hObs

end CypherLean.Sql
