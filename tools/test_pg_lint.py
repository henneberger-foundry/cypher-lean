#!/usr/bin/env python3
"""Regression tests for `cypher-lean --pg-lint` PostgreSQL planner-gap linting."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "cypher-lean"

MAPPING = {
    "tables": [
        {
            "name": "customer",
            "columns": [
                {"name": "id", "type": "int64", "nullable": False},
                {"name": "name", "type": "text", "nullable": False},
                {"name": "internal", "type": "boolean", "nullable": False},
            ],
        },
        {
            "name": "orders",
            "columns": [
                {"name": "id", "type": "int64", "nullable": False},
                {"name": "customer_id", "type": "int64", "nullable": False},
                {"name": "total", "type": "int64", "nullable": True},
                {"name": "created_at", "type": "text", "nullable": False},
            ],
        },
    ],
    "nodes": [
        {"label": "customer", "table": "customer", "key": ["id"], "properties": []},
        {"label": "orders", "table": "orders", "key": ["id"], "properties": []},
    ],
    "edges": [
        {
            "relationship": "fk_orders_customer",
            "table": "orders",
            "sourceLabel": "customer",
            "targetLabel": "orders",
            "sourceKey": ["customer_id"],
            "targetKey": ["id"],
            "id": ["id"],
            "properties": [],
        }
    ],
    "computed": [],
}


def run_lint(
    queries: list[dict],
    target: str = "pg16",
    disabled: list[str] | None = None,
    candidate_keys: list[dict] | None = None,
) -> dict:
    payload = {
        "target": target,
        "mapping": MAPPING,
        "candidateKeys": candidate_keys or [],
        "disabledPasses": disabled or [],
        "queries": queries,
    }
    proc = subprocess.run(
        [str(BIN), "--pg-lint"],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=True,
    )
    return json.loads(proc.stdout)


def main() -> int:
    # 1. Queries PG16 already optimizes natively -> must report "optimal"
    optimal_cases = [
        {"name": "simple_pk_lookup", "sql": "SELECT id, name FROM customer WHERE id = $1"},
        {"name": "const_expr_pg_folds", "sql": "SELECT id FROM customer WHERE id = 1 + 2 AND TRUE"},
        {"name": "exists_semijoin_pg_pulls_up", "sql": "SELECT c.id FROM customer c WHERE EXISTS (SELECT 1 FROM orders o WHERE o.customer_id = c.id)"},
        {"name": "left_join_unique_pg_elims", "sql": "SELECT o.id FROM orders o LEFT JOIN customer c ON c.id = o.customer_id"},
        {"name": "for_no_key_update", "sql": "SELECT id, name FROM customer WHERE id = $1 FOR NO KEY UPDATE"},
        {"name": "fetch_first_rows", "sql": "SELECT id, name FROM customer ORDER BY id FETCH FIRST $1 ROWS ONLY"},
        {"name": "substring_from", "sql": "SELECT substring(name from '^A(.*)') AS s FROM customer"},
        {"name": "named_window", "sql": "SELECT id, count(*) OVER w AS c FROM orders WINDOW w AS (PARTITION BY customer_id ORDER BY id)"},
    ]
    res = run_lint(optimal_cases)
    for r in res["results"]:
        assert r["status"] == "optimal", f"Expected optimal for {r['name']}, got {r}"

    # 2. Genuine PG16 planner gaps -> must report "suboptimal" with expected pass IDs
    gap_cases = [
        (
            "or_exists_mark_join",
            "SELECT o.id FROM orders o WHERE o.customer_id = $1 OR EXISTS (SELECT 1 FROM customer c WHERE c.id = o.customer_id AND c.internal)",
            "subq.mark-join",
        ),
        (
            "pk_fk_inner_join_elim",
            "SELECT o.id, c.id AS cid FROM orders o JOIN customer c ON c.id = o.customer_id",
            "join.elim-fk",
        ),
        (
            "pk_self_join_elim",
            "SELECT a.id, b.name FROM customer a JOIN customer b ON a.id = b.id",
            "join.elim-self",
        ),
        (
            "redundant_distinct_on_pk",
            "SELECT DISTINCT id, name FROM customer",
            "join.redundant-distinct",
        ),
        (
            "redundant_groupby_on_pk",
            "SELECT id, name FROM customer GROUP BY id, name",
            "agg.groupby-elim",
        ),
        (
            "extract_year_non_sargable",
            "SELECT id FROM orders WHERE EXTRACT(YEAR FROM created_at) = 2026",
            "expr.date-extract-range",
        ),
        (
            "not_null_col_is_null",
            "SELECT id FROM customer WHERE name IS NOT NULL",
            "expr.not-null-fold",
        ),
        (
            "subquery_order_by",
            "SELECT count(*) FROM (SELECT id, name FROM customer ORDER BY name) d",
            "sort.subquery-drop",
        ),
        (
            "correlated_scalar_count",
            "SELECT c.id, (SELECT count(*) FROM orders o WHERE o.customer_id = c.id) AS n FROM customer c",
            "subq.scalar-decorrelate",
        ),
    ]
    res2 = run_lint([{"name": n, "sql": s} for n, s, _ in gap_cases])
    for r, (name, _, expected_pass) in zip(res2["results"], gap_cases):
        assert r["status"] == "suboptimal", f"Expected suboptimal for {name}, got {r}"
        fired = [f["passId"] for f in r["findings"]]
        assert expected_pass in fired, f"Expected {expected_pass} in {fired} for {name}"
        assert r.get("suggestedSql"), f"Missing suggestedSql for {name}"

    # 3. PG17 target excludes passes fixed in PG17 (self-join elim, NOT NULL folding)
    res_pg17 = run_lint(
        [
            {"name": "pk_self_join_elim", "sql": "SELECT a.id, b.name FROM customer a JOIN customer b ON a.id = b.id"},
            {"name": "not_null_col_is_null", "sql": "SELECT id FROM customer WHERE name IS NOT NULL"},
        ],
        target="pg17",
    )
    for r in res_pg17["results"]:
        assert r["status"] == "optimal", f"Expected optimal on pg17 for {r['name']}, got {r}"

    # 4. disabledPasses skips specified passes
    res_dis = run_lint(
        [{"name": "redundant_distinct_on_pk", "sql": "SELECT DISTINCT id, name FROM customer"}],
        disabled=["join.redundant-distinct"],
    )
    assert res_dis["results"][0]["status"] == "optimal", f"Expected optimal when disabled: {res_dis}"

    # 5. CandidateKeys (UNIQUE NOT NULL and UNIQUE NULLS NOT DISTINCT)
    ck = [
        {"table": "customer", "cols": ["name"], "nullsNotDistinct": False},
        {"table": "orders", "cols": ["total"], "nullsNotDistinct": True},
    ]
    res_ck = run_lint(
        [
            {"name": "distinct_on_unique_not_null", "sql": "SELECT DISTINCT name FROM customer"},
            {"name": "groupby_on_unique_not_null", "sql": "SELECT name FROM customer GROUP BY name"},
            {"name": "self_join_on_unique_not_null", "sql": "SELECT a.id, b.name FROM customer a JOIN customer b ON a.name = b.name"},
            {"name": "distinct_on_nulls_not_distinct", "sql": "SELECT DISTINCT total FROM orders"},
        ],
        candidate_keys=ck,
    )
    expected_ck = [
        "join.redundant-distinct",
        "agg.groupby-elim",
        "join.elim-self",
        "join.redundant-distinct",
    ]
    for r, exp in zip(res_ck["results"], expected_ck):
        assert r["status"] == "suboptimal", f"Expected suboptimal for {r['name']}, got {r}"
        fired = [f["passId"] for f in r["findings"]]
        assert exp in fired, f"Expected {exp} in {fired} for {r['name']}"

    # 6. Post-cleanup folds CASE WHEN TRUE and drops AND TRUE after expr.not-null-fold
    res_clean = run_lint(
        [
            {"name": "coalesce_not_null", "sql": "SELECT COALESCE(name, '') AS n FROM customer WHERE id = $1 AND name IS NOT NULL"},
        ]
    )
    r0 = res_clean["results"][0]
    assert r0["status"] == "suboptimal", f"Expected suboptimal, got {r0}"
    assert "CASE WHEN TRUE" not in r0["suggestedSql"], f"Cleanup did not fold CASE WHEN TRUE: {r0['suggestedSql']}"
    assert "AND TRUE" not in r0["suggestedSql"], f"Cleanup did not drop AND TRUE: {r0['suggestedSql']}"

    print(f"All {len(optimal_cases) + len(gap_cases) + 8} pg-lint regression checks passed!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
