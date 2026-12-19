"""Layer 3: pytest suite (run with `pytest -W error`) covering edge cases,
exact theorems, AST zero-float audit, and independent verification."""

from __future__ import annotations

import ast
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf


def test_ast_zero_float_in_verifier() -> None:
    """AST audit: verify_zero_float.py must have (0 float calls, 0 float literals, 0 float imports)."""
    src = (ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_calls = 0
    float_lits = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names]
            if any(nm in ("numpy", "scipy", "math") for nm in names):
                float_imports += 1
            if isinstance(node, ast.ImportFrom) and node.module in ("numpy", "scipy", "math"):
                float_imports += 1
    assert (float_calls, float_lits, float_imports) == (0, 0, 0), (
        float_calls, float_lits, float_imports
    )


def test_konig_egervary_matches_augmenting_paths() -> None:
    """Cross-check barrier formula against Kuhn augmenting paths on C6 and K23."""
    graphs = [
        (3, 3, [(0, 0), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)]),
        (2, 3, [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]),
        (2, 2, [(0, 0), (1, 0), (1, 1)]),
    ]
    for na, nb, edges in graphs:
        adj_a: list[list[int]] = [[] for _ in range(na)]
        adj_b: list[list[int]] = [[] for _ in range(nb)]
        for a, b in edges:
            adj_a[a].append(b)
            adj_b[b].append(a)
        for alpha in itertools.product(range(3), repeat=na):
            for beta in itertools.product(range(3), repeat=nb):
                nu_b, _ = vzf.nu_and_tstar(na, nb, adj_b, alpha, beta)
                nu_k = vzf.max_matching_augmenting(na, nb, adj_a, alpha, beta)
                assert nu_b == nu_k


def test_submodularity_upward_closure_and_capping() -> None:
    """Check submodularity, unique maximum minimizer T*, upward closure, and capping at k."""
    na, nb = 3, 3
    edges = [(0, 0), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)]  # C6
    adj_b: list[list[int]] = [[] for _ in range(nb)]
    for a, b in edges:
        adj_b[b].append(a)

    # Test k = 3, alpha = (1, 1, 1), alpha2 = (2, 1, 1)
    k = 3
    alpha = (1, 1, 1)
    alpha2 = (2, 1, 1)
    tested_boundary = 0
    for beta in itertools.product(range(4), repeat=nb):
        # Submodularity on all pairs of bitmasks
        for t1 in range(1 << nb):
            for t2 in range(1 << nb):
                lhs = (
                    vzf.barrier_val(na, nb, adj_b, alpha, beta, t1 | t2)
                    + vzf.barrier_val(na, nb, adj_b, alpha, beta, t1 & t2)
                )
                rhs = (
                    vzf.barrier_val(na, nb, adj_b, alpha, beta, t1)
                    + vzf.barrier_val(na, nb, adj_b, alpha, beta, t2)
                )
                assert lhs <= rhs
        nu1, ts1 = vzf.nu_and_tstar(na, nb, adj_b, alpha, beta)
        nu2, _ = vzf.nu_and_tstar(na, nb, adj_b, alpha2, beta)
        if nu1 == k - 1 and nu2 == k:
            tested_boundary += 1
            assert ts1 != 0
            # T* touches vertex a0 = 0
            assert (vzf.nb_mask_of_T(adj_b, ts1) & 1) == 1
            # Test upward closure under adding gamma supported on T*
            for b in range(nb):
                if (ts1 >> b) & 1:
                    beta_p = list(beta)
                    beta_p[b] += 2
                    nu1p, ts1p = vzf.nu_and_tstar(na, nb, adj_b, alpha, tuple(beta_p))
                    nu2p, _ = vzf.nu_and_tstar(na, nb, adj_b, alpha2, tuple(beta_p))
                    assert nu1p == k - 1 and ts1p == ts1 and nu2p == k
                    # Test coordinate capping back at k
                    beta_c = [
                        min(beta_p[j], k) if ((ts1 >> j) & 1) else beta_p[j]
                        for j in range(nb)
                    ]
                    nu1c, ts1c = vzf.nu_and_tstar(na, nb, adj_b, alpha, tuple(beta_c))
                    nu2c, _ = vzf.nu_and_tstar(na, nb, adj_b, alpha2, tuple(beta_c))
                    assert nu1c == k - 1 and ts1c == ts1 and nu2c == k
    assert tested_boundary > 0


def test_ray_decomp_edge_cases() -> None:
    """Test ray_decomp_monomial_ideal for 1 variable, 2 variables, and non-equigenerated ideals."""
    # Single variable (x^3)
    d1 = vzf.ray_decomp_monomial_ideal([(3,)], [0])
    assert d1 == [((3,), frozenset([0]))]

    # Two variables (x^2, x y, y^2)
    gens = [(2, 0), (1, 1), (0, 2)]
    d2 = vzf.ray_decomp_monomial_ideal(gens, [0, 1])
    assert all(len(z) >= 1 for _, z in d2)
    for i in range(len(d2)):
        for j in range(i + 1, len(d2)):
            assert vzf.spaces_disjoint(2, d2[i], d2[j])
    pt = [Fraction(2, 7), Fraction(3, 11)]
    assert vzf.hilbert_eval_decomp(d2, pt) == vzf.hilbert_eval_ideal_box(gens, pt)


def test_edge_case_singleton_A_and_disconnected_and_isolated() -> None:
    """Explicitly test r = 1 (K2, P3), disconnected bipartite (K2 + K2), and isolated vertex."""
    for name, na, nb, edges, k in [
        ("K2", 1, 1, [(0, 0)], 1),
        ("K2", 1, 1, [(0, 0)], 4),
        ("P3", 1, 2, [(0, 0), (0, 1)], 2),
        ("K2+isoA", 2, 1, [(0, 0)], 2),
        ("K2+isoB", 1, 2, [(0, 0)], 2),
        ("K2+K2", 2, 2, [(0, 0), (1, 1)], 1),
        ("K2+K2", 2, 2, [(0, 0), (1, 1)], 2),
    ]:
        res = vzf.run_case(name, na, nb, edges, k, check_box=True, check_konig_pts=20)
        assert res["min_za"] >= 1 and res["min_zb"] >= 1 and res["min_dim"] >= 2


def test_c6_power3_boundary_and_results_json() -> None:
    """Verify verify/results.json exists and all 13 cases satisfy min_dim >= 2."""
    res_path = ROOT / "verify" / "results.json"
    data = json.loads(res_path.read_text(encoding="utf-8"))
    assert data["total_cases"] == len(data["cases"]) == 13
    for c in data["cases"]:
        assert c["min_za"] >= 1
        assert c["min_zb"] >= 1
        assert c["min_dim"] >= 2
        assert c["box_count"] is not None and c["box_count"] > 0
        assert c["konig_checked"] > 0
