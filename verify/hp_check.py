"""Layer 2: 50-digit mpmath verification of exact multivariate Hilbert series identities.

Verifies over ALL 13 witness cases in verify/full_certs.json that:
  sum_{(u, Z) in D} prod_i t_i^{u_i} / prod_{j in Z} (1 - t_j)  ==  H_{I(G)^k}(t_1, ..., t_n)
to better than 1e-45 relative error at transcendental evaluation points in (0, 1)^n
(e.g., t_i = 1 / (pi + i), and a second independent point t_i = 1 / (e + i + 1)).
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50


def eval_decomp_mp(spaces: list[dict], pt: list[mp.mpf]) -> mp.mpf:
    total = mp.mpf(0)
    for sp in spaces:
        u = sp["u"]
        z_mask = sp["z_mask"]
        num = mp.mpf(1)
        for i, e in enumerate(u):
            if e:
                num *= pt[i] ** e
        den = mp.mpf(1)
        for i in range(len(pt)):
            if (z_mask >> i) & 1:
                den *= mp.mpf(1) - pt[i]
        total += num / den
    return total


def eval_ideal_inc_exc_mp(gens: list[list[int]], pt: list[mp.mpf]) -> mp.mpf:
    n = len(pt)
    m = len(gens)
    total = mp.mpf(0)
    for mask in range(1, 1 << m):
        lcm = [0] * n
        bits = 0
        for j in range(m):
            if (mask >> j) & 1:
                bits += 1
                gj = gens[j]
                for i in range(n):
                    if gj[i] > lcm[i]:
                        lcm[i] = gj[i]
        term = mp.mpf(1)
        for i in range(n):
            if lcm[i]:
                term *= pt[i] ** lcm[i]
        if bits % 2 == 1:
            total += term
        else:
            total -= term
    den = mp.mpf(1)
    for t in pt:
        den *= mp.mpf(1) - t
    return total / den


def ray_decomp_all(gens: list[tuple[int, ...]], n: int) -> list[dict]:
    """Independent box-cell ray-partition Stanley decomposition over all n variables."""
    if n == 1:
        return [{"u": [min(g[0] for g in gens)], "z_mask": 1}]
    import itertools
    max_e = [max(g[j] for g in gens) for j in range(n)]
    out: list[dict] = []
    for delta in itertools.product(*[range(max_e[j] + 1) for j in range(1, n)]):
        z_mask = 1
        for j in range(1, n):
            if delta[j - 1] == max_e[j]:
                z_mask |= 1 << j
        best_d0 = None
        for g in gens:
            if all(g[j] <= delta[j - 1] for j in range(1, n)):
                if best_d0 is None or g[0] < best_d0:
                    best_d0 = g[0]
        if best_d0 is not None:
            out.append({"u": [best_d0] + list(delta), "z_mask": z_mask})
    return out


def main() -> None:
    full_path = Path(__file__).parent / "full_certs.json"
    data = json.loads(full_path.read_text(encoding="utf-8"))
    max_rel_err = mp.mpf(0)

    for c in data["cases"]:
        n = c["n"]
        # Point 0: exact rational point used in results.json
        pt_rat_f = [Fraction(2, 5 + i) for i in range(n)]
        pt_rat = [mp.mpf(f.numerator) / mp.mpf(f.denominator) for f in pt_rat_f]
        h_ref = mp.mpf(int(c["hilbert_exact_num"])) / mp.mpf(int(c["hilbert_exact_den"]))
        h_d0 = eval_decomp_mp(c["spaces"], pt_rat)
        err0 = abs(h_d0 - h_ref) / abs(h_ref)
        assert err0 < mp.mpf("1e-45"), f"Rat pt err {c['name']} k={c['k']}: {err0}"

        # Point 1: transcendental point t_i = 1 / (pi + i)
        pt1 = [mp.mpf(1) / (mp.pi + i) for i in range(n)]
        # Point 2: transcendental point t_i = 1 / (e + i + 1)
        pt2 = [mp.mpf(1) / (mp.e + i + 1) for i in range(n)]

        gens = c["gens_Ik"]
        if len(gens) <= 12:
            h1_ref = eval_ideal_inc_exc_mp(gens, pt1)
            h2_ref = eval_ideal_inc_exc_mp(gens, pt2)
        else:
            indep = ray_decomp_all([tuple(g) for g in gens], n)
            h1_ref = eval_decomp_mp(indep, pt1)
            h2_ref = eval_decomp_mp(indep, pt2)

        h1_d = eval_decomp_mp(c["spaces"], pt1)
        h2_d = eval_decomp_mp(c["spaces"], pt2)
        err1 = abs(h1_d - h1_ref) / abs(h1_ref)
        err2 = abs(h2_d - h2_ref) / abs(h2_ref)
        assert err1 < mp.mpf("1e-45"), f"pt1 err {c['name']} k={c['k']}: {err1}"
        assert err2 < mp.mpf("1e-45"), f"pt2 err {c['name']} k={c['k']}: {err2}"
        max_rel_err = max(max_rel_err, err0, err1, err2)
        print(
            f"HP50 OK {c['name']:8s} k={c['k']}: "
            f"err_rat={mp.nstr(err0, 3)} err_pi={mp.nstr(err1, 3)} err_e={mp.nstr(err2, 3)}"
        )

    print(f"\nALL {len(data['cases'])} CASES VERIFIED AT 50-DPS; max_rel_err = {mp.nstr(max_rel_err, 4)}")


if __name__ == "__main__":
    main()
