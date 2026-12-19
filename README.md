# seyed-fakhari-bipartite-sdepth

Unconditional affirmative resolution of **Question 3.3** of S. A. Seyed Fakhari,
*On the Stanley depth of powers of edge ideals*, J. Algebra 489 (2017), 463-474
(`arXiv:1509.04988`):

> For every field $\mathbb{K}$, every finite simple bipartite graph $G = (A \sqcup B, E)$
> with $|E| \ge 1$, and every integer $k \ge 1$, the ideal $I(G)^k$ admits a finite Stanley
> decomposition in which every Stanley space $u\mathbb{K}[Z]$ satisfies
> $|Z \cap \{x_a : a \in A\}| \ge 1$ and $|Z \cap \{y_b : b \in B\}| \ge 1$.
> In particular, $\operatorname{sdepth}_S(I(G)^k) \ge 2$.

Three corollaries follow from cited literature results:

1. $\operatorname{sdepth}_S(I(G)^k) \ge p + 1$ for every graph $G$ with at least one edge and
   $p$ bipartite connected components (counting isolated vertices) and all $k \ge 1$.
2. $\operatorname{sdepth}_S(I(G)^k) \ge \operatorname{depth}_S(I(G)^k) = p + 1$ for all
   $k \ge |V(G)| - 1$ (Stanley's inequality).
3. For every bipartite graph $G$ with at least one edge and all $k \ge 1$, the integrally
   closed ideal $I(G)^k$ satisfies Conjecture 2.6 of Seyed Fakhari (*Collect. Math.* 64, 2013):
   $\operatorname{sdepth}_S(I(G)^k) \ge |V(G)| - \ell(I(G)^k) + 1$.

## Verification layers and honest scope

- **Analytical proof** (`paper/main.tex`, `paper/main.pdf`): Theorem 1 is proved analytically
  via the weighted Konig-Egervary barrier, submodularity, unique maximum minimizer $T^*$,
  upward closure, coordinate capping at $k$, and ray partitioning. Corollaries 1-3 cite
  Seyed Fakhari (2017), Trung (2016), Simis-Vasconcelos-Villarreal (1994), and
  Vasconcelos (2005).
- **Pure-`Init` Lean 4.36.0** (`lean/BipartiteSdepth.lean`, `lean/AuditAxioms.lean`):
  formalizes the discrete submodularity, unit-bump, unique maximum minimizer, upward-closure,
  coordinate-capping, and stabilized-ray-filtration core (zero Mathlib, zero `sorry`,
  zero `axiom`, zero `native_decide`; 19/20 audited theorems in `[propext, Quot.sound]`,
  6/6 certificates in `[propext]`, `maxMin_exists` in `[propext, Classical.choice, Quot.sound]`) plus three kernel-decided finite certificates
  (`K2 k=1`, `P4 k=2`, `C4 k=2`). Konig's theorem, Dickson's lemma, and the commutative-algebraic
  bridges are not formalized in Lean.
- **Exact zero-float Python verification** (`verify/verify_zero_float.py`, `verify/hp_check.py`,
  `verify/check_tex_parity.py`, `tests/test_suite.py`): verifies 13 finite witness pairs
  using pure integer and `Fraction` arithmetic, independent Kuhn augmenting-path matching,
  50-digit `mpmath` Hilbert series checks, regression tests (`pytest -W error`), and direct
  LaTeX Table 1 parity parsing.

## Reproduction

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
python3 verify/check_tex_parity.py
pytest -W error -q
(cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh BipartiteSdepth)
sha256sum -c SHA256SUMS
```

## License

MIT License (c) 2026 Lluis Eriksson.
