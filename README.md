# erdos558-k2t-lean4: Erdős Problem #558 (`R_k(K_{2, t+1}) <= t*k^2 + k + 1`)

Lean `4.36.0` + Mathlib formalization of a general-`(k, t)` upper bound for **Erdős Problem #558** (`R_k(K_{s, t})` with `s = 2`), proving:

`R_k(K_{2, t+1}) <= t * k^2 + k + 1` for all `k >= 2`, `t >= 1`.

## Relation to Cited Literature and Scope

### Improvement Relative to the Cited General Upper Bound

- **`-1` improvement over the Chung-Graham (1975) general upper bound (`Erdos558.diagonal_K2t_ramsey_upper`)**:
  For all `k >= 2` and `t >= 1`, this development proves
  **`R_k(K_{2, t+1}) <= t * k^2 + k + 1`**.
  Relative to the general upper bound `R_k(K_{2, t+1}) <= t * k^2 + k + 2` for `t > 1` proved by Chung-Graham (1975) (and cited as the general upper bound in Lazebnik-Mubayi 2002 and Taranchuk 2024), this improves the uniform bound by 1 for every `t >= 2`, removing the `+2` vs. `+1` discrepancy between `t = 1` (`C_4`) and `t >= 2`.
  Whether `t * k^2 + k + 1` or a stronger upper bound has previously appeared in the literature for other specific parameter pairs `(k, t)` with `k >= 3` and `t >= 2` (beyond the special cases cited below) is unknown and not claimed here. The Ramsey upper-bound proofs and the deficit identity at `N = t * k^2 + k` are first presented in this development.

### Honest Attribution of Classical & Prior Results

1. **Classical `(v, k, lambda)`-graph spectral integrality obstruction (`Erdos558.generalized_friendship_obstruction`, `Erdos558.coprime_regular_common_neighbor_impossible`)**:
   In any `d`-regular simple graph on `N >= 2` vertices where every pair of distinct vertices has exactly `t >= 1` common neighbors, `d - t = s^2` for some `s : ℕ` with `s | d` and `s | t`. This spectral integrality theorem is classical and belongs to **Ahrens-Szekeres (1969)**, **Bose-Shrikhande (1970)**, and **Rudvalis (1971, Theorem 3.4)** (with `t = 1` recovering the regular case of the Erdős-Rényi-Sós 1966 Friendship Theorem). Our contribution is formalizing it from scratch in Lean 4 + Mathlib and combining it with the cherry double-counting / degree-variance equality analysis to rule out the extremal `(t*k + 1)`-regular decomposition at `N = t*k^2 + k + 1` (since `gcd(t*k + 1, t) = 1` forces `s = 1`, contradicting `d - t = t*(k - 1) + 1 >= 2`).
2. **Two-color case `k = 2`**:
   Tighter bounds and exact values for `k = 2` (including off-diagonal `R(K_{2, m}, K_{2, n})`) were established by **Exoo-Harborth-Mengersen (1988)** and **Lortz-Mengersen (2003)**.
3. **Four-cycle case `t = 1` (`C_4 = K_{2, 2}`)**:
   `R_k(C_4) <= k^2 + k + 1` was proved by **Chung (1974)** and **Irving (1974)**, with further refinements for `t = 1` in **Li-Lin (2025)**.
4. **Small case `(k, t) = (3, 2)`**:
   **Kawane (2026)** established `R_3(K_{2, 3}) = 20`, which already improves on `2 * 3^2 + 3 + 1 = 22`.
5. **Theorem 3 (`Erdos558.off_diagonal_K2t_ramsey_upper`) as a unified helper lemma**:
   `R(K_{2, t_1+1}, ..., K_{2, t_k+1}) <= k * (sum_{c=1}^k t_c) + k + 1` is proved here as a clean unified helper lemma that directly specializes to Theorem 4 (`t_c = t`). Note that for unequal `t_c`, a weighted Kovari-Sos-Turan (KST) argument gives a sharper leading term `(sum_{c=1}^k sqrt(t_c))^2` rather than `k * (sum t_c)`.
6. **Theorem 5 (`Erdos558.slack_identity_at_next_threshold`)**:
   Exact nonnegative per-vertex degree-variance excess and ordered-pair common-neighbor deficit identity summing to `N * t * k` for `k`-edge-colorings of `K_{t*k^2 + k}` with no monochromatic `K_{2, t+1}` (where the common-neighbor deficit sums over ordered pairs `(u, v)` of distinct vertices in each color, counting `(u, v)` and `(v, u)` separately). Here `N = t*k^2 + k` is the next smaller order below the upper bound of Theorem 4; it is an unresolved threshold only for parameter pairs `(k, t)` where `R_k(K_{2, t+1})` remains open (for instance, at `(k, t) = (3, 2)` this order is `21`, whereas Kawane 2026 proved `R_3(K_{2, 3}) = 20`).

## Verified Citations

1. **R. W. Ahrens and G. Szekeres (1969)**, *On a combinatorial generalization of 27 lines associated with a cubic surface*, J. Austral. Math. Soc. 10 (1969), 485-492.
2. **R. C. Bose and S. S. Shrikhande (1970)**, *Graphs in which each pair of vertices is adjacent to the same number `d` of other vertices*, Studia Sci. Math. Hungar. 5 (1970), 181-195; and **A. Rudvalis (1971)**, *`(v, k, lambda)`-graphs and polarities of `(v, k, lambda)`-designs*, Math. Z. 120 (1971), 224-230 (Theorem 3.4).
3. **F. R. K. Chung (1974)**, *On triangular and cyclic Ramsey numbers with `k` colors*, in *Graphs and Combinatorics*, Lecture Notes in Math. 406, Springer (1974), 236-242; **R. W. Irving (1974)**, *Generalised Ramsey numbers for small graphs*, Discrete Math. 9 (1974), 251-264; and **Y. Li and Q. Lin (2025)**, multicolor `C_4` Ramsey number refinements.
4. **F. R. K. Chung and R. L. Graham (1975)**, *On multicolor Ramsey numbers for complete bipartite graphs*, J. Combin. Theory Ser. B 18 (1975), 164-169.
5. **G. Exoo, H. Harborth, and I. Mengersen (1988)**, *The Ramsey number of `K_{2, 2}`* / 2-color bipartite Ramsey bounds; and **R. Lortz and I. Mengersen (2003)**, *Off-diagonal and multicolor Ramsey numbers for `K_{2, n}`*, J. Graph Theory 43 (2003), 252-268.
6. **F. Lazebnik and D. Mubayi (2002)**, *New lower bounds for Ramsey numbers of graphs and hypergraphs*, Adv. in Appl. Math. 28 (2002), 544-559; and **V. Taranchuk (2024)**, *A new lower bound for the multicolor Ramsey number `r_k(K_{2, t+1})`*, arXiv:2411.14364 (Nov 2024).
7. **S. Kawane (2026)**, exact determination `R_3(K_{2, 3}) = 20` for `(k, t) = (3, 2)`.

## Formalized Theorems

All five public theorems are declared in `Challenge.lean` and proved in `Solution.lean` (without importing `Challenge.lean`):

- `Erdos558.generalized_friendship_obstruction`
- `Erdos558.coprime_regular_common_neighbor_impossible`
- `Erdos558.off_diagonal_K2t_ramsey_upper`
- `Erdos558.diagonal_K2t_ramsey_upper`
- `Erdos558.slack_identity_at_next_threshold`

## Verification

- Lean toolchain: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- Build: `lake build Challenge Solution` completes with 0 errors and 0 warnings in `Solution.lean`.
- Audit: `Solution.lean` does not import `Challenge.lean`, and contains 0 `sorry`, 0 `admit`, 0 `native_decide`, and 0 custom axioms.
- `#print axioms` on all five theorems returns exclusively `[propext, Classical.choice, Quot.sound]`.
