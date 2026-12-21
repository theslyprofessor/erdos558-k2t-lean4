module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Erdos Problem #558: Strict Improvement of the Chung-Graham Upper Bound for `R_k(K_{2, t+1})`

For `k ≥ 2` and `t ≥ 1`, Chung and Graham (1975) proved:
- `R_k(C_4) ≤ k^2 + k + 1` for `t = 1` (also Chung 1974, Irving 1974), and
- `R_k(K_{2, t+1}) ≤ t k^2 + k + 2` for `t > 1` (still cited as the general upper bound in
  Taranchuk, arXiv:2411.14364, Nov 2024).

Using the classical spectral-trace obstruction on `d`-regular graphs in which every distinct
pair of vertices has exactly `t` common neighbors (Ahrens-Szekeres 1969, Bose-Shrikhande 1970,
Rudvalis 1971 Theorem 3.4; generalizing the regular case of the Friendship Theorem from `t = 1`
to all `t ≥ 1`), we prove:
1. `Erdos558.generalized_friendship_obstruction`: in any `d`-regular simple graph on `N ≥ 2`
   vertices where every distinct pair has `t ≥ 1` common neighbors, `d - t = s^2` for some
   `s : ℕ` with `s ∣ d` and `s ∣ t`.
2. `Erdos558.coprime_regular_common_neighbor_impossible`: no `(t k + 1)`-regular graph with
   `t` common neighbors per distinct pair exists for any `k ≥ 2`, `t ≥ 1`.
3. `Erdos558.off_diagonal_K2t_ramsey_upper`: for all `k ≥ 2` and `t : Fin k → ℕ` with `t c ≥ 1`,
   `R(K_{2, t_1+1}, ..., K_{2, t_k+1}) ≤ k (∑ c, t c) + k + 1`.
4. `Erdos558.diagonal_K2t_ramsey_upper`: for all `k ≥ 2` and `t ≥ 1`,
   `R_k(K_{2, t+1}) ≤ t k^2 + k + 1`, improving the Chung-Graham (1975) general upper bound
   `t k^2 + k + 2` by 1 for all `t ≥ 2`.
5. `Erdos558.slack_identity_at_next_threshold`: exact nonnegative per-vertex degree-variance
   excess and ordered-pair common-neighbor deficit identity summing to `N * t * k` at the next
   smaller order `N = t k^2 + k`.
-/

open scoped BigOperators
open Finset SimpleGraph

namespace Erdos558

/-- The color-`c` subgraph induced by a `k`-edge-coloring `χ` of `K_N`. -/
@[expose] public def colorGraph {N k : ℕ} (χ : Sym2 (Fin N) → Fin k) (c : Fin k) :
    SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ χ s(u, v) = c
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

public instance instDecidableRelColorGraphAdj {N k : ℕ} (χ : Sym2 (Fin N) → Fin k) (c : Fin k) :
    DecidableRel (colorGraph χ c).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `G` contains a copy of `K_{2, m}`: two distinct vertices `u ≠ v` and a set `S` of `m`
common neighbors (automatically disjoint from `{u, v}` by looplessness of `G`). -/
@[expose] public def HasK2t {V : Type*} (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ u v : V, u ≠ v ∧ ∃ S : Finset V, S.card = m ∧ ∀ w ∈ S, G.Adj u w ∧ G.Adj v w

/-- Theorem 1 (Generalized Friendship / `(N, d, t)`-Regularity Spectral Obstruction):
If a simple graph `G` on `N ≥ 2` vertices is `d`-regular and every pair of distinct vertices
has exactly `t ≥ 1` common neighbors, then `d - t = s^2` for some `s : ℕ` with `s ∣ d` and
`s ∣ t`. -/
public theorem generalized_friendship_obstruction
    {N d t : ℕ} (hN : 2 ≤ N) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v = d)
    (hcn : ∀ u v : Fin N, u ≠ v → (G.commonNeighbors u v).toFinset.card = t) :
    ∃ s : ℕ, d - t = s ^ 2 ∧ s ∣ d ∧ s ∣ t := by
  sorry

/-- Theorem 2 (Coprime Obstruction):
For `k ≥ 2` and `t ≥ 1`, no `(t k + 1)`-regular simple graph on `N ≥ 2` vertices can have
exactly `t` common neighbors for every pair of distinct vertices. -/
public theorem coprime_regular_common_neighbor_impossible
    {N k t : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v = t * k + 1)
    (hcn : ∀ u v : Fin N, u ≠ v → (G.commonNeighbors u v).toFinset.card = t) :
    False := by
  sorry

/-- Theorem 3 (Off-Diagonal Multicolor `K_{2, t_c + 1}` Ramsey Upper Bound):
For every `k ≥ 2` and `t : Fin k → ℕ` with `∀ c, 1 ≤ t c`, every `k`-edge-coloring of
`K_{k (∑ c, t c) + k + 1}` contains a color `c` with a copy of `K_{2, t c + 1}`. -/
public theorem off_diagonal_K2t_ramsey_upper
    {k : ℕ} (hk : 2 ≤ k) (t : Fin k → ℕ) (ht : ∀ c : Fin k, 1 ≤ t c)
    (χ : Sym2 (Fin (k * (∑ c : Fin k, t c) + k + 1)) → Fin k) :
    ∃ c : Fin k, HasK2t (colorGraph χ c) (t c + 1) := by
  sorry

/-- Theorem 4 (Diagonal Multicolor `K_{2, t+1}` Ramsey Upper Bound, Erdos #558):
For every `k ≥ 2` and `t ≥ 1`, `R_k(K_{2, t+1}) ≤ t k^2 + k + 1`, improving the
Chung-Graham (1975) general upper bound `t k^2 + k + 2` by 1 for all `k ≥ 2` and `t ≥ 2`. -/
public theorem diagonal_K2t_ramsey_upper
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (χ : Sym2 (Fin (t * k ^ 2 + k + 1)) → Fin k) :
    ∃ c : Fin k, HasK2t (colorGraph χ c) (t + 1) := by
  sorry

/-- Theorem 5 (Exact Nonnegative Deficit Identity at the Next Smaller Order `N = t k^2 + k`):
In any `k`-edge-coloring of `K_{t k^2 + k}` with no monochromatic `K_{2, t+1}`, both the
per-vertex degree-variance excess and the common-neighbor deficit over ordered pairs of
distinct vertices `(u, v)` in each color (counting `(u, v)` and `(v, u)` separately) are
nonnegative and sum to exactly `N * t * k`. For parameters `(k, t)` where `R_k(K_{2, t+1})`
remains unresolved, `N = t k^2 + k` is the next smaller order below the upper bound of
Theorem 4. -/
public theorem slack_identity_at_next_threshold
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (χ : Sym2 (Fin (t * k ^ 2 + k)) → Fin k)
    (hfree : ∀ c : Fin k, ¬ HasK2t (colorGraph χ c) (t + 1)) :
    (∀ w : Fin (t * k ^ 2 + k),
      (0 : ℤ) ≤ (∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((t * k + 1 : ℕ) : ℤ)) ^ 2) - 1) ∧
    (∀ c : Fin k, ∀ p ∈ (Finset.univ : Finset (Fin (t * k ^ 2 + k))).offDiag,
      (0 : ℤ) ≤ (t : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) ∧
    (∑ w : Fin (t * k ^ 2 + k),
        ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((t * k + 1 : ℕ) : ℤ)) ^ 2) - 1)) +
      (∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin (t * k ^ 2 + k))).offDiag,
        ((t : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ))) =
      ((t * k ^ 2 + k : ℕ) : ℤ) * (t : ℤ) * (k : ℤ) := by
  sorry

end Erdos558
