module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Erdos Problem #558: Complete Lean 4 Proof

Self-contained Lean 4.36.0 + Mathlib proof (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:
- `Erdos558.generalized_friendship_obstruction`
- `Erdos558.coprime_regular_common_neighbor_impossible`
- `Erdos558.off_diagonal_K2t_ramsey_upper`
- `Erdos558.diagonal_K2t_ramsey_upper`
- `Erdos558.slack_identity_at_next_threshold`

Does not import `Challenge.lean`.
-/

open scoped BigOperators
open Finset SimpleGraph Matrix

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

section Helpers

/-- Double-counting ordered cherries `(w; u, v)` (`u ≠ v`, `u ~ w`, `v ~ w`) in a finite simple
graph `G`. -/
private lemma sum_deg_mul_pred_eq_sum_commonNeighbors
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ w : V, G.degree w * (G.degree w - 1) =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.commonNeighbors p.1 p.2).toFinset.card := by
  have hL : ∀ w : V, G.degree w * (G.degree w - 1) = (G.neighborFinset w).offDiag.card := by
    intro w
    rw [Finset.offDiag_card, G.card_neighborFinset_eq_degree, Nat.mul_sub_left_distrib, mul_one]
  simp_rw [hL]
  have h1 :
      ∑ w : V, (G.neighborFinset w).offDiag.card =
        ∑ w : V, ∑ p ∈ (Finset.univ : Finset V).offDiag,
          if G.Adj p.1 w ∧ G.Adj p.2 w then 1 else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext ⟨u, v⟩
    simp [Finset.mem_offDiag, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
    tauto
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext w
  rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `G` has no `K_{2, m + 1}`, then every pair of distinct vertices has at most `m`
common neighbors. -/
private lemma commonNeighbors_le_of_not_hasK2t
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m : ℕ} (hfree : ¬ HasK2t G (m + 1)) {u v : V} (huv : u ≠ v) :
    (G.commonNeighbors u v).toFinset.card ≤ m := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgt
  apply hfree
  refine ⟨u, v, huv, S, hScard, fun w hw => ?_⟩
  have hw' := hSsub hw
  rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at hw'
  exact hw'

/-- At every vertex `w`, the degrees across all colors sum to `N - 1`. -/
private lemma sum_colorGraph_degree {N k : ℕ} (χ : Sym2 (Fin N) → Fin k) (w : Fin N) :
    ∑ c : Fin k, (colorGraph χ c).degree w = N - 1 := by
  have hdeg : ∀ c : Fin k, (colorGraph χ c).degree w =
      ((Finset.univ.erase w).filter (fun u => χ s(w, u) = c)).card := by
    intro c
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, colorGraph, ne_comm]
  simp_rw [hdeg]
  rw [← Finset.card_biUnion]
  · have hcov :
        (Finset.univ : Finset (Fin k)).biUnion
          (fun c => (Finset.univ.erase w).filter (fun u => χ s(w, u) = c)) =
        Finset.univ.erase w := by
      ext u
      simp
    rw [hcov, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_fin]
  · intro c₁ _ c₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [Finset.mem_filter] at hu₁ hu₂
    exact hne (hu₁.2.symm.trans hu₂.2)

/-- In a `d`-regular graph on `N ≥ 2` vertices where every distinct pair has `t ≥ 1` common
neighbors, we necessarily have `t < d` and `d * (d - 1) = (N - 1) * t`. -/
private lemma regular_commonNeighbors_params
    {N d t : ℕ} (hN : 2 ≤ N) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v = d)
    (hcn : ∀ u v : Fin N, u ≠ v → (G.commonNeighbors u v).toFinset.card = t) :
    d * (d - 1) = (N - 1) * t ∧ t < d := by
  have hsum := sum_deg_mul_pred_eq_sum_commonNeighbors G
  have hL : ∑ w : Fin N, G.degree w * (G.degree w - 1) = N * (d * (d - 1)) := by
    simp [hdeg]
  have hR : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      (G.commonNeighbors p.1 p.2).toFinset.card = (N * (N - 1)) * t := by
    have hcongr : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (G.commonNeighbors p.1 p.2).toFinset.card =
        ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, t := by
      refine Finset.sum_congr rfl fun p hp => hcn p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    rw [hcongr, Finset.sum_const, Finset.offDiag_card, Finset.card_fin, smul_eq_mul,
      Nat.mul_sub_left_distrib, mul_one]
  have heq : N * (d * (d - 1)) = N * ((N - 1) * t) := by
    calc N * (d * (d - 1))
        = ∑ w : Fin N, G.degree w * (G.degree w - 1) := hL.symm
      _ = ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
            (G.commonNeighbors p.1 p.2).toFinset.card := hsum
      _ = (N * (N - 1)) * t := hR
      _ = N * ((N - 1) * t) := by ring
  have hNpos : 0 < N := by omega
  have hmul : d * (d - 1) = (N - 1) * t := Nat.eq_of_mul_eq_mul_left hNpos heq
  have hd_le : d ≤ N - 1 := by
    have v0 : Fin N := ⟨0, hNpos⟩
    have := G.degree_lt_card_verts v0
    rw [hdeg v0, Fintype.card_fin] at this
    omega
  have htd : t < d := by
    by_contra hle
    push Not at hle
    have h1 : d * (d - 1) < d * t := by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp at hmul; omega
      · exact Nat.mul_lt_mul_of_pos_left (by omega) hdpos
    have h2 : d * t ≤ (N - 1) * t := Nat.mul_le_mul_right t hd_le
    omega
  exact ⟨hmul, htd⟩

/-- Pure natural-number divisibility lemma: if `m^2 * (d - t) = d^2` with `m ≥ 1` and `t < d`,
then `d - t = s^2` for some `s : ℕ` with `s ∣ d` and `s ∣ t`. -/
private lemma nat_sq_dvd_of_mul_eq_sq
    {m d t : ℕ} (hm : 1 ≤ m) (htd : t < d) (heq : m ^ 2 * (d - t) = d ^ 2) :
    ∃ s : ℕ, d - t = s ^ 2 ∧ s ∣ d ∧ s ∣ t := by
  have hm2dvd : m ^ 2 ∣ d ^ 2 := ⟨d - t, heq.symm⟩
  have hmdvd : m ∣ d := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hm2dvd
  obtain ⟨s, rfl⟩ := hmdvd
  have hm2pos : 0 < m ^ 2 := by positivity
  have hdt : m * s - t = s ^ 2 := by
    have h1 : m ^ 2 * (m * s - t) = m ^ 2 * s ^ 2 := by
      calc m ^ 2 * (m * s - t) = (m * s) ^ 2 := heq
        _ = m ^ 2 * s ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left hm2pos h1
  have hs_le_m : s ≤ m := by
    have hle : s ^ 2 ≤ m * s := hdt ▸ Nat.sub_le (m * s) t
    nlinarith
  have hsd : s ∣ m * s := dvd_mul_left s m
  have hst : s ∣ t := by
    refine ⟨m - s, ?_⟩
    have hsub : s * (m - s) = m * s - s ^ 2 := by
      rw [Nat.mul_sub_left_distrib, mul_comm s m, sq]
    omega
  exact ⟨s, hdt, hsd, hst⟩

end Helpers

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
  have ⟨hmul, htd⟩ := regular_commonNeighbors_params hN ht G hdeg hcn
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  -- Adjacency matrix `A` over `ℝ` and all-ones matrix `J`.
  let A : Matrix (Fin N) (Fin N) ℝ := G.adjMatrix ℝ
  let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  let B : Matrix (Fin N) (Fin N) ℝ := A - ((d : ℝ) / (N : ℝ)) • J
  -- Basic algebraic identities for `A` and `J`.
  have hAsym : A.IsSymm := G.isSymm_adjMatrix
  have hJsym : J.IsSymm := by
    ext i j; simp [J]
  have hBsym : B.IsSymm := by
    ext i j
    simp only [B, Matrix.transpose_sub, Matrix.transpose_smul, hAsym.eq, hJsym.eq]
  have hBherm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hBsym.eq
  -- `A * J = d • J` and `J * A = d • J` and `J * J = N • J`.
  have hAJ : A * J = (d : ℝ) • J := by
    ext i j
    simp only [A, J, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    have hsum : ∑ x : Fin N, G.adjMatrix ℝ i x = (G.degree i : ℝ) := by
      simp only [SimpleGraph.adjMatrix_apply]
      rw [Finset.sum_boole]
      congr 1
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp [SimpleGraph.mem_neighborFinset]
    simpa [hdeg i] using hsum
  have hJA : J * A = (d : ℝ) • J := by
    calc J * A = (Aᵀ * Jᵀ)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
      _ = (A * J)ᵀ := by rw [hAsym.eq, hJsym.eq]
      _ = ((d : ℝ) • J)ᵀ := by rw [hAJ]
      _ = (d : ℝ) • J := by rw [Matrix.transpose_smul, hJsym.eq]
  have hJJ : J * J = (N : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  -- `A * A = (d - t) • 1 + t • J`.
  have hAA : A * A = ((d : ℝ) - (t : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) + (t : ℝ) • J := by
    ext i j
    simp only [A, J, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_one]
    have hprod : ∑ x : Fin N, G.adjMatrix ℝ i x * G.adjMatrix ℝ x j =
        ((Finset.univ.filter (fun x => G.Adj i x ∧ G.Adj j x)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
      by_cases h1 : G.Adj i x <;> by_cases h2 : G.Adj j x <;> simp [h1, h2]
    rw [hprod]
    by_cases hij : i = j
    · subst hij
      have hcard : (Finset.univ.filter (fun x => G.Adj i x ∧ G.Adj i x)).card = d := by
        rw [← hdeg i, ← G.card_neighborFinset_eq_degree]
        congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hcard]
      simp
    · have hcard : (Finset.univ.filter (fun x => G.Adj i x ∧ G.Adj j x)).card = t := by
        rw [← hcn i j hij]
        congr 1
        ext x
        rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hcard, ite_eq_right_iff.mpr (fun h => absurd h hij)]
      simp
  -- `B * J = 0` and `B * B * B = (d - t) • B`.
  have hBJ : B * J = 0 := by
    simp only [B, sub_mul, smul_mul_assoc, hAJ, hJJ, smul_smul]
    rw [div_mul_cancel₀ _ hNne, sub_self]
  have hJB : J * B = 0 := by
    simp only [B, mul_sub, mul_smul_comm, hJA, hJJ, smul_smul]
    rw [div_mul_cancel₀ _ hNne, sub_self]
  have hBB : B * B = ((d : ℝ) - (t : ℝ)) • ((1 : Matrix (Fin N) (Fin N) ℝ) - ((1 : ℝ) / (N : ℝ)) • J) := by
    have hBA : B * A = A * A - ((d : ℝ) ^ 2 / (N : ℝ)) • J := by
      simp only [B, sub_mul, smul_mul_assoc, hJA, smul_smul]
      ring_nf
    have hBB1 : B * B = B * A := by
      calc B * B = B * (A - ((d : ℝ) / (N : ℝ)) • J) := rfl
        _ = B * A - ((d : ℝ) / (N : ℝ)) • (B * J) := by rw [mul_sub, mul_smul_comm]
        _ = B * A := by rw [hBJ, smul_zero, sub_zero]
    rw [hBB1, hBA, hAA]
    have hd2 : (d : ℝ) ^ 2 = (d : ℝ) - (t : ℝ) + (N : ℝ) * (t : ℝ) := by
      have hmulR : (d : ℝ) * ((d : ℝ) - 1) = ((N : ℝ) - 1) * (t : ℝ) := by
        have h1 : ((d * (d - 1) : ℕ) : ℝ) = (((N - 1) * t : ℕ) : ℝ) := by exact_mod_cast hmul
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d),
          Nat.cast_sub (by omega : 1 ≤ N)] at h1
        simpa using h1
      linarith
    ext i j
    simp only [J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, mul_one]
    field_simp [hNne]
    nlinarith [hd2]
  have hB3 : B * B * B = ((d : ℝ) - (t : ℝ)) • B := by
    rw [hBB, smul_mul_assoc, sub_mul, one_mul, smul_mul_assoc, hJB, smul_zero, sub_zero]
  -- Trace of `B` is `-d`.
  have htrB : B.trace = -(d : ℝ) := by
    have htrA : A.trace = 0 := by
      simp [A, Matrix.trace, SimpleGraph.adjMatrix_apply]
    have htrJ : J.trace = (N : ℝ) := by
      simp [J, Matrix.trace]
    simp only [B, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrA, htrJ, zero_sub]
    rw [div_mul_cancel₀ _ hNne]
  -- Spectral step: every eigenvalue `μ` of `B` satisfies `μ^3 = (d - t) * μ`.
  let r : ℝ := Real.sqrt ((d : ℝ) - (t : ℝ))
  have hdt_pos : (0 : ℝ) < (d : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (d : ℝ) := by exact_mod_cast htd
    linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdt_pos
  have hr_sq : r ^ 2 = (d : ℝ) - (t : ℝ) := Real.sq_sqrt (le_of_lt hdt_pos)
  have heig_val : ∀ j : Fin N, hBherm.eigenvalues j = 0 ∨
      hBherm.eigenvalues j = r ∨ hBherm.eigenvalues j = -r := by
    intro j
    set v : Fin N → ℝ := ⇑(hBherm.eigenvectorBasis j)
    set μ : ℝ := hBherm.eigenvalues j
    have hv_eig : B *ᵥ v = μ • v := hBherm.mulVec_eigenvectorBasis j
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hnorm : ‖hBherm.eigenvectorBasis j‖ = 1 := hBherm.eigenvectorBasis.orthonormal.1 j
      have hzero : hBherm.eigenvectorBasis j = 0 := by
        ext i; exact congr_fun hv0 i
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have hB3v : (B * B * B) *ᵥ v = (μ ^ 3) • v := by
      calc (B * B * B) *ᵥ v
          = (B * B) *ᵥ (B *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
        _ = B *ᵥ (B *ᵥ (B *ᵥ v)) := by rw [← Matrix.mulVec_mulVec]
        _ = B *ᵥ (B *ᵥ (μ • v)) := by rw [hv_eig]
        _ = B *ᵥ (μ • (B *ᵥ v)) := by rw [Matrix.mulVec_smul]
        _ = B *ᵥ (μ • (μ • v)) := by rw [hv_eig]
        _ = μ • (μ • (B *ᵥ v)) := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        _ = μ • (μ • (μ • v)) := by rw [hv_eig]
        _ = (μ ^ 3) • v := by rw [smul_smul, smul_smul]; ring_nf
    have hRHSv : (((d : ℝ) - (t : ℝ)) • B) *ᵥ v = (((d : ℝ) - (t : ℝ)) * μ) • v := by
      rw [Matrix.smul_mulVec, hv_eig, smul_smul]
    have hsmul_eq : (μ ^ 3) • v = (((d : ℝ) - (t : ℝ)) * μ) • v := by
      rw [← hB3v, hB3, hRHSv]
    have hpoly : μ ^ 3 = ((d : ℝ) - (t : ℝ)) * μ := smul_left_injective ℝ hv_ne hsmul_eq
    have hfac : μ * (μ - r) * (μ + r) = 0 := by
      have : μ * (μ - r) * (μ + r) = μ ^ 3 - r ^ 2 * μ := by ring
      rw [this, hr_sq]
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hp
      · exact Or.inl h0
      · exact Or.inr (Or.inl (sub_eq_zero.mp hp))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h2))
  -- Partition `Fin N` into `{μ = r}`, `{μ = -r}`, `{μ = 0}` and evaluate `tr(B) = ∑ μ`.
  let Spos : Finset (Fin N) := Finset.univ.filter (fun j => hBherm.eigenvalues j = r)
  let Sneg : Finset (Fin N) := Finset.univ.filter (fun j => hBherm.eigenvalues j = -r)
  have hsum_eig : ∑ j : Fin N, hBherm.eigenvalues j =
      ((Spos.card : ℝ) - (Sneg.card : ℝ)) * r := by
    have hsplit : ∀ j : Fin N, hBherm.eigenvalues j =
        (if hBherm.eigenvalues j = r then r else 0) +
        (if hBherm.eigenvalues j = -r then -r else 0) := by
      intro j
      rcases heig_val j with h0 | hp | hn
      · simp [h0, ne_of_gt hr_pos]
      · simp [hp, (by linarith : r ≠ -r)]
      · simp [hn, (by linarith : -r ≠ r)]
    have hsum1 : ∑ j : Fin N, hBherm.eigenvalues j =
        (∑ j : Fin N, if hBherm.eigenvalues j = r then r else 0) +
        (∑ j : Fin N, if hBherm.eigenvalues j = -r then -r else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hsplit j
    have h1 : ∑ j : Fin N, (if hBherm.eigenvalues j = r then r else 0) = (Spos.card : ℝ) * r := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ j : Fin N, (if hBherm.eigenvalues j = -r then -r else 0) =
        -((Sneg.card : ℝ) * r) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum1, h1, h2]
    ring
  have htr_sum : B.trace = ∑ j : Fin N, hBherm.eigenvalues j := by
    simpa using hBherm.trace_eq_sum_eigenvalues
  have htr_eq : ((Spos.card : ℝ) - (Sneg.card : ℝ)) * r = -(d : ℝ) := by
    rw [← hsum_eig, ← htr_sum, htrB]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hlt_card : Spos.card < Sneg.card := by
    by_contra hle
    push Not at hle
    have hnonneg : (0 : ℝ) ≤ ((Spos.card : ℝ) - (Sneg.card : ℝ)) * r := by
      apply mul_nonneg
      · have : (Sneg.card : ℝ) ≤ (Spos.card : ℝ) := by exact_mod_cast hle
        linarith
      · exact le_of_lt hr_pos
    linarith
  let m : ℕ := Sneg.card - Spos.card
  have hm_pos : 1 ≤ m := by omega
  have hmr : (m : ℝ) * r = (d : ℝ) := by
    have hm_cast : (m : ℝ) = (Sneg.card : ℝ) - (Spos.card : ℝ) := by
      exact Nat.cast_sub (le_of_lt hlt_card)
    rw [hm_cast]
    linarith
  have hsqR : ((m ^ 2 * (d - t) : ℕ) : ℝ) = ((d ^ 2 : ℕ) : ℝ) := by
    have h1 : ((m : ℝ) * r) ^ 2 = (d : ℝ) ^ 2 := by rw [hmr]
    rw [mul_pow, hr_sq] at h1
    push_cast [Nat.cast_sub (le_of_lt htd)]
    linarith
  have hsqN : m ^ 2 * (d - t) = d ^ 2 := Nat.cast_injective hsqR
  exact nat_sq_dvd_of_mul_eq_sq hm_pos htd hsqN

/-- Theorem 2 (Coprime Obstruction):
For `k ≥ 2` and `t ≥ 1`, no `(t k + 1)`-regular simple graph on `N ≥ 2` vertices can have
exactly `t` common neighbors for every pair of distinct vertices. -/
public theorem coprime_regular_common_neighbor_impossible
    {N k t : ℕ} (hN : 2 ≤ N) (hk : 2 ≤ k) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin N, G.degree v = t * k + 1)
    (hcn : ∀ u v : Fin N, u ≠ v → (G.commonNeighbors u v).toFinset.card = t) :
    False := by
  obtain ⟨s, hsq, hsd, hst⟩ := generalized_friendship_obstruction hN ht G hdeg hcn
  have hs_tk : s ∣ t * k := dvd_mul_of_dvd_left hst k
  have hs1 : s ∣ 1 := (Nat.dvd_add_right hs_tk).mp hsd
  have hs_eq : s = 1 := Nat.eq_one_of_dvd_one hs1
  rw [hs_eq] at hsq
  have : 2 ≤ t * k + 1 - t := by
    have htk : 2 * t ≤ t * k := by
      calc 2 * t = t * 2 := by ring
        _ ≤ t * k := Nat.mul_le_mul_left t hk
    omega
  omega

/-- Theorem 3 (Off-Diagonal Multicolor `K_{2, t_c + 1}` Ramsey Upper Bound):
For every `k ≥ 2` and `t : Fin k → ℕ` with `∀ c, 1 ≤ t c`, every `k`-edge-coloring of
`K_{k (∑ c, t c) + k + 1}` contains a color `c` with a copy of `K_{2, t c + 1}`. -/
public theorem off_diagonal_K2t_ramsey_upper
    {k : ℕ} (hk : 2 ≤ k) (t : Fin k → ℕ) (ht : ∀ c : Fin k, 1 ≤ t c)
    (χ : Sym2 (Fin (k * (∑ c : Fin k, t c) + k + 1)) → Fin k) :
    ∃ c : Fin k, HasK2t (colorGraph χ c) (t c + 1) := by
  by_contra hno
  push Not at hno
  let T : ℕ := ∑ c : Fin k, t c
  let N : ℕ := k * T + k + 1
  have hTpos : 1 ≤ T := by
    have c0 : Fin k := ⟨0, by omega⟩
    have h1 : t c0 ≤ ∑ c : Fin k, t c :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c0)
    have h2 := ht c0
    omega
  have hNge2 : 2 ≤ N := by
    have : 2 ≤ k * T := by nlinarith
    dsimp [N]; omega
  -- Common-neighbor upper bound in each color.
  have hcn_le : ∀ (c : Fin k) (u v : Fin N), u ≠ v →
      ((colorGraph χ c).commonNeighbors u v).toFinset.card ≤ t c :=
    fun c _ _ huv => commonNeighbors_le_of_not_hasK2t (colorGraph χ c) (hno c) huv
  -- Exact variance identity at `N = k * T + k + 1`, `d_0 = T + 1`.
  have hvar : ∀ w : Fin N,
      ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
        (k : ℤ) * ((T : ℤ) + 1) * (T : ℤ) +
          ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 := by
    intro w
    have hsumw : ∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) = (k : ℤ) * ((T : ℤ) + 1) := by
      have hnat := sum_colorGraph_degree χ w
      have hcast : ((∑ c : Fin k, (colorGraph χ c).degree w : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum] at hcast
      have hN1 : ((N - 1 : ℕ) : ℤ) = (k : ℤ) * ((T : ℤ) + 1) := by
        have : N - 1 = k * (T + 1) := by dsimp [N]; ring_nf
        rw [this]; push_cast; ring
      linarith
    have hexp : ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 =
        (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
          2 * ((T : ℤ) + 1) * (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ)) +
          (k : ℤ) * ((T : ℤ) + 1) ^ 2 := by
      have hpt : ∀ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 =
          ((colorGraph χ c).degree w : ℤ) ^ 2 -
            2 * ((T : ℤ) + 1) * ((colorGraph χ c).degree w : ℤ) + ((T : ℤ) + 1) ^ 2 := by
        intro c; ring
      calc ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2
          = ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) ^ 2 -
              2 * ((T : ℤ) + 1) * ((colorGraph χ c).degree w : ℤ) + ((T : ℤ) + 1) ^ 2) :=
            Finset.sum_congr rfl fun c _ => hpt c
        _ = (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
            (∑ c : Fin k, 2 * ((T : ℤ) + 1) * ((colorGraph χ c).degree w : ℤ)) +
            (∑ _c : Fin k, ((T : ℤ) + 1) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
            2 * ((T : ℤ) + 1) * (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ)) +
            (k : ℤ) * ((T : ℤ) + 1) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hLHS : ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) *
        (((colorGraph χ c).degree w : ℤ) - 1)) =
        (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
          (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ)) := by
      have hpt : ∀ c : Fin k, ((colorGraph χ c).degree w : ℤ) *
          (((colorGraph χ c).degree w : ℤ) - 1) =
          ((colorGraph χ c).degree w : ℤ) ^ 2 - ((colorGraph χ c).degree w : ℤ) := by
        intro c; ring
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => hpt c
    nlinarith
  -- Double-counting in `ℤ`.
  have hdc : ∑ c : Fin k, ∑ w : Fin N,
        (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
      ∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hnat := sum_deg_mul_pred_eq_sum_commonNeighbors (colorGraph χ c)
    have hcast : ((∑ w : Fin N, (colorGraph χ c).degree w * ((colorGraph χ c).degree w - 1) : ℕ) : ℤ) =
        ((∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          ((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_sum] at hcast
    rw [← hcast]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases Nat.eq_zero_or_pos ((colorGraph χ c).degree w) with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  -- Combine variance identity and double-counting into a zero-sum of nonnegative terms.
  have htot :
      (∑ w : Fin N, ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2) +
      (∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        ((t c : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ))) = 0 := by
    have hLsum : ∑ w : Fin N, ∑ c : Fin k,
        (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
        (N : ℤ) * (k : ℤ) * ((T : ℤ) + 1) * (T : ℤ) +
          ∑ w : Fin N, ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 := by
      calc ∑ w : Fin N, ∑ c : Fin k,
            (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1))
          = ∑ w : Fin N, ((k : ℤ) * ((T : ℤ) + 1) * (T : ℤ) +
              ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2) :=
            Finset.sum_congr rfl fun w _ => hvar w
        _ = (∑ _w : Fin N, (k : ℤ) * ((T : ℤ) + 1) * (T : ℤ)) +
            ∑ w : Fin N, ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 :=
            Finset.sum_add_distrib
        _ = (N : ℤ) * (k : ℤ) * ((T : ℤ) + 1) * (T : ℤ) +
            ∑ w : Fin N, ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hRcap : ∑ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t c : ℤ) =
        (N : ℤ) * (k : ℤ) * ((T : ℤ) + 1) * (T : ℤ) := by
      have hoff : ((Finset.univ : Finset (Fin N)).offDiag.card : ℤ) =
          (N : ℤ) * (k : ℤ) * ((T : ℤ) + 1) := by
        rw [Finset.offDiag_card, Finset.card_fin]
        have hNsub : N * N - N = N * (k * (T + 1)) := by
          have : N - 1 = k * (T + 1) := by dsimp [N]; ring_nf
          calc N * N - N = N * (N - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
            _ = N * (k * (T + 1)) := by rw [this]
        rw [hNsub]; push_cast; ring
      have hconst : ∀ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t c : ℤ) =
          ((N : ℤ) * (k : ℤ) * ((T : ℤ) + 1)) * (t c : ℤ) := by
        intro c
        rw [Finset.sum_const, nsmul_eq_mul, hoff]
      calc ∑ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t c : ℤ)
          = ∑ c : Fin k, ((N : ℤ) * (k : ℤ) * ((T : ℤ) + 1)) * (t c : ℤ) :=
            Finset.sum_congr rfl fun c _ => hconst c
        _ = ((N : ℤ) * (k : ℤ) * ((T : ℤ) + 1)) * ∑ c : Fin k, (t c : ℤ) :=
            (Finset.mul_sum _ _ _).symm
        _ = (N : ℤ) * (k : ℤ) * ((T : ℤ) + 1) * (T : ℤ) := by
            have hTcast : ∑ c : Fin k, (t c : ℤ) = (T : ℤ) := (Nat.cast_sum _ _).symm
            rw [hTcast]
    have hsub : ∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        ((t c : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) =
        (∑ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t c : ℤ)) -
        (∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) := by
      simp_rw [Finset.sum_sub_distrib]
    have hdc_comm : ∑ c : Fin k, ∑ w : Fin N,
        (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
        ∑ w : Fin N, ∑ c : Fin k,
          (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) :=
      Finset.sum_comm
    rw [hsub, hRcap, ← hdc, hdc_comm, hLsum]
    ring
  have h1_nonneg : 0 ≤ ∑ w : Fin N, ∑ c : Fin k,
      (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2_nonneg : 0 ≤ ∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ((t c : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) := by
    refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun p hp => ?_
    have := hcn_le c p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
    linarith [Nat.cast_le (α := ℤ).mpr this]
  have h1_zero : ∑ w : Fin N, ∑ c : Fin k,
      (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 = 0 := by linarith
  have h2_zero : ∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ((t c : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) = 0 := by
    linarith
  -- Extract exact `(T + 1)`-regularity and exact `t c` common neighbors in every color.
  have hdeg_eq : ∀ (c : Fin k) (w : Fin N), (colorGraph χ c).degree w = T + 1 := by
    intro c w
    have hw0 : ∑ c' : Fin k, (((colorGraph χ c').degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h1_zero w (Finset.mem_univ w)
    have hc0 : (((colorGraph χ c).degree w : ℤ) - ((T : ℤ) + 1)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hw0 c (Finset.mem_univ c)
    have hsub0 : ((colorGraph χ c).degree w : ℤ) = ((T + 1 : ℕ) : ℤ) := by
      have := sq_eq_zero_iff.mp hc0
      push_cast; linarith
    exact Nat.cast_injective hsub0
  have hcn_eq : ∀ (c : Fin k) (u v : Fin N), u ≠ v →
      ((colorGraph χ c).commonNeighbors u v).toFinset.card = t c := by
    intro c u v huv
    have hc0 : ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        ((t c : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun c' _ =>
        Finset.sum_nonneg fun p hp => ?_).mp h2_zero c (Finset.mem_univ c)
      have := hcn_le c' p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
      linarith [Nat.cast_le (α := ℤ).mpr this]
    have hp0 : (t c : ℤ) - (((colorGraph χ c).commonNeighbors u v).toFinset.card : ℤ) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun p hp => ?_).mp hc0 (u, v) ?_
      · have := hcn_le c p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
        linarith [Nat.cast_le (α := ℤ).mpr this]
      · simp [Finset.mem_offDiag, huv]
    exact Nat.cast_injective (by linarith : (((colorGraph χ c).commonNeighbors u v).toFinset.card : ℤ) = (t c : ℤ))
  -- Apply Theorem 2 to color `c0 = 0`, using `T = k * t c0` from `regular_commonNeighbors_params`.
  let c0 : Fin k := ⟨0, by omega⟩
  have ⟨hmul0, _⟩ := regular_commonNeighbors_params hNge2 (ht c0) (colorGraph χ c0)
    (hdeg_eq c0) (hcn_eq c0)
  have hT_eq : T = t c0 * k := by
    have hN1 : N - 1 = k * (T + 1) := by dsimp [N]; ring_nf
    rw [hN1] at hmul0
    have h1 : (T + 1) * T = (T + 1) * (t c0 * k) := by
      have : T + 1 - 1 = T := Nat.add_sub_cancel T 1
      rw [this] at hmul0
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < T + 1) h1
  have hdeg0 : ∀ w : Fin N, (colorGraph χ c0).degree w = t c0 * k + 1 := fun w => by
    rw [hdeg_eq c0 w, hT_eq]
  exact coprime_regular_common_neighbor_impossible hNge2 hk (ht c0)
    (colorGraph χ c0) hdeg0 (hcn_eq c0)

/-- Theorem 4 (Diagonal Multicolor `K_{2, t+1}` Ramsey Upper Bound, Erdos #558):
For every `k ≥ 2` and `t ≥ 1`, `R_k(K_{2, t+1}) ≤ t k^2 + k + 1`, strictly improving the
Chung-Graham (1975) upper bound `t k^2 + k + 2` for all `k ≥ 2` and `t ≥ 2`. -/
public theorem diagonal_K2t_ramsey_upper
    {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (χ : Sym2 (Fin (t * k ^ 2 + k + 1)) → Fin k) :
    ∃ c : Fin k, HasK2t (colorGraph χ c) (t + 1) := by
  have heq : k * (∑ _c : Fin k, t) + k + 1 = t * k ^ 2 + k + 1 := by
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    ring
  let χ' : Sym2 (Fin (k * (∑ _c : Fin k, t) + k + 1)) → Fin k :=
    fun e => χ (e.map (Fin.cast heq))
  obtain ⟨c, u, v, huv, S, hScard, hSadj⟩ :=
    off_diagonal_K2t_ramsey_upper hk (fun _ => t) (fun _ => ht) χ'
  refine ⟨c, Fin.cast heq u, Fin.cast heq v, fun h => huv (Fin.cast_injective heq h),
    S.map ⟨Fin.cast heq, Fin.cast_injective heq⟩, by simpa using hScard, fun w hw => ?_⟩
  rcases Finset.mem_map.mp hw with ⟨w', hw', rfl⟩
  obtain ⟨huw, hvw⟩ := hSadj w' hw'
  refine ⟨⟨fun h => huw.1 (Fin.cast_injective heq h), ?_⟩,
          ⟨fun h => hvw.1 (Fin.cast_injective heq h), ?_⟩⟩
  · exact huw.2
  · exact hvw.2

/-- Theorem 5 (Exact Nonnegative Deficit Identity at the Open Threshold `N = t k^2 + k`):
In any `k`-edge-coloring of `K_{t k^2 + k}` with no monochromatic `K_{2, t+1}`, both the
per-vertex degree-variance excess and the per-pair common-neighbor deficit are nonnegative
and sum to exactly `N * t * k`. -/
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
  have _ := ht
  let N : ℕ := t * k ^ 2 + k
  let d0 : ℤ := ((t * k + 1 : ℕ) : ℤ)
  have hsumw : ∀ w : Fin N, ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) = -1 := by
    intro w
    have hnat := sum_colorGraph_degree χ w
    have hcast : ((∑ c : Fin k, (colorGraph χ c).degree w : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum] at hcast
    have hN1 : ((N - 1 : ℕ) : ℤ) = (k : ℤ) * d0 - 1 := by
      have hNpos : 1 ≤ N := by dsimp [N]; nlinarith
      rw [Nat.cast_sub hNpos]
      dsimp [N, d0]
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hcast, hN1]
    ring
  have h1 : ∀ w : Fin N, (0 : ℤ) ≤ (∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1 := by
    intro w
    have hne : ∃ c : Fin k, ((colorGraph χ c).degree w : ℤ) - d0 ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) = 0 :=
        Finset.sum_eq_zero fun c _ => hall c
      linarith [hsumw w]
    obtain ⟨c0, hc0⟩ := hne
    have hsq1 : (1 : ℤ) ≤ (((colorGraph χ c0).degree w : ℤ) - d0) ^ 2 := by
      have : 1 ≤ |((colorGraph χ c0).degree w : ℤ) - d0| := Int.one_le_abs hc0
      nlinarith [sq_abs (((colorGraph χ c0).degree w : ℤ) - d0)]
    have hle : (((colorGraph χ c0).degree w : ℤ) - d0) ^ 2 ≤
        ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2 :=
      Finset.single_le_sum (f := fun c : Fin k => (((colorGraph χ c).degree w : ℤ) - d0) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ c0)
    linarith
  have h2 : ∀ c : Fin k, ∀ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      (0 : ℤ) ≤ (t : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ) := by
    intro c p hp
    have := commonNeighbors_le_of_not_hasK2t (colorGraph χ c) (hfree c)
      (Finset.mem_offDiag.mp hp).2.2
    linarith [Nat.cast_le (α := ℤ).mpr this]
  refine ⟨h1, h2, ?_⟩
  -- Exact identity via `∑ d(d-1)` and double-counting.
  have hvar : ∀ w : Fin N,
      ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
        (k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 1) +
          ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2 := by
    intro w
    have hdegsum : ∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) = (k : ℤ) * d0 - 1 := by
      have := hsumw w
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
      linarith
    have hexp : ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2 =
        (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
          2 * d0 * (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ)) + (k : ℤ) * d0 ^ 2 := by
      have hpt : ∀ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2 =
          ((colorGraph χ c).degree w : ℤ) ^ 2 - 2 * d0 * ((colorGraph χ c).degree w : ℤ) + d0 ^ 2 := by
        intro c; ring
      calc ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2
          = ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) ^ 2 -
              2 * d0 * ((colorGraph χ c).degree w : ℤ) + d0 ^ 2) :=
            Finset.sum_congr rfl fun c _ => hpt c
        _ = (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
            (∑ c : Fin k, 2 * d0 * ((colorGraph χ c).degree w : ℤ)) +
            (∑ _c : Fin k, d0 ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
            2 * d0 * (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ)) + (k : ℤ) * d0 ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hLHS : ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) *
        (((colorGraph χ c).degree w : ℤ) - 1)) =
        (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ) ^ 2) -
          (∑ c : Fin k, ((colorGraph χ c).degree w : ℤ)) := by
      have hpt : ∀ c : Fin k, ((colorGraph χ c).degree w : ℤ) *
          (((colorGraph χ c).degree w : ℤ) - 1) =
          ((colorGraph χ c).degree w : ℤ) ^ 2 - ((colorGraph χ c).degree w : ℤ) := by
        intro c; ring
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => hpt c
    rw [hdegsum] at hexp hLHS
    linarith
  have hdc : ∑ c : Fin k, ∑ w : Fin N,
        (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
      ∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have hnat := sum_deg_mul_pred_eq_sum_commonNeighbors (colorGraph χ c)
    have hcast : ((∑ w : Fin N, (colorGraph χ c).degree w * ((colorGraph χ c).degree w - 1) : ℕ) : ℤ) =
        ((∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
          ((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℕ) : ℤ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum, Nat.cast_sum] at hcast
    rw [← hcast]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases Nat.eq_zero_or_pos ((colorGraph χ c).degree w) with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
  have hLsum : ∑ w : Fin N, ∑ c : Fin k,
      (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
      (N : ℤ) * ((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2)) +
        ∑ w : Fin N, ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1) := by
    have hpt : ∀ w : Fin N,
        ∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
        ((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2)) +
          ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1) := by
      intro w; linarith [hvar w]
    calc ∑ w : Fin N, ∑ c : Fin k,
          (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1))
        = ∑ w : Fin N, (((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2)) +
            ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1)) :=
          Finset.sum_congr rfl fun w _ => hpt w
      _ = (∑ _w : Fin N, ((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2))) +
          ∑ w : Fin N, ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1) :=
          Finset.sum_add_distrib
      _ = (N : ℤ) * ((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2)) +
          ∑ w : Fin N, ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hRcap : ∑ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t : ℤ) =
      (k : ℤ) * ((N : ℤ) * ((N : ℤ) - 1)) * (t : ℤ) := by
    have hoff : ((Finset.univ : Finset (Fin N)).offDiag.card : ℤ) = (N : ℤ) * ((N : ℤ) - 1) := by
      rw [Finset.offDiag_card, Finset.card_fin]
      have hNpos : 1 ≤ N := by dsimp [N]; nlinarith
      have h1 : N * N - N = N * (N - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      rw [h1, Nat.cast_mul, Nat.cast_sub hNpos, Nat.cast_one]
    have hconst : ∀ _c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t : ℤ) =
        ((N : ℤ) * ((N : ℤ) - 1)) * (t : ℤ) := by
      intro _; rw [Finset.sum_const, nsmul_eq_mul, hoff]
    calc ∑ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t : ℤ)
        = ∑ _c : Fin k, ((N : ℤ) * ((N : ℤ) - 1)) * (t : ℤ) :=
          Finset.sum_congr rfl fun c _ => hconst c
      _ = (k : ℤ) * ((N : ℤ) * ((N : ℤ) - 1)) * (t : ℤ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hsub : ∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
      ((t : ℤ) - (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) =
      (∑ c : Fin k, ∑ _p ∈ (Finset.univ : Finset (Fin N)).offDiag, (t : ℤ)) -
      (∑ c : Fin k, ∑ p ∈ (Finset.univ : Finset (Fin N)).offDiag,
        (((colorGraph χ c).commonNeighbors p.1 p.2).toFinset.card : ℤ)) := by
    simp_rw [Finset.sum_sub_distrib]
  have hdc_comm : ∑ c : Fin k, ∑ w : Fin N,
      (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) =
      ∑ w : Fin N, ∑ c : Fin k,
        (((colorGraph χ c).degree w : ℤ) * (((colorGraph χ c).degree w : ℤ) - 1)) :=
    Finset.sum_comm
  rw [hsub, hRcap, ← hdc, hdc_comm, hLsum]
  change (∑ w : Fin N, ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1)) +
      ((k : ℤ) * ((N : ℤ) * ((N : ℤ) - 1)) * (t : ℤ) -
        ((N : ℤ) * ((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2)) +
          ∑ w : Fin N, ((∑ c : Fin k, (((colorGraph χ c).degree w : ℤ) - d0) ^ 2) - 1))) =
      (N : ℤ) * (t : ℤ) * (k : ℤ)
  have hd0_eq : d0 = (t : ℤ) * (k : ℤ) + 1 := by simp [d0]
  have hN_eq : (N : ℤ) = (t : ℤ) * (k : ℤ) ^ 2 + (k : ℤ) := by simp [N]
  have hS : (k : ℤ) * ((N : ℤ) * ((N : ℤ) - 1)) * (t : ℤ) -
      (N : ℤ) * ((k : ℤ) * d0 * (d0 - 1) - (2 * d0 - 2)) = (N : ℤ) * (t : ℤ) * (k : ℤ) := by
    rw [hd0_eq, hN_eq]; ring
  linarith

end Erdos558
