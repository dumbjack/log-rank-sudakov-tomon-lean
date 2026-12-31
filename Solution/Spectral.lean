/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib
public import Solution.Discrepancy

@[expose] public section

/-!
# Spectral Lower Bound on Discrepancy of Low-Rank `{0, 1}`-Matrices

We formalize Section 3 of Sudakov–Tomon (`arXiv:2311.18524`):
- Bipartite symmetrization `bipSym M` of an `n × n` `{0, 1}`-matrix `M`,
- Symmetry of its spectrum via sign-flip `F * A * F = -A`, giving
  `|{k | μ k > 0}| ≤ M.rank` and `∑_{μ k > 0} (μ k)^2 = ∑_{i, j} M i j`,
- Lemma 3.3 (near-regular spectral discrepancy bound via PSD test vectors and Bessel's inequality),
- Lemma 3.4 (pruning high-degree rows and columns to reduce general matrices to near-regular ones),
- Corollary 3.5: for even `n = 2a`, `1 / (8 r) ≤ density M ≤ 1 / 2`, there exist `a × a` subsets
  `X₀, Y₀` whose submatrix density drops by at least `√(density M) / (4680000 * √r)`.
-/

namespace LogRankConjecture.Spectral

open Discrepancy Matrix
open scoped RealInnerProductSpace

/-- Bipartite symmetrization `A ∈ ℝ^{(Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)}` of `M`. -/
def bipSym {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 M Mᵀ 0

lemma bipSym_isHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (bipSym M).IsHermitian := by
  ext x y
  cases x <;> cases y <;> simp [bipSym, Matrix.fromBlocks]

/-- Sign-flip matrix `F = diag(1, ..., 1, -1, ..., -1)`. -/
def signFlip (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diagonal (fun x => match x with | Sum.inl _ => 1 | Sum.inr _ => -1)

lemma signFlip_mul_self (n : ℕ) : signFlip n * signFlip n = 1 := by
  ext x y
  unfold signFlip
  rw [Matrix.diagonal_mul_diagonal]
  cases x <;> cases y <;> simp [Matrix.diagonal, Matrix.one_apply]

lemma signFlip_mul_bipSym_mul_signFlip {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    signFlip n * bipSym M * signFlip n = -bipSym M := by
  ext x y
  unfold signFlip bipSym
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases x <;> cases y <;> simp [Matrix.fromBlocks]

lemma bipSym_charpoly_eq_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (bipSym M).charpoly = (-bipSym M).charpoly := by
  rw [← signFlip_mul_bipSym_mul_signFlip M, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    signFlip_mul_self, Matrix.one_mul]

lemma bipSym_rank_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (bipSym M).rank ≤ 2 * M.rank := by
  let B1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 M 0 0
  let B2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 0 Mᵀ 0
  have hsplit : bipSym M = B1 + B2 := by
    ext x y
    cases x <;> cases y <;> simp [bipSym, B1, B2, Matrix.fromBlocks]
  rw [hsplit]
  have hadd : (B1 + B2).rank ≤ B1.rank + B2.rank := by
    unfold Matrix.rank
    rw [Matrix.mulVecLin_add]
    have h1 := Submodule.finrank_mono (LinearMap.range_add_le B1.mulVecLin B2.mulVecLin)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range B1.mulVecLin) (LinearMap.range B2.mulVecLin)
    omega
  have h1 : B1.rank ≤ M.rank := by
    have hfac : B1 =
        Matrix.of (fun (x : Fin n ⊕ Fin n) (i : Fin n) =>
          match x with | Sum.inl i' => if i' = i then (1 : ℝ) else 0 | Sum.inr _ => 0) *
        M *
        Matrix.of (fun (j : Fin n) (y : Fin n ⊕ Fin n) =>
          match y with | Sum.inl _ => (0 : ℝ) | Sum.inr j' => if j = j' then 1 else 0) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j => simp [B1, Matrix.mul_apply, Matrix.fromBlocks]
        | inr j =>
          simp [B1, Matrix.mul_apply, Matrix.fromBlocks]
      | inr i =>
        cases y <;> simp [B1, Matrix.mul_apply, Matrix.fromBlocks]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h2 : B2.rank ≤ M.rank := by
    have hfac : B2 =
        Matrix.of (fun (x : Fin n ⊕ Fin n) (i : Fin n) =>
          match x with | Sum.inl _ => (0 : ℝ) | Sum.inr i' => if i' = i then 1 else 0) *
        Mᵀ *
        Matrix.of (fun (j : Fin n) (y : Fin n ⊕ Fin n) =>
          match y with | Sum.inl j' => if j = j' then (1 : ℝ) else 0 | Sum.inr _ => 0) := by
      ext x y
      cases x with
      | inl i =>
        cases y <;> simp [B2, Matrix.mul_apply, Matrix.fromBlocks]
      | inr i =>
        cases y with
        | inl j => simp [B2, Matrix.mul_apply, Matrix.fromBlocks]
        | inr j => simp [B2, Matrix.mul_apply, Matrix.fromBlocks]
    rw [hfac]
    calc _ ≤ Mᵀ.rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
      _ = M.rank := Matrix.rank_transpose M
  omega

/-- Spectrum symmetry of `bipSym M`: the multiset of eigenvalues equals its negation. -/
lemma bipSym_eigenvalues_neg_multiset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Multiset.map (bipSym_isHermitian M).eigenvalues Finset.univ.val =
      Multiset.map (fun k => -(bipSym_isHermitian M).eigenvalues k) Finset.univ.val := by
  let hA := bipSym_isHermitian M
  have hchar_pos : (bipSym M).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (hA.eigenvalues k)) := hA.charpoly_eq
  have hchar_neg : (-bipSym M).charpoly =
      ∏ k, (Polynomial.X - Polynomial.C (-hA.eigenvalues k)) := by
    have hspec : -bipSym M =
        Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
          (Matrix.diagonal (fun k => -hA.eigenvalues k)) := by
      have hs := hA.spectral_theorem
      have hdiag : -(Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
          Matrix.diagonal (fun k => -hA.eigenvalues k) := by
        ext x y; by_cases h : x = y <;> simp [Matrix.diagonal, h]
      calc -bipSym M
          = -(Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
              (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) := by rw [← hs]
        _ = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
              (-(Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) := by rw [map_neg]
        _ = Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
              (Matrix.diagonal (fun k => -hA.eigenvalues k)) := by rw [hdiag]
    conv_lhs =>
      rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots1 : (bipSym M).charpoly.roots =
      Multiset.map hA.eigenvalues Finset.univ.val := by
    rw [hchar_pos, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots2 : (-bipSym M).charpoly.roots =
      Multiset.map (fun k => -hA.eigenvalues k) Finset.univ.val := by
    rw [hchar_neg, Polynomial.roots_prod]
    · simp
    · rw [Finset.prod_ne_zero_iff]
      intro k _
      exact Polynomial.X_sub_C_ne_zero (-hA.eigenvalues k)
  rw [← hroots1, ← hroots2, bipSym_charpoly_eq_neg M]

/-- Number of positive eigenvalues of `bipSym M` is at most `M.rank`. -/
lemma card_pos_eigenvalues_le_rank {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Finset.univ.filter (fun k => 0 < (bipSym_isHermitian M).eigenvalues k)).card ≤ M.rank := by
  let hA := bipSym_isHermitian M
  let μ := hA.eigenvalues
  have hmult := bipSym_eigenvalues_neg_multiset M
  have heq_card :
      (Finset.univ.filter (fun k => 0 < μ k)).card =
      (Finset.univ.filter (fun k => μ k < 0)).card := by
    have h1 : (Finset.univ.filter (fun k => 0 < μ k)).card =
        (Multiset.map μ Finset.univ.val).countP (fun x : ℝ => decide (0 < x)) := by
      rw [Multiset.countP_map]
      simp [Finset.card_def, Finset.filter_val]
    have h2 : (Finset.univ.filter (fun k => μ k < 0)).card =
        (Multiset.map (fun k => -μ k) Finset.univ.val).countP (fun x : ℝ => decide (0 < x)) := by
      rw [Multiset.countP_map]
      simp [Finset.card_def, Finset.filter_val]
    rw [h1, h2, hmult]
  have hunion :
      Finset.univ.filter (fun k => μ k ≠ 0) =
      Finset.univ.filter (fun k => 0 < μ k) ∪ Finset.univ.filter (fun k => μ k < 0) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : Disjoint
      (Finset.univ.filter (fun k => 0 < μ k))
      (Finset.univ.filter (fun k => μ k < 0)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter] at hk1 hk2
    linarith
  have hcard_nz : (Finset.univ.filter (fun k => μ k ≠ 0)).card = (bipSym M).rank := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h2le : 2 * (Finset.univ.filter (fun k => 0 < μ k)).card ≤ 2 * M.rank := by
    calc 2 * (Finset.univ.filter (fun k => 0 < μ k)).card
        = (Finset.univ.filter (fun k => 0 < μ k)).card +
          (Finset.univ.filter (fun k => μ k < 0)).card := by omega
      _ = (Finset.univ.filter (fun k => μ k ≠ 0)).card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
      _ = (bipSym M).rank := hcard_nz
      _ ≤ 2 * M.rank := bipSym_rank_le M
  change (Finset.univ.filter (fun k => 0 < μ k)).card ≤ M.rank
  omega

/-- Spectral coordinate formula for `A = bipSym M` and `A^2`. -/
lemma bipSym_sq_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (x : Fin n ⊕ Fin n) :
    ∑ k, ((bipSym_isHermitian M).eigenvalues k) ^ 2 *
      ((bipSym_isHermitian M).eigenvectorBasis k x) ^ 2 =
      ∑ y, bipSym M x y := by
  let hA := bipSym_isHermitian M
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := hA.eigenvectorUnitary
  have hAeq : bipSym M = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hAsq : bipSym M * bipSym M =
      U * Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * Uᵀ := by
    calc bipSym M * bipSym M
        = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal hA.eigenvalues * Uᵀ) := by
            conv_lhs => rw [hAeq]
      _ = U * Matrix.diagonal hA.eigenvalues * (Uᵀ * U) *
          Matrix.diagonal hA.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => (hA.eigenvalues k) ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; ext k; exact (sq (hA.eigenvalues k)).symm
  have hlhs : (bipSym M * bipSym M) x x =
      ∑ k, (hA.eigenvalues k) ^ 2 * (hA.eigenvectorBasis k x) ^ 2 := by
    rw [hAsq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    have hU : U x k = hA.eigenvectorBasis k x := hA.eigenvectorUnitary_apply x k
    have hUt : Uᵀ k x = hA.eigenvectorBasis k x := by
      rw [Matrix.transpose_apply]; exact hU
    rw [hU, hUt]; ring
  have hrhs : (bipSym M * bipSym M) x x = ∑ y, bipSym M x y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsym : bipSym M y x = bipSym M x y := by
      have := congr_fun (congr_fun (bipSym_isHermitian M) x) y
      simpa [Matrix.conjTranspose_apply] using this
    rw [hsym]
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [bipSym, Matrix.fromBlocks]
      | inr j =>
        simp only [bipSym, Matrix.fromBlocks_apply₁₂]
        rcases h01 i j with h | h <;> simp [h]
    | inr i =>
      cases y with
      | inl j =>
        simp only [bipSym, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply]
        rcases h01 j i with h | h <;> simp [h]
      | inr j => simp [bipSym, Matrix.fromBlocks]
  rw [← hlhs, hrhs]

/-- Sum of squares of positive eigenvalues equals `∑ i, ∑ j, M i j`. -/
lemma sum_pos_eigenvalues_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∑ k ∈ Finset.univ.filter (fun k => 0 < (bipSym_isHermitian M).eigenvalues k),
      ((bipSym_isHermitian M).eigenvalues k) ^ 2 = ∑ i, ∑ j, M i j := by
  let hA := bipSym_isHermitian M
  let μ := hA.eigenvalues
  -- First, ∑ k, μ_k^2 = 2 * ∑ i, ∑ j, M i j
  have htotal : ∑ k, (μ k) ^ 2 = 2 * ∑ i, ∑ j, M i j := by
    have h1 : ∑ x, ∑ k, (μ k) ^ 2 * (hA.eigenvectorBasis k x) ^ 2 =
        ∑ k, (μ k) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      have hnorm : ∑ x, (hA.eigenvectorBasis k x) ^ 2 = 1 := by
        have h1 := hA.eigenvectorBasis.orthonormal.1 k
        have hsq : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      rw [hnorm, mul_one]
    have h2 : ∑ x, ∑ k, (μ k) ^ 2 * (hA.eigenvectorBasis k x) ^ 2 =
        ∑ x, ∑ y, bipSym M x y :=
      Finset.sum_congr rfl fun x _ => bipSym_sq_diag M h01 x
    have h3 : ∑ x, ∑ y, bipSym M x y = 2 * ∑ i, ∑ j, M i j := by
      simp only [Fintype.sum_sum_type, bipSym, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.transpose_apply, Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_comm (f := fun j i => M i j)]
      ring
    linarith
  -- Second, ∑_{μ > 0} μ_k^2 = ∑_{μ < 0} μ_k^2 by spectrum symmetry
  have hmult := bipSym_eigenvalues_neg_multiset M
  have hsym :
      ∑ k ∈ Finset.univ.filter (fun k => 0 < μ k), (μ k) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k => μ k < 0), (μ k) ^ 2 := by
    let g : ℝ → ℝ := fun x => if 0 < x then x ^ 2 else 0
    have hlhs : ∑ k ∈ Finset.univ.filter (fun k => 0 < μ k), (μ k) ^ 2 =
        (Multiset.map g (Multiset.map μ Finset.univ.val)).sum := by
      rw [Multiset.map_map]
      change ∑ k ∈ Finset.univ.filter (fun k => 0 < μ k), (μ k) ^ 2 =
        ∑ k ∈ Finset.univ, g (μ k)
      rw [Finset.sum_filter]
    have hrhs : ∑ k ∈ Finset.univ.filter (fun k => μ k < 0), (μ k) ^ 2 =
        (Multiset.map g (Multiset.map (fun k => -μ k) Finset.univ.val)).sum := by
      rw [Multiset.map_map]
      change ∑ k ∈ Finset.univ.filter (fun k => μ k < 0), (μ k) ^ 2 =
        ∑ k ∈ Finset.univ, g (-μ k)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [g]
      by_cases h : μ k < 0
      · have h' : 0 < -μ k := neg_pos.mpr h
        simp [h, h']
      · have h' : ¬ 0 < -μ k := fun hc => h (neg_pos.mp hc)
        simp [h, h']
    rw [hlhs, hrhs, hmult]
  have hsplit : ∑ k, (μ k) ^ 2 =
      (∑ k ∈ Finset.univ.filter (fun k => 0 < μ k), (μ k) ^ 2) +
      (∑ k ∈ Finset.univ.filter (fun k => μ k < 0), (μ k) ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (μ k) 0 with h | h | h
    · have h1 : ¬ 0 < μ k := by linarith
      simp [h, h1]
    · simp [h]
    · have h1 : ¬ μ k < 0 := by linarith
      simp [h, h1]
  linarith

/-- Quadratic form of `M` on an eigenvector `b_k` of `bipSym M`:
`2 * ∑ i, ∑ j, M i j * b_k(inl i) * b_k(inr j) = μ_k`. -/
lemma bipSym_eigenvector_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n ⊕ Fin n) :
    2 * ∑ i, ∑ j, M i j *
      ((bipSym_isHermitian M).eigenvectorBasis k (Sum.inl i)) *
      ((bipSym_isHermitian M).eigenvectorBasis k (Sum.inr j)) =
      (bipSym_isHermitian M).eigenvalues k := by
  let hA := bipSym_isHermitian M
  let v : Fin n ⊕ Fin n → ℝ := ⇑(hA.eigenvectorBasis k)
  have hmul : bipSym M *ᵥ v = hA.eigenvalues k • v := hA.mulVec_eigenvectorBasis k
  have hdot : ∑ x, v x * (bipSym M *ᵥ v) x = hA.eigenvalues k := by
    have hnorm : ∑ x, (v x) ^ 2 = 1 := by
      have h1 := hA.eigenvectorBasis.orthonormal.1 k
      have hsq : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    calc ∑ x, v x * (bipSym M *ᵥ v) x
        = ∑ x, v x * (hA.eigenvalues k * v x) := by
          refine Finset.sum_congr rfl fun x _ => by rw [hmul, Pi.smul_apply, smul_eq_mul]
      _ = hA.eigenvalues k * ∑ x, (v x) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = hA.eigenvalues k := by rw [hnorm, mul_one]
  rw [← hdot]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, bipSym,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.transpose_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  have h1 : ∑ i, v (Sum.inl i) * ∑ j, M i j * v (Sum.inr j) =
      ∑ i, ∑ j, M i j * v (Sum.inl i) * v (Sum.inr j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, v (Sum.inr j) * ∑ i, M i j * v (Sum.inl i) =
      ∑ i, ∑ j, M i j * v (Sum.inl i) * v (Sum.inr j) := by
    calc ∑ j, v (Sum.inr j) * ∑ i, M i j * v (Sum.inl i)
        = ∑ j, ∑ i, M i j * v (Sum.inl i) * v (Sum.inr j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∑ j, M i j * v (Sum.inl i) * v (Sum.inr j) := Finset.sum_comm
  rw [h1, h2]
  change 2 * (∑ i, ∑ j, M i j * v (Sum.inl i) * v (Sum.inr j)) =
    (∑ i, ∑ j, M i j * v (Sum.inl i) * v (Sum.inr j)) +
    (∑ i, ∑ j, M i j * v (Sum.inl i) * v (Sum.inr j))
  ring

/-- Maximum eigenvalue is bounded above by the maximum degree `Δ`. -/
lemma eigenvalue_le_max_deg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ i j, 0 ≤ M i j) (Δ : ℝ)
    (hrow : ∀ i, ∑ j, M i j ≤ Δ) (hcol : ∀ j, ∑ i, M i j ≤ Δ)
    (k : Fin n ⊕ Fin n) :
    (bipSym_isHermitian M).eigenvalues k ≤ Δ := by
  let hA := bipSym_isHermitian M
  let v : Fin n ⊕ Fin n → ℝ := ⇑(hA.eigenvectorBasis k)
  have hne : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    have hsq : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, hemp] at hsq
    simp at hsq
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x => |v x|) hne
  have hvpos : 0 < |v x₀| := by
    by_contra hle
    push Not at hle
    have hall : ∀ x, v x = 0 := fun x => abs_eq_zero.mp (le_antisymm ((hx₀ x (Finset.mem_univ _)).trans hle) (abs_nonneg _))
    have hnorm := hA.eigenvectorBasis.orthonormal.1 k
    have hsq : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have : ∑ x, ‖hA.eigenvectorBasis k x‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp [show hA.eigenvectorBasis k x = 0 from hall x]
    linarith
  have hAnonneg : ∀ x y, 0 ≤ bipSym M x y := by
    intro x y; cases x <;> cases y <;> simp [bipSym, Matrix.fromBlocks, hnonneg]
  have hdeg : ∑ y, bipSym M x₀ y ≤ Δ := by
    cases x₀ with
    | inl i =>
      simp only [Fintype.sum_sum_type, bipSym, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Finset.sum_const_zero, zero_add]
      exact hrow i
    | inr j =>
      simp only [Fintype.sum_sum_type, bipSym, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, Matrix.zero_apply, Finset.sum_const_zero, add_zero]
      exact hcol j
  have hmul : (bipSym M *ᵥ v) x₀ = hA.eigenvalues k * v x₀ := by
    have h := congr_fun (hA.mulVec_eigenvectorBasis k) x₀
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have habs : hA.eigenvalues k * |v x₀| ≤ Δ * |v x₀| := by
    calc hA.eigenvalues k * |v x₀|
        ≤ |hA.eigenvalues k| * |v x₀| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |hA.eigenvalues k * v x₀| := (abs_mul _ _).symm
      _ = |(bipSym M *ᵥ v) x₀| := by rw [hmul]
      _ = |∑ y, bipSym M x₀ y * v y| := rfl
      _ ≤ ∑ y, |bipSym M x₀ y * v y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, bipSym M x₀ y * |v y| := by
          refine Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (hAnonneg x₀ y)]
      _ ≤ ∑ y, bipSym M x₀ y * |v x₀| :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx₀ y (Finset.mem_univ _)) (hAnonneg x₀ y)
      _ = (∑ y, bipSym M x₀ y) * |v x₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ Δ * |v x₀| := mul_le_mul_of_nonneg_right hdeg (abs_nonneg _)
  exact le_of_mul_le_mul_right habs hvpos

/-- Rayleigh quotient bound on `1`: there exists an eigenvalue `μ k ≥ d`. -/
lemma exists_eigenvalue_ge_avg_deg {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ k : Fin n ⊕ Fin n, (∑ i, ∑ j, M i j) / (n : ℝ) ≤ (bipSym_isHermitian M).eigenvalues k := by
  let hA := bipSym_isHermitian M
  let μ := hA.eigenvalues
  let oneVec : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hne : (Finset.univ : Finset (Fin n ⊕ Fin n)).Nonempty :=
    ⟨Sum.inl ⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ μ hne
  refine ⟨k₀, ?_⟩
  -- Expand ⟨1, A 1⟩ in the eigenvector basis
  have hnorm_one : ∑ k, (∑ x, hA.eigenvectorBasis k x) ^ 2 = 2 * (n : ℝ) := by
    have hparseval := hA.eigenvectorBasis.sum_sq_inner_right oneVec
    have hnorm : ‖oneVec‖ ^ 2 = 2 * (n : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [oneVec]; ring
    rw [hnorm] at hparseval
    have hinner : ∀ k, ⟪hA.eigenvectorBasis k, oneVec⟫ = ∑ x, hA.eigenvectorBasis k x := by
      intro k
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, oneVec]
    simpa [hinner, Real.norm_eq_abs, sq_abs] using hparseval
  have hquad : ∑ k, μ k * (∑ x, hA.eigenvectorBasis k x) ^ 2 = 2 * ∑ i, ∑ j, M i j := by
    have hAeq : ∀ x y, bipSym M x y =
        ∑ k, μ k * hA.eigenvectorBasis k x * hA.eigenvectorBasis k y := by
      intro x y
      have hs := hA.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      have hxy := congr_fun (congr_fun hs x) y
      rw [Matrix.mul_apply] at hxy
      rw [hxy]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_apply, RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq,
        hA.eigenvectorUnitary_apply]
      dsimp [μ]; ring
    have hsumA : ∑ x, ∑ y, bipSym M x y = 2 * ∑ i, ∑ j, M i j := by
      simp only [Fintype.sum_sum_type, bipSym, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.transpose_apply, Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_comm (f := fun j i => M i j)]
      ring
    rw [← hsumA]
    simp_rw [hAeq]
    calc ∑ k, μ k * (∑ x, hA.eigenvectorBasis k x) ^ 2
        = ∑ k, ∑ x, ∑ y, μ k * hA.eigenvectorBasis k x * hA.eigenvectorBasis k y := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x, ∑ k, ∑ y, μ k * hA.eigenvectorBasis k x * hA.eigenvectorBasis k y :=
          Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ k, μ k * hA.eigenvectorBasis k x * hA.eigenvectorBasis k y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have hle : 2 * ∑ i, ∑ j, M i j ≤ μ k₀ * (2 * (n : ℝ)) := by
    rw [← hquad, ← hnorm_one, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hk₀ k (Finset.mem_univ _)) (sq_nonneg _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  linarith

/-- Cubic-vs-quadratic Cauchy-Schwarz inequality:
`(∑_{i ∈ S} f i ^ 2) ^ 3 ≤ S.card * (∑_{i ∈ S} f i ^ 3) ^ 2` for `f ≥ 0`. -/
private lemma sum_sq_cube_le_card_mul_sum_cube_sq {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, (f i) ^ 2) ^ 3 ≤ (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 3) ^ 2 := by
  have hcs1 : (∑ i ∈ S, (f i) ^ 2) ^ 2 ≤ (∑ i ∈ S, (f i) ^ 3) * (∑ i ∈ S, f i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => f i * Real.sqrt (f i)) (fun i => Real.sqrt (f i))
    have hlhs : ∑ i ∈ S, (f i * Real.sqrt (f i)) * Real.sqrt (f i) = ∑ i ∈ S, (f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, Real.mul_self_sqrt (hf i hi), sq]
    have hr1 : ∑ i ∈ S, (f i * Real.sqrt (f i)) ^ 2 = ∑ i ∈ S, (f i) ^ 3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hf i hi)]; ring
    have hr2 : ∑ i ∈ S, (Real.sqrt (f i)) ^ 2 = ∑ i ∈ S, f i := by
      refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
    rwa [hlhs, hr1, hr2] at h
  have hcs2 : (∑ i ∈ S, f i) ^ 2 ≤ (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
    simpa using h
  have hsum2_nonneg : 0 ≤ ∑ i ∈ S, (f i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum3_nonneg : 0 ≤ ∑ i ∈ S, (f i) ^ 3 := Finset.sum_nonneg fun i hi => pow_nonneg (hf i hi) 3
  rcases eq_or_lt_of_le hsum2_nonneg with h0 | hpos
  · rw [← h0, zero_pow (by norm_num)]; positivity
  · have h4 : (∑ i ∈ S, (f i) ^ 2) ^ 4 ≤
        (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 3) ^ 2 * (∑ i ∈ S, (f i) ^ 2) := by
      calc (∑ i ∈ S, (f i) ^ 2) ^ 4
          = ((∑ i ∈ S, (f i) ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ i ∈ S, (f i) ^ 3) * (∑ i ∈ S, f i)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ = (∑ i ∈ S, (f i) ^ 3) ^ 2 * (∑ i ∈ S, f i) ^ 2 := by ring
        _ ≤ (∑ i ∈ S, (f i) ^ 3) ^ 2 * ((S.card : ℝ) * (∑ i ∈ S, (f i) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ = (S.card : ℝ) * (∑ i ∈ S, (f i) ^ 3) ^ 2 * (∑ i ∈ S, (f i) ^ 2) := by ring
    have h4' : (∑ i ∈ S, (f i) ^ 2) ^ 3 * (∑ i ∈ S, (f i) ^ 2) ≤
        ((S.card : ℝ) * (∑ i ∈ S, (f i) ^ 3) ^ 2) * (∑ i ∈ S, (f i) ^ 2) := by
      simpa [pow_succ] using h4
    exact le_of_mul_le_mul_right h4' hpos

/-- **Lemma 3.3 (Sudakov–Tomon)**: If `M ∈ {0, 1}^{n × n}` has `rank M ≤ r`, average degree
`0 < d ≤ n / 2`, and max row/col degree `Δ ≤ 1.1 * d`, then there exist unit-ball vectors
`u, v` witnessing PSD discrepancy `≥ d^{1/2} n^{3/2} / (12 √r)`. -/
theorem near_regular_pdisc_lower {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (M : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrank : M.rank ≤ r)
    (hd_pos : 0 < (∑ i, ∑ j, M i j) / (n : ℝ))
    (hd_le : (∑ i, ∑ j, M i j) / (n : ℝ) ≤ (n : ℝ) / 2)
    (Δ : ℝ) (hΔ_row : ∀ i, ∑ j, M i j ≤ Δ) (hΔ_col : ∀ j, ∑ i, M i j ≤ Δ)
    (hΔ_le : Δ ≤ (11 / 10 : ℝ) * ((∑ i, ∑ j, M i j) / (n : ℝ))) :
    ∃ (u v : Fin n → Fin (Fintype.card (Fin n ⊕ Fin n)) → ℝ),
      (∀ i, ∑ k, (u i k) ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, (v j k) ^ 2 ≤ 1) ∧
      ∑ i, ∑ j, (M i j - density M) * (∑ k, u i k * v j k) ≥
        Real.sqrt ((∑ i, ∑ j, M i j) / (n : ℝ)) * ((n : ℝ) * Real.sqrt n) /
          (12 * Real.sqrt r) := by
  let hA := bipSym_isHermitian M
  let μ := hA.eigenvalues
  let d : ℝ := (∑ i, ∑ j, M i j) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_nonneg : ∀ i j, 0 ≤ M i j := fun i j => by rcases h01 i j with h | h <;> linarith
  have hΔ_pos : 0 < Δ := by
    have hsum_pos : 0 < ∑ i, ∑ j, M i j := (div_pos_iff_of_pos_right hn_pos).mp hd_pos
    have hrow_sum : ∑ i, ∑ j, M i j ≤ (n : ℝ) * Δ := by
      calc ∑ i, ∑ j, M i j ≤ ∑ _i : Fin n, Δ := Finset.sum_le_sum fun i _ => hΔ_row i
        _ = (n : ℝ) * Δ := by simp
    nlinarith
  let e : Fin (Fintype.card (Fin n ⊕ Fin n)) ≃ Fin n ⊕ Fin n :=
    (Fintype.equivFin (Fin n ⊕ Fin n)).symm
  let u : Fin n → Fin (Fintype.card (Fin n ⊕ Fin n)) → ℝ := fun i idx =>
    let k := e idx
    if 0 < μ k then (μ k / Real.sqrt Δ) * hA.eigenvectorBasis k (Sum.inl i) else 0
  let v : Fin n → Fin (Fintype.card (Fin n ⊕ Fin n)) → ℝ := fun j idx =>
    let k := e idx
    if 0 < μ k then (μ k / Real.sqrt Δ) * hA.eigenvectorBasis k (Sum.inr j) else 0
  refine ⟨u, v, ?_, ?_, ?_⟩
  · -- Unit-ball for u
    intro i
    have hsum : ∑ idx, (u i idx) ^ 2 =
        ∑ k, if 0 < μ k then (μ k) ^ 2 / Δ * (hA.eigenvectorBasis k (Sum.inl i)) ^ 2 else 0 := by
      rw [Equiv.sum_comp e (fun k =>
        (if 0 < μ k then (μ k / Real.sqrt Δ) * hA.eigenvectorBasis k (Sum.inl i) else 0) ^ 2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [mul_pow, div_pow, Real.sq_sqrt hΔ_pos.le]
      · simp
    rw [hsum]
    calc ∑ k, (if 0 < μ k then (μ k) ^ 2 / Δ * (hA.eigenvectorBasis k (Sum.inl i)) ^ 2 else 0)
        ≤ ∑ k, (μ k) ^ 2 / Δ * (hA.eigenvectorBasis k (Sum.inl i)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_rfl
          · positivity
      _ = Δ⁻¹ * ∑ k, (μ k) ^ 2 * (hA.eigenvectorBasis k (Sum.inl i)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = Δ⁻¹ * ∑ y, bipSym M (Sum.inl i) y := by rw [bipSym_sq_diag M h01 (Sum.inl i)]
      _ = Δ⁻¹ * ∑ j, M i j := by
          simp [Fintype.sum_sum_type, bipSym, Matrix.fromBlocks]
      _ ≤ Δ⁻¹ * Δ := mul_le_mul_of_nonneg_left (hΔ_row i) (inv_nonneg.mpr hΔ_pos.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hΔ_pos)
  · -- Unit-ball for v
    intro j
    have hsum : ∑ idx, (v j idx) ^ 2 =
        ∑ k, if 0 < μ k then (μ k) ^ 2 / Δ * (hA.eigenvectorBasis k (Sum.inr j)) ^ 2 else 0 := by
      rw [Equiv.sum_comp e (fun k =>
        (if 0 < μ k then (μ k / Real.sqrt Δ) * hA.eigenvectorBasis k (Sum.inr j) else 0) ^ 2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [mul_pow, div_pow, Real.sq_sqrt hΔ_pos.le]
      · simp
    rw [hsum]
    calc ∑ k, (if 0 < μ k then (μ k) ^ 2 / Δ * (hA.eigenvectorBasis k (Sum.inr j)) ^ 2 else 0)
        ≤ ∑ k, (μ k) ^ 2 / Δ * (hA.eigenvectorBasis k (Sum.inr j)) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_rfl
          · positivity
      _ = Δ⁻¹ * ∑ k, (μ k) ^ 2 * (hA.eigenvectorBasis k (Sum.inr j)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = Δ⁻¹ * ∑ y, bipSym M (Sum.inr j) y := by rw [bipSym_sq_diag M h01 (Sum.inr j)]
      _ = Δ⁻¹ * ∑ i, M i j := by
          simp [Fintype.sum_sum_type, bipSym, Matrix.fromBlocks]
      _ ≤ Δ⁻¹ * Δ := mul_le_mul_of_nonneg_left (hΔ_col j) (inv_nonneg.mpr hΔ_pos.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hΔ_pos)
  · -- Lower bound on ∑ i, ∑ j, (M i j - p) * ⟨u i, v j⟩
    let P : Finset (Fin n ⊕ Fin n) := Finset.univ.filter (fun k => 0 < μ k)
    have hinner_eq : ∀ i j, ∑ idx, u i idx * v j idx =
        Δ⁻¹ * ∑ k ∈ P, (μ k) ^ 2 *
          hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j) := by
      intro i j
      rw [Equiv.sum_comp e (fun k =>
        (if 0 < μ k then (μ k / Real.sqrt Δ) * hA.eigenvectorBasis k (Sum.inl i) else 0) *
        (if 0 < μ k then (μ k / Real.sqrt Δ) * hA.eigenvectorBasis k (Sum.inr j) else 0))]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hΔ_pos), ne_of_gt hΔ_pos]
        rw [hsq]; ring
      · simp
    -- Term A: ∑ i, ∑ j, M i j * ⟨u i, v j⟩ = (2 Δ)⁻¹ * ∑_{k ∈ P} μ_k^3
    have hM_term : ∑ i, ∑ j, M i j * (∑ idx, u i idx * v j idx) =
        (2 * Δ)⁻¹ * ∑ k ∈ P, (μ k) ^ 3 := by
      simp_rw [hinner_eq]
      have h1 : ∑ i, ∑ j, M i j * (Δ⁻¹ * ∑ k ∈ P, (μ k) ^ 2 *
            hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j)) =
          Δ⁻¹ * ∑ i, ∑ j, ∑ k ∈ P, (μ k) ^ 2 *
            (M i j * hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, mul_comm (M i j) Δ⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ i, ∑ j, ∑ k ∈ P, (μ k) ^ 2 *
            (M i j * hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j)) =
          ∑ k ∈ P, (μ k) ^ 2 *
            (∑ i, ∑ j, M i j * hA.eigenvectorBasis k (Sum.inl i) *
              hA.eigenvectorBasis k (Sum.inr j)) := by
        have hswap : ∀ i, ∑ j, ∑ k ∈ P, (μ k) ^ 2 *
            (M i j * hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j)) =
            ∑ k ∈ P, ∑ j, (μ k) ^ 2 *
            (M i j * hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j)) :=
          fun i => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hq := bipSym_eigenvector_quad M k
      have hq' : ∑ i, ∑ j, M i j * hA.eigenvectorBasis k (Sum.inl i) *
          hA.eigenvectorBasis k (Sum.inr j) = μ k / 2 := by linarith
      rw [hq']; field_simp [ne_of_gt hΔ_pos]
    -- Pick k_max achieving max of μ on P
    obtain ⟨k_ray, hk_ray⟩ := exists_eigenvalue_ge_avg_deg hn M
    have hP_ne : P.Nonempty := ⟨k_ray, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image P μ hP_ne
    have hμ₀_ge_d : d ≤ μ k₀ := hk_ray.trans (hk₀_max k_ray (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
    have hμ₀_le_Δ : μ k₀ ≤ Δ := eigenvalue_le_max_deg M hM_nonneg Δ hΔ_row hΔ_col k₀
    have hμ₀_pos : 0 < μ k₀ := by linarith
    -- Term B: p * ∑ i, ∑ j, ⟨u i, v j⟩ ≤ (2 Δ)⁻¹ * d * (μ k₀)^2
    have hden_eq : density M = d / (n : ℝ) := by
      unfold density
      have hne0 : n * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hn) (Nat.ne_of_gt hn)
      simp only [Fintype.card_fin, hne0, ↓reduceIte]
      dsimp [d]; rw [div_div]
    have hJ_term : density M * ∑ i, ∑ j, (∑ idx, u i idx * v j idx) ≤
        (2 * Δ)⁻¹ * d * (μ k₀) ^ 2 := by
      have hJ_sum : ∑ i, ∑ j, (∑ idx, u i idx * v j idx) =
          Δ⁻¹ * ∑ k ∈ P, (μ k) ^ 2 *
            (∑ i, hA.eigenvectorBasis k (Sum.inl i)) * (∑ j, hA.eigenvectorBasis k (Sum.inr j)) := by
        simp_rw [hinner_eq, ← Finset.mul_sum]
        congr 1
        have h1 : ∀ i, ∑ j, ∑ k ∈ P, (μ k) ^ 2 *
            hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j) =
            ∑ k ∈ P, ∑ j, (μ k) ^ 2 *
            hA.eigenvectorBasis k (Sum.inl i) * hA.eigenvectorBasis k (Sum.inr j) :=
          fun i => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      -- Bessel inequality on 1 ∈ ℝ^{2n}: ∑_{k ∈ P} (a_k + b_k)^2 ≤ 2n
      have hbessel : ∑ k ∈ P,
          ((∑ i, hA.eigenvectorBasis k (Sum.inl i)) + (∑ j, hA.eigenvectorBasis k (Sum.inr j))) ^ 2 ≤
          2 * (n : ℝ) := by
        let oneVec : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
        have hparseval := hA.eigenvectorBasis.sum_sq_inner_right oneVec
        have hnorm : ‖oneVec‖ ^ 2 = 2 * (n : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [oneVec]; ring
        rw [hnorm] at hparseval
        have hinner : ∀ k, ⟪hA.eigenvectorBasis k, oneVec⟫ =
            (∑ i, hA.eigenvectorBasis k (Sum.inl i)) + (∑ j, hA.eigenvectorBasis k (Sum.inr j)) := by
          intro k
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, oneVec, Fintype.sum_sum_type]
        have hfull : ∑ k : Fin n ⊕ Fin n,
            ((∑ i, hA.eigenvectorBasis k (Sum.inl i)) + (∑ j, hA.eigenvectorBasis k (Sum.inr j))) ^ 2 =
            2 * (n : ℝ) := by
          simpa [hinner, Real.norm_eq_abs, sq_abs] using hparseval
        rw [← hfull]
        exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
      have hterm_le : ∑ k ∈ P, (μ k) ^ 2 *
          (∑ i, hA.eigenvectorBasis k (Sum.inl i)) * (∑ j, hA.eigenvectorBasis k (Sum.inr j)) ≤
          (n : ℝ) / 2 * (μ k₀) ^ 2 := by
        calc ∑ k ∈ P, (μ k) ^ 2 *
              (∑ i, hA.eigenvectorBasis k (Sum.inl i)) * (∑ j, hA.eigenvectorBasis k (Sum.inr j))
            ≤ ∑ k ∈ P, (μ k) ^ 2 *
              (((∑ i, hA.eigenvectorBasis k (Sum.inl i)) +
                (∑ j, hA.eigenvectorBasis k (Sum.inr j))) ^ 2 / 4) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hab : (∑ i, hA.eigenvectorBasis k (Sum.inl i)) *
                  (∑ j, hA.eigenvectorBasis k (Sum.inr j)) ≤
                  ((∑ i, hA.eigenvectorBasis k (Sum.inl i)) +
                   (∑ j, hA.eigenvectorBasis k (Sum.inr j))) ^ 2 / 4 := by
                nlinarith [sq_nonneg ((∑ i, hA.eigenvectorBasis k (Sum.inl i)) -
                  (∑ j, hA.eigenvectorBasis k (Sum.inr j)))]
              have hsq : 0 ≤ (μ k) ^ 2 := sq_nonneg _
              nlinarith
          _ ≤ ∑ k ∈ P, (μ k₀) ^ 2 *
              (((∑ i, hA.eigenvectorBasis k (Sum.inl i)) +
                (∑ j, hA.eigenvectorBasis k (Sum.inr j))) ^ 2 / 4) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_pos : 0 < μ k := (Finset.mem_filter.mp hk).2
              have hk_le : μ k ≤ μ k₀ := hk₀_max k hk
              have hsq_le : (μ k) ^ 2 ≤ (μ k₀) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hsq_le (by positivity)
          _ = ((μ k₀) ^ 2 / 4) * ∑ k ∈ P,
              ((∑ i, hA.eigenvectorBasis k (Sum.inl i)) +
               (∑ j, hA.eigenvectorBasis k (Sum.inr j))) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ((μ k₀) ^ 2 / 4) * (2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hbessel (by positivity)
          _ = (n : ℝ) / 2 * (μ k₀) ^ 2 := by ring
      rw [hJ_sum, hden_eq]
      have hd_nonneg : 0 ≤ d := hd_pos.le
      calc (d / (n : ℝ)) * (Δ⁻¹ * ∑ k ∈ P, (μ k) ^ 2 *
              (∑ i, hA.eigenvectorBasis k (Sum.inl i)) * (∑ j, hA.eigenvectorBasis k (Sum.inr j)))
          ≤ (d / (n : ℝ)) * (Δ⁻¹ * ((n : ℝ) / 2 * (μ k₀) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hterm_le (inv_nonneg.mpr hΔ_pos.le))
              (div_nonneg hd_nonneg hn_pos.le)
        _ = (2 * Δ)⁻¹ * d * (μ k₀) ^ 2 := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hΔ_pos]
    -- Combine Term A and Term B
    have hdiff : ∑ i, ∑ j, (M i j - density M) * (∑ idx, u i idx * v j idx) =
        (∑ i, ∑ j, M i j * (∑ idx, u i idx * v j idx)) -
        density M * ∑ i, ∑ j, (∑ idx, u i idx * v j idx) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hdiff]
    let P' : Finset (Fin n ⊕ Fin n) := P.erase k₀
    have hsum_cube_split : ∑ k ∈ P, (μ k) ^ 3 = (μ k₀) ^ 3 + ∑ k ∈ P', (μ k) ^ 3 :=
      (Finset.add_sum_erase P (fun k => (μ k) ^ 3) hk₀_mem).symm
    have hsum_sq_split : ∑ k ∈ P, (μ k) ^ 2 = (μ k₀) ^ 2 + ∑ k ∈ P', (μ k) ^ 2 :=
      (Finset.add_sum_erase P (fun k => (μ k) ^ 2) hk₀_mem).symm
    have hsum_sq_total : ∑ k ∈ P, (μ k) ^ 2 = d * (n : ℝ) := by
      rw [sum_pos_eigenvalues_sq M h01]
      dsimp [d]; field_simp [ne_of_gt hn_pos]
    have hμ₀_sq_le : (μ k₀) ^ 2 ≤ (121 / 200 : ℝ) * (d * (n : ℝ)) := by
      have h1 : (μ k₀) ^ 2 ≤ ((11 / 10 : ℝ) * d) ^ 2 := by
        have hle : μ k₀ ≤ (11 / 10 : ℝ) * d := hμ₀_le_Δ.trans hΔ_le
        nlinarith
      nlinarith
    have hS_ge : ∑ k ∈ P', (μ k) ^ 2 ≥ (1 / 3 : ℝ) * (d * (n : ℝ)) := by
      have hdn_nonneg : 0 ≤ d * (n : ℝ) := by positivity
      linarith only [hsum_sq_split, hsum_sq_total, hμ₀_sq_le, hdn_nonneg]
    have hP'_card : (P'.card : ℝ) ≤ (r : ℝ) := by
      have h1 : P'.card ≤ P.card := Finset.card_erase_le
      have h2 : P.card ≤ M.rank := card_pos_eigenvalues_le_rank M
      exact_mod_cast h1.trans (h2.trans hrank)
    have hcs := sum_sq_cube_le_card_mul_sum_cube_sq P' μ (fun k hk =>
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2.le)
    have hS_nonneg : 0 ≤ ∑ k ∈ P', (μ k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hC_nonneg : 0 ≤ ∑ k ∈ P', (μ k) ^ 3 := Finset.sum_nonneg fun k hk =>
      pow_nonneg (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2.le 3
    have hcube_sq : ((1 / 3 : ℝ) * (d * (n : ℝ))) ^ 3 ≤ (r : ℝ) * (∑ k ∈ P', (μ k) ^ 3) ^ 2 := by
      calc ((1 / 3 : ℝ) * (d * (n : ℝ))) ^ 3
          ≤ (∑ k ∈ P', (μ k) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hS_ge 3
        _ ≤ (P'.card : ℝ) * (∑ k ∈ P', (μ k) ^ 3) ^ 2 := hcs
        _ ≤ (r : ℝ) * (∑ k ∈ P', (μ k) ^ 3) ^ 2 := mul_le_mul_of_nonneg_right hP'_card (sq_nonneg _)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hcube_lower : ∑ k ∈ P', (μ k) ^ 3 ≥
        (d * Real.sqrt d * ((n : ℝ) * Real.sqrt n)) / (3 * Real.sqrt 3 * Real.sqrt r) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have hsq_lhs : (d * Real.sqrt d * ((n : ℝ) * Real.sqrt n)) ^ 2 = (d * (n : ℝ)) ^ 3 := by
        have hd_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
        have hn_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
        calc (d * Real.sqrt d * ((n : ℝ) * Real.sqrt n)) ^ 2
            = d ^ 2 * Real.sqrt d ^ 2 * ((n : ℝ) ^ 2 * Real.sqrt n ^ 2) := by ring
          _ = d ^ 2 * d * ((n : ℝ) ^ 2 * n) := by rw [hd_sq, hn_sq]
          _ = (d * (n : ℝ)) ^ 3 := by ring
      have hsq_rhs : (∑ k ∈ P', (μ k) ^ 3 * (3 * Real.sqrt 3 * Real.sqrt r)) ^ 2 =
          27 * (r : ℝ) * (∑ k ∈ P', (μ k) ^ 3) ^ 2 := by
        rw [← Finset.sum_mul, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hr_pos.le]
        ring
      have hsq_ineq : (d * Real.sqrt d * ((n : ℝ) * Real.sqrt n)) ^ 2 ≤
          ((∑ k ∈ P', (μ k) ^ 3) * (3 * Real.sqrt 3 * Real.sqrt r)) ^ 2 := by
        rw [hsq_lhs]
        have hrhs : ((∑ k ∈ P', (μ k) ^ 3) * (3 * Real.sqrt 3 * Real.sqrt r)) ^ 2 =
            27 * ((r : ℝ) * (∑ k ∈ P', (μ k) ^ 3) ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hr_pos.le]
          ring
        rw [hrhs]
        have : (d * (n : ℝ)) ^ 3 = 27 * ((1 / 3 : ℝ) * (d * (n : ℝ))) ^ 3 := by ring
        linarith
      have hpos_lhs : 0 ≤ d * Real.sqrt d * ((n : ℝ) * Real.sqrt n) := by positivity
      have hpos_rhs : 0 ≤ (∑ k ∈ P', (μ k) ^ 3) * (3 * Real.sqrt 3 * Real.sqrt r) := by positivity
      nlinarith only [hsq_ineq, hpos_lhs, hpos_rhs]
    have hμ₀_cubed : 0 ≤ (μ k₀) ^ 3 - d * (μ k₀) ^ 2 := by
      have hfac : (μ k₀) ^ 3 - d * (μ k₀) ^ 2 = (μ k₀) ^ 2 * (μ k₀ - d) := by ring
      rw [hfac]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hμ₀_ge_d)
    have hmain : (2 * Δ)⁻¹ * ∑ k ∈ P', (μ k) ^ 3 ≤
        (∑ i, ∑ j, M i j * (∑ idx, u i idx * v j idx)) -
        density M * ∑ i, ∑ j, (∑ idx, u i idx * v j idx) := by
      rw [hM_term, hsum_cube_split]
      have hsplit3 : (2 * Δ)⁻¹ * ((μ k₀) ^ 3 + ∑ k ∈ P', (μ k) ^ 3) - (2 * Δ)⁻¹ * d * (μ k₀) ^ 2 =
          (2 * Δ)⁻¹ * ((μ k₀) ^ 3 - d * (μ k₀) ^ 2) + (2 * Δ)⁻¹ * ∑ k ∈ P', (μ k) ^ 3 := by ring
      have hpos1 : 0 ≤ (2 * Δ)⁻¹ * ((μ k₀) ^ 3 - d * (μ k₀) ^ 2) := by positivity
      linarith only [hJ_term, hsplit3, hpos1]
    have hconst : (11 / 5 : ℝ) * (3 * Real.sqrt 3) ≤ 12 := by
      have h3 : Real.sqrt 3 ≤ 18 / 10 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hfinal : Real.sqrt d * ((n : ℝ) * Real.sqrt n) / (12 * Real.sqrt r) ≤
        (2 * Δ)⁻¹ * ∑ k ∈ P', (μ k) ^ 3 := by
      have h1 : (2 * Δ)⁻¹ * ((d * Real.sqrt d * ((n : ℝ) * Real.sqrt n)) /
            (3 * Real.sqrt 3 * Real.sqrt r)) ≤
          (2 * Δ)⁻¹ * ∑ k ∈ P', (μ k) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube_lower (by positivity)
      have h2 : Real.sqrt d * ((n : ℝ) * Real.sqrt n) / (12 * Real.sqrt r) ≤
          (2 * Δ)⁻¹ * ((d * Real.sqrt d * ((n : ℝ) * Real.sqrt n)) /
            (3 * Real.sqrt 3 * Real.sqrt r)) := by
        rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2Δ : 2 * Δ ≤ (11 / 5 : ℝ) * d := by linarith
        have hden : 2 * Δ * (3 * Real.sqrt 3 * Real.sqrt r) ≤ 12 * Real.sqrt r * d := by
          calc 2 * Δ * (3 * Real.sqrt 3 * Real.sqrt r)
              ≤ ((11 / 5 : ℝ) * d) * (3 * Real.sqrt 3 * Real.sqrt r) :=
                mul_le_mul_of_nonneg_right h2Δ (by positivity)
            _ = ((11 / 5 : ℝ) * (3 * Real.sqrt 3)) * (Real.sqrt r * d) := by ring
            _ ≤ 12 * (Real.sqrt r * d) := mul_le_mul_of_nonneg_right hconst (by positivity)
            _ = 12 * Real.sqrt r * d := by ring
        have hnum : 0 ≤ Real.sqrt d * ((n : ℝ) * Real.sqrt n) := by positivity
        nlinarith
      exact h2.trans h1
    exact hfinal.trans hmain

/-- **Lemma 3.4 (Sudakov–Tomon)**: General `{0, 1}`-matrix `M ∈ {0, 1}^{n × n}` of rank `≤ r`
and average degree `0 < d ≤ n / 2` satisfies
`discNeg M ≥ (1 / 120000) * min (d * n) (d^{1/2} * n^{3/2} / (13 * √r))`. -/
theorem general_discNeg_lower {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (M : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrank : M.rank ≤ r)
    (hd_pos : 0 < (∑ i, ∑ j, M i j) / (n : ℝ))
    (hd_le : (∑ i, ∑ j, M i j) / (n : ℝ) ≤ (n : ℝ) / 2) :
    discNeg M ≥ (1 / 120000 : ℝ) *
      min (((∑ i, ∑ j, M i j) / (n : ℝ)) * (n : ℝ))
          (Real.sqrt ((∑ i, ∑ j, M i j) / (n : ℝ)) * ((n : ℝ) * Real.sqrt n) /
            (13 * Real.sqrt r)) := by
  let d : ℝ := (∑ i, ∑ j, M i j) / (n : ℝ)
  let D : ℝ := min (d * (n : ℝ)) (Real.sqrt d * ((n : ℝ) * Real.sqrt n) / (13 * Real.sqrt r))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hD_pos : 0 < D := lt_min (by positivity) (by positivity)
  have hD_le_dn : D ≤ d * (n : ℝ) := min_le_left _ _
  have hD_le_spec : D ≤ Real.sqrt d * ((n : ℝ) * Real.sqrt n) / (13 * Real.sqrt r) := min_le_right _ _
  have hM_nonneg : ∀ i j, 0 ≤ M i j := fun i j => by rcases h01 i j with h | h <;> linarith
  have hden_eq : density M = d / (n : ℝ) := by
    unfold density
    have hne0 : n * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hn) (Nat.ne_of_gt hn)
    simp only [Fintype.card_fin, hne0, ↓reduceIte]
    dsimp [d]; rw [div_div]
  let Ur : Finset (Fin n) := Finset.univ.filter (fun i => (101 / 100 : ℝ) * d ≤ ∑ j, M i j)
  let Uc : Finset (Fin n) := Finset.univ.filter (fun j => (101 / 100 : ℝ) * d ≤ ∑ i, M i j)
  let tr : ℝ := ∑ i ∈ Ur, ∑ j, M i j
  let tc : ℝ := ∑ j ∈ Uc, ∑ i, M i j
  -- Lower bound disc(Ur, univ) ≥ (1 / 200) * tr and disc(univ, Uc) ≥ (1 / 200) * tc
  have hdisc_Ur : disc M Ur Finset.univ ≥ (1 / 200 : ℝ) * tr := by
    unfold disc
    have hrow : ∀ i ∈ Ur, ∑ j : Fin n, (M i j - density M) ≥ (1 / 200 : ℝ) * ∑ j, M i j := by
      intro i hi
      have hdeg : (101 / 100 : ℝ) * d ≤ ∑ j, M i j := (Finset.mem_filter.mp hi).2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hden_eq, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
      linarith
    calc ∑ i ∈ Ur, ∑ j : Fin n, (M i j - density M)
        ≥ ∑ i ∈ Ur, (1 / 200 : ℝ) * ∑ j, M i j := Finset.sum_le_sum hrow
      _ = (1 / 200 : ℝ) * tr := by rw [← Finset.mul_sum]
  have hdisc_Uc : disc M Finset.univ Uc ≥ (1 / 200 : ℝ) * tc := by
    unfold disc
    rw [Finset.sum_comm]
    have hcol : ∀ j ∈ Uc, ∑ i : Fin n, (M i j - density M) ≥ (1 / 200 : ℝ) * ∑ i, M i j := by
      intro j hj
      have hdeg : (101 / 100 : ℝ) * d ≤ ∑ i, M i j := (Finset.mem_filter.mp hj).2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hden_eq, mul_div_cancel₀ _ (ne_of_gt hn_pos)]
      linarith
    calc ∑ j ∈ Uc, ∑ i : Fin n, (M i j - density M)
        ≥ ∑ j ∈ Uc, (1 / 200 : ℝ) * ∑ i, M i j := Finset.sum_le_sum hcol
      _ = (1 / 200 : ℝ) * tc := by rw [← Finset.mul_sum]
  by_cases hheavy : (1 / 100 : ℝ) * D ≤ tr + tc
  · -- Heavy high-degree vertices directly yield large discPos ≥ D / 40000, so discNeg ≥ D / 120000
    have hpos_ge : discPos M ≥ (1 / 40000 : ℝ) * D := by
      have h1 : disc M Ur Finset.univ ≤ discPos M := disc_le_discPos M Ur Finset.univ
      have h2 : disc M Finset.univ Uc ≤ discPos M := disc_le_discPos M Finset.univ Uc
      linarith
    have hneg_ge := discPos_le_three_mul_discNeg M
    linarith
  · -- Light high-degree vertices: zero out rows in Ur and cols in Uc
    push Not at hheavy
    let Dr : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => if i ∈ Ur then 0 else 1)
    let Dc : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => if j ∈ Uc then 0 else 1)
    let M' : Matrix (Fin n) (Fin n) ℝ := Dr * M * Dc
    have hM'_apply : ∀ i j, M' i j = if i ∈ Ur ∨ j ∈ Uc then 0 else M i j := by
      intro i j
      dsimp [M', Dr, Dc]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hi : i ∈ Ur <;> by_cases hj : j ∈ Uc <;> simp [hi, hj]
    have hM'_01 : ∀ i j, M' i j = 0 ∨ M' i j = 1 := by
      intro i j; rw [hM'_apply]; split_ifs
      · exact Or.inl rfl
      · exact h01 i j
    have hM'_le : ∀ i j, M' i j ≤ M i j := by
      intro i j; rw [hM'_apply]; split_ifs
      · exact hM_nonneg i j
      · exact le_rfl
    have hM'_rank : M'.rank ≤ r :=
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrank
    -- Count removed ones: ∑ (M - M') ≤ tr + tc < 0.01 D
    have hdiff_sum : ∑ i, ∑ j, (M i j - M' i j) ≤ tr + tc := by
      have hpt : ∀ i j, M i j - M' i j ≤
          (if i ∈ Ur then M i j else 0) + (if j ∈ Uc then M i j else 0) := by
        intro i j
        rw [hM'_apply]
        by_cases hi : i ∈ Ur <;> by_cases hj : j ∈ Uc <;> simp [hi, hj, hM_nonneg i j]
      calc ∑ i, ∑ j, (M i j - M' i j)
          ≤ ∑ i, ∑ j, ((if i ∈ Ur then M i j else 0) + (if j ∈ Uc then M i j else 0)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
        _ = (∑ i, ∑ j, if i ∈ Ur then M i j else 0) +
            (∑ i, ∑ j, if j ∈ Uc then M i j else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = tr + tc := by
            congr 1
            · have h1 : ∀ i, (∑ j, if i ∈ Ur then M i j else 0) =
                  if i ∈ Ur then ∑ j, M i j else 0 := by
                intro i; split_ifs <;> simp
              simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rfl
            · rw [Finset.sum_comm]
              have h2 : ∀ j, (∑ i, if j ∈ Uc then M i j else 0) =
                  if j ∈ Uc then ∑ i, M i j else 0 := by
                intro j; split_ifs <;> simp
              simp_rw [h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rfl
    let d' : ℝ := (∑ i, ∑ j, M' i j) / (n : ℝ)
    have hsum_M : ∑ i, ∑ j, M i j = d * (n : ℝ) := by
      dsimp [d]; field_simp [ne_of_gt hn_pos]
    have hsum_M' : ∑ i, ∑ j, M' i j = d' * (n : ℝ) := by
      dsimp [d']; field_simp [ne_of_gt hn_pos]
    have hd'_le_d : d' ≤ d := by
      dsimp [d', d]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hM'_le i j) hn_pos.le
    have hd'_ge : (99 / 100 : ℝ) * d ≤ d' := by
      have hsub : ∑ i, ∑ j, M i j - ∑ i, ∑ j, M' i j = ∑ i, ∑ j, (M i j - M' i j) := by
        simp_rw [Finset.sum_sub_distrib]
      have hlt : d * (n : ℝ) - d' * (n : ℝ) ≤ (1 / 100 : ℝ) * (d * (n : ℝ)) := by
        linarith
      have : (99 / 100 : ℝ) * d * (n : ℝ) ≤ d' * (n : ℝ) := by linarith
      exact le_of_mul_le_mul_right this hn_pos
    have hd'_pos : 0 < d' := by linarith
    have hd'_le_half : d' ≤ (n : ℝ) / 2 := hd'_le_d.trans hd_le
    -- Max degree of M' is ≤ (101 / 100) * d ≤ (11 / 10) * d'
    have hrow_M' : ∀ i, ∑ j, M' i j ≤ (101 / 100 : ℝ) * d := by
      intro i
      by_cases hi : i ∈ Ur
      · have h0 : ∑ j, M' i j = 0 := Finset.sum_eq_zero fun j _ => by rw [hM'_apply]; simp [hi]
        rw [h0]; positivity
      · have hlt : ∑ j, M i j < (101 / 100 : ℝ) * d := by
          simp only [Ur, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
          exact hi
        exact (Finset.sum_le_sum fun j _ => hM'_le i j).trans hlt.le
    have hcol_M' : ∀ j, ∑ i, M' i j ≤ (101 / 100 : ℝ) * d := by
      intro j
      by_cases hj : j ∈ Uc
      · have h0 : ∑ i, M' i j = 0 := Finset.sum_eq_zero fun i _ => by rw [hM'_apply]; simp [hj]
        rw [h0]; positivity
      · have hlt : ∑ i, M i j < (101 / 100 : ℝ) * d := by
          simp only [Uc, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
          exact hj
        exact (Finset.sum_le_sum fun i _ => hM'_le i j).trans hlt.le
    have hΔ_le : (101 / 100 : ℝ) * d ≤ (11 / 10 : ℝ) * d' := by linarith
    -- Apply Lemma 3.3 to M'
    obtain ⟨u, v, hu, hv, hpdisc'⟩ :=
      near_regular_pdisc_lower hn hr M' hM'_01 hM'_rank hd'_pos hd'_le_half
        ((101 / 100 : ℝ) * d) hrow_M' hcol_M' hΔ_le
    -- Transfer PSD witness (u, v) from M' to M
    have hinner_abs : ∀ i j, |∑ k, u i k * v j k| ≤ 1 := by
      intro i j
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u i) (v j)
      have h2 : (∑ k, u i k * v j k) ^ 2 ≤ 1 := by
        calc (∑ k, u i k * v j k) ^ 2
            ≤ (∑ k, (u i k) ^ 2) * (∑ k, (v j k) ^ 2) := h1
          _ ≤ 1 * 1 := mul_le_mul (hu i) (hv j)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [sq_abs (∑ k, u i k * v j k), abs_nonneg (∑ k, u i k * v j k)]
    have hden'_eq : density M' = d' / (n : ℝ) := by
      unfold density
      have hne0 : n * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hn) (Nat.ne_of_gt hn)
      simp only [Fintype.card_fin, hne0, ↓reduceIte]
      dsimp [d']; rw [div_div]
    have hpert :
        (∑ i, ∑ j, (M' i j - density M') * (∑ k, u i k * v j k)) -
        (∑ i, ∑ j, (M i j - density M) * (∑ k, u i k * v j k)) ≤ (2 / 100 : ℝ) * D := by
      have hsub :
          (∑ i, ∑ j, (M' i j - density M') * (∑ k, u i k * v j k)) -
          (∑ i, ∑ j, (M i j - density M) * (∑ k, u i k * v j k)) =
          ∑ i, ∑ j, ((M' i j - M i j) + (density M - density M')) * (∑ k, u i k * v j k) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc ∑ i, ∑ j, ((M' i j - M i j) + (density M - density M')) * (∑ k, u i k * v j k)
          ≤ ∑ i, ∑ j, ((M i j - M' i j) + (density M - density M')) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 : 0 ≤ M i j - M' i j := sub_nonneg.mpr (hM'_le i j)
            have h2 : 0 ≤ density M - density M' := by
              rw [hden_eq, hden'_eq]; exact sub_nonneg.mpr (div_le_div_of_nonneg_right hd'_le_d hn_pos.le)
            have habs := abs_le.mp (hinner_abs i j)
            have htri : |((M' i j - M i j) + (density M - density M')) * (∑ k, u i k * v j k)| ≤
                (M i j - M' i j) + (density M - density M') := by
              calc |((M' i j - M i j) + (density M - density M')) * (∑ k, u i k * v j k)|
                  = |(M' i j - M i j) + (density M - density M')| * |∑ k, u i k * v j k| := abs_mul _ _
                _ ≤ |(M' i j - M i j) + (density M - density M')| * 1 :=
                    mul_le_mul_of_nonneg_left (hinner_abs i j) (abs_nonneg _)
                _ = |(M' i j - M i j) + (density M - density M')| := mul_one _
                _ ≤ |M' i j - M i j| + |density M - density M'| := abs_add_le _ _
                _ = (M i j - M' i j) + (density M - density M') := by
                    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonneg h2]
            exact (le_abs_self _).trans htri
        _ = (∑ i, ∑ j, (M i j - M' i j)) + ((n : ℝ) * (n : ℝ)) * (density M - density M') := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
        _ = 2 * ∑ i, ∑ j, (M i j - M' i j) := by
            have h2 : ((n : ℝ) * (n : ℝ)) * (density M - density M') =
                ∑ i, ∑ j, (M i j - M' i j) := by
              rw [hden_eq, hden'_eq]
              have hsub2 : ∑ i, ∑ j, (M i j - M' i j) = d * (n : ℝ) - d' * (n : ℝ) := by
                simp_rw [Finset.sum_sub_distrib]; rw [hsum_M, hsum_M']
              rw [hsub2]; field_simp [ne_of_gt hn_pos]
            linarith
        _ ≤ (2 / 100 : ℝ) * D := by linarith
    -- Show Lemma 3.3 bound for M' is ≥ D
    have hsqrt_ratio : (12 / 13 : ℝ) * Real.sqrt d ≤ Real.sqrt d' := by
      have hsq : ((12 / 13 : ℝ) * Real.sqrt d) ^ 2 ≤ d' := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]
        have : (12 / 13 : ℝ) ^ 2 ≤ (99 / 100 : ℝ) := by norm_num
        nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (12 / 13 : ℝ) * Real.sqrt d)]
      exact Real.sqrt_le_sqrt hsq
    have hpdisc'_ge_D : D ≤ Real.sqrt d' * ((n : ℝ) * Real.sqrt n) / (12 * Real.sqrt r) := by
      calc D ≤ Real.sqrt d * ((n : ℝ) * Real.sqrt n) / (13 * Real.sqrt r) := hD_le_spec
        _ = ((12 / 13 : ℝ) * Real.sqrt d) * ((n : ℝ) * Real.sqrt n) / (12 * Real.sqrt r) := by ring
        _ ≤ Real.sqrt d' * ((n : ℝ) * Real.sqrt n) / (12 * Real.sqrt r) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsqrt_ratio (by positivity)) (by positivity)
    have hpdisc_M : ∑ i, ∑ j, (M i j - density M) * (∑ k, u i k * v j k) ≥ (98 / 100 : ℝ) * D := by
      linarith
    have hgroth := pdisc_le_mul_discNeg M u v hu hv
    linarith

/-- **Corollary 3.5 (Sudakov–Tomon)**: For an even-sized `2a × 2a` `{0, 1}`-matrix `M` with
`1 ≤ rank M ≤ r` and `1 / (8 r) ≤ density M ≤ 1 / 2`, there exist `a`-element subsets
`X₀, Y₀ ⊆ Fin (2 a)` whose submatrix density drops by at least `√(density M) / (4680000 * √r)`. -/
theorem exists_half_submatrix_density_drop {a r : ℕ} (ha : 0 < a) (hr : 0 < r)
    (M : Matrix (Fin (2 * a)) (Fin (2 * a)) ℝ) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrank : M.rank ≤ r)
    (hp_lo : (1 : ℝ) / (8 * (r : ℝ)) ≤ density M)
    (hp_hi : density M ≤ (1 / 2 : ℝ)) :
    ∃ (X₀ Y₀ : Finset (Fin (2 * a))),
      X₀.card = a ∧ Y₀.card = a ∧
      (∑ i ∈ X₀, ∑ j ∈ Y₀, M i j) / ((a : ℝ) * (a : ℝ)) ≤
        density M - Real.sqrt (density M) / (4680000 * Real.sqrt r) := by
  have hn : 0 < 2 * a := by omega
  have hn_pos : (0 : ℝ) < (2 * a : ℕ) := Nat.cast_pos.mpr hn
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hp_pos : 0 < density M := lt_of_lt_of_le (by positivity) hp_lo
  have hden_eq : density M = ((∑ i, ∑ j, M i j) / ((2 * a : ℕ) : ℝ)) / ((2 * a : ℕ) : ℝ) := by
    unfold density
    have hne0 : (2 * a) * (2 * a) ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hn) (Nat.ne_of_gt hn)
    simp only [Fintype.card_fin, hne0, ↓reduceIte]
    rw [div_div]
  let d : ℝ := (∑ i, ∑ j, M i j) / ((2 * a : ℕ) : ℝ)
  have hd_eq : d = density M * ((2 * a : ℕ) : ℝ) := by
    rw [hden_eq, div_mul_cancel₀ _ (ne_of_gt hn_pos)]
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hd_le : d ≤ ((2 * a : ℕ) : ℝ) / 2 := by rw [hd_eq]; nlinarith
  have hdisc := general_discNeg_lower hn hr M h01 hrank hd_pos hd_le
  -- Since p ≥ 1 / (8 r), d * n ≥ d^{1/2} * n^{3/2} / (13 √r)
  have hmin_eq :
      min (d * ((2 * a : ℕ) : ℝ))
        (Real.sqrt d * (((2 * a : ℕ) : ℝ) * Real.sqrt (2 * a : ℕ)) / (13 * Real.sqrt r)) =
      Real.sqrt d * (((2 * a : ℕ) : ℝ) * Real.sqrt (2 * a : ℕ)) / (13 * Real.sqrt r) := by
    rw [min_eq_right_iff, div_le_iff₀ (by positivity)]
    have hsq : (Real.sqrt d * (((2 * a : ℕ) : ℝ) * Real.sqrt (2 * a : ℕ))) ^ 2 ≤
        (d * ((2 * a : ℕ) : ℝ) * (13 * Real.sqrt r)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hd_pos.le, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hr_pos.le]
      have hpr : 1 ≤ 8 * (r : ℝ) * density M := by
        have := mul_le_mul_of_nonneg_left hp_lo (by positivity : (0 : ℝ) ≤ 8 * (r : ℝ))
        rwa [mul_one_div_cancel (by positivity)] at this
      have hdn : ((2 * a : ℕ) : ℝ) ≤ 8 * (r : ℝ) * d := by
        rw [hd_eq]; nlinarith
      have h1 : d * (((2 * a : ℕ) : ℝ) ^ 2 * ((2 * a : ℕ) : ℝ)) ≤
          d * (((2 * a : ℕ) : ℝ) ^ 2 * (8 * (r : ℝ) * d)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdn (sq_nonneg _)) hd_pos.le
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg d) (sq_nonneg ((2 * a : ℕ) : ℝ))) hr_pos.le]
    have hpos_rhs : 0 ≤ d * ((2 * a : ℕ) : ℝ) * (13 * Real.sqrt r) := by positivity
    have hpos_lhs : 0 ≤ Real.sqrt d * (((2 * a : ℕ) : ℝ) * Real.sqrt (2 * a : ℕ)) := by positivity
    nlinarith
  rw [hmin_eq] at hdisc
  -- Simplify √d * (n * √n) = √p * n^2
  have hsqrt_simp : Real.sqrt d * (((2 * a : ℕ) : ℝ) * Real.sqrt (2 * a : ℕ)) =
      Real.sqrt (density M) * (((2 * a : ℕ) : ℝ) * ((2 * a : ℕ) : ℝ)) := by
    rw [hd_eq, Real.sqrt_mul hp_pos.le]
    have hsq : Real.sqrt (2 * a : ℕ) * Real.sqrt (2 * a : ℕ) = ((2 * a : ℕ) : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    calc Real.sqrt (density M) * Real.sqrt (2 * a : ℕ) *
            (((2 * a : ℕ) : ℝ) * Real.sqrt (2 * a : ℕ))
        = Real.sqrt (density M) * (((2 * a : ℕ) : ℝ) *
            (Real.sqrt (2 * a : ℕ) * Real.sqrt (2 * a : ℕ))) := by ring
      _ = Real.sqrt (density M) * (((2 * a : ℕ) : ℝ) * ((2 * a : ℕ) : ℝ)) := by rw [hsq]
  rw [hsqrt_simp] at hdisc
  -- Apply Claim 2.2 (exists_half_card_disc_le)
  obtain ⟨X₀, Y₀, hX₀c, hY₀c, hdisc0⟩ :=
    exists_half_card_disc_le (a := a) (b := a)
      (by simp) (by simp) (fun i j => M i j)
  refine ⟨X₀, Y₀, hX₀c, hY₀c, ?_⟩
  have hdisc_expand : disc M X₀ Y₀ =
      (∑ i ∈ X₀, ∑ j ∈ Y₀, M i j) - ((a : ℝ) * (a : ℝ)) * density M := by
    unfold disc
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hX₀c, hY₀c]
    ring
  rw [hdisc_expand] at hdisc0
  have hn2 : ((2 * a : ℕ) : ℝ) * ((2 * a : ℕ) : ℝ) = 4 * ((a : ℝ) * (a : ℝ)) := by
    push_cast; ring
  rw [hn2] at hdisc
  have hsum_le : ∑ i ∈ X₀, ∑ j ∈ Y₀, M i j ≤
      ((a : ℝ) * (a : ℝ)) * (density M - Real.sqrt (density M) / (4680000 * Real.sqrt r)) := by
    have hneg : -discNeg M / 12 ≤
        -((a : ℝ) * (a : ℝ)) * (Real.sqrt (density M) / (4680000 * Real.sqrt r)) := by
      have h1 : (1 / 120000 : ℝ) *
          (Real.sqrt (density M) * (4 * ((a : ℝ) * (a : ℝ))) / (13 * Real.sqrt r)) / 12 =
          ((a : ℝ) * (a : ℝ)) * (Real.sqrt (density M) / (4680000 * Real.sqrt r)) := by ring
      linarith
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

end LogRankConjecture.Spectral
