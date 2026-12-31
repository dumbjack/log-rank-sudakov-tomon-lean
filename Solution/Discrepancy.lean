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
public import Solution.Grothendieck

@[expose] public section

/-!
# Matrix Discrepancy and Positive Semidefinite Discrepancy

We define the density `density M`, discrepancy `disc M X Y`, one-sided discrepancies `discPos M`
and `discNeg M`, and prove:
1. `discPos_le_three_mul_discNeg`: `discPos M ≤ 3 * discNeg M` (Claim 2.1 of Sudakov–Tomon).
2. `exists_half_card_disc_le`: for even dimensions `2a × 2b`, there exists an `a × b` submatrix
   with `disc M X₀ Y₀ ≤ -discNeg M / 12` (Claim 2.2 of Sudakov–Tomon).
3. `pdisc_le_mul_discNeg`: for any unit-ball vectors `u i, v j ∈ ℝ^D`,
   `∑ i, ∑ j, (M i j - density M) * ⟨u i, v j⟩ ≤ 768 * discNeg M` (via Grothendieck's inequality).
-/

namespace LogRankConjecture.Discrepancy

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Average entry (density) of a matrix `M : α → β → ℝ`. -/
noncomputable def density (M : α → β → ℝ) : ℝ :=
  if Fintype.card α * Fintype.card β = 0 then 0
  else (∑ i : α, ∑ j : β, M i j) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))

/-- Discrepancy of `M` on the subrectangle `X × Y`: `∑_{i ∈ X, j ∈ Y} (M i j - density M)`. -/
noncomputable def disc (M : α → β → ℝ) (X : Finset α) (Y : Finset β) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, (M i j - density M)

lemma disc_univ (M : α → β → ℝ) : disc M Finset.univ Finset.univ = 0 := by
  unfold disc density
  by_cases h : Fintype.card α * Fintype.card β = 0
  · simp only [h, ↓reduceIte]
    rcases mul_eq_zero.mp h with ha | hb
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp ha
      simp
    · have : IsEmpty β := Fintype.card_eq_zero_iff.mp hb
      simp
  · simp only [h, ↓reduceIte]
    have ha : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul h)
    have hb : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul h)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ha, hb]
    ring

lemma disc_empty_left (M : α → β → ℝ) (Y : Finset β) : disc M ∅ Y = 0 := by
  simp [disc]

lemma disc_empty_right (M : α → β → ℝ) (X : Finset α) : disc M X ∅ = 0 := by
  simp [disc]

lemma disc_add_compl_left [DecidableEq α] (M : α → β → ℝ) (X : Finset α) (Y : Finset β) :
    disc M X Y + disc M Xᶜ Y = disc M Finset.univ Y := by
  unfold disc
  rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]

lemma disc_add_compl_right [DecidableEq β] (M : α → β → ℝ) (X : Finset α) (Y : Finset β) :
    disc M X Y + disc M X Yᶜ = disc M X Finset.univ := by
  unfold disc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]

lemma disc_four_partition [DecidableEq α] [DecidableEq β]
    (M : α → β → ℝ) (X : Finset α) (Y : Finset β) :
    disc M X Y + disc M Xᶜ Y + disc M X Yᶜ + disc M Xᶜ Yᶜ = 0 := by
  have h1 := disc_add_compl_left M X Y
  have h2 := disc_add_compl_left M X Yᶜ
  have h3 := disc_add_compl_right M Finset.univ Y
  have h4 := disc_univ M
  linarith

/-- Maximum negative discrepancy `max_{X, Y} (-disc M X Y)`. -/
noncomputable def discNeg (M : α → β → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p : Finset α × Finset β => -disc M p.1 p.2)

/-- Maximum positive discrepancy `max_{X, Y} (disc M X Y)`. -/
noncomputable def discPos (M : α → β → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(∅, ∅), Finset.mem_univ _⟩ (fun p : Finset α × Finset β => disc M p.1 p.2)

lemma neg_disc_le_discNeg (M : α → β → ℝ) (X : Finset α) (Y : Finset β) :
    -disc M X Y ≤ discNeg M :=
  Finset.le_sup' (f := fun p : Finset α × Finset β => -disc M p.1 p.2) (Finset.mem_univ (X, Y))

lemma disc_le_discPos (M : α → β → ℝ) (X : Finset α) (Y : Finset β) :
    disc M X Y ≤ discPos M :=
  Finset.le_sup' (f := fun p : Finset α × Finset β => disc M p.1 p.2) (Finset.mem_univ (X, Y))

lemma discNeg_nonneg (M : α → β → ℝ) : 0 ≤ discNeg M := by
  have h := neg_disc_le_discNeg M ∅ ∅
  rw [disc_empty_left, neg_zero] at h
  exact h

lemma discPos_nonneg (M : α → β → ℝ) : 0 ≤ discPos M := by
  have h := disc_le_discPos M ∅ ∅
  rw [disc_empty_left] at h
  exact h

/-- Claim 2.1 (Sudakov–Tomon): `discPos M ≤ 3 * discNeg M`. -/
theorem discPos_le_three_mul_discNeg [DecidableEq α] [DecidableEq β]
    (M : α → β → ℝ) : discPos M ≤ 3 * discNeg M := by
  unfold discPos
  refine Finset.sup'_le _ _ ?_
  rintro ⟨X, Y⟩ _
  have h4 := disc_four_partition M X Y
  have h1 := neg_disc_le_discNeg M Xᶜ Y
  have h2 := neg_disc_le_discNeg M X Yᶜ
  have h3 := neg_disc_le_discNeg M Xᶜ Yᶜ
  linarith

/-- Symmetric Claim 2.1: `discNeg M ≤ 3 * discPos M`. -/
theorem discNeg_le_three_mul_discPos [DecidableEq α] [DecidableEq β]
    (M : α → β → ℝ) : discNeg M ≤ 3 * discPos M := by
  unfold discNeg
  refine Finset.sup'_le _ _ ?_
  rintro ⟨X, Y⟩ _
  have h4 := disc_four_partition M X Y
  have h1 := disc_le_discPos M Xᶜ Y
  have h2 := disc_le_discPos M X Yᶜ
  have h3 := disc_le_discPos M Xᶜ Yᶜ
  linarith

/-! ### 1D Half-Size Averaging Lemma for Claim 2.2 -/

private lemma sum_powersetCard_sum {γ : Type*} [DecidableEq γ]
    (S : Finset γ) (k : ℕ) (hk : 1 ≤ k) (w : γ → ℝ) :
    ∑ T ∈ S.powersetCard k, ∑ i ∈ T, w i =
      (Nat.choose (S.card - 1) (k - 1) : ℝ) * ∑ i ∈ S, w i := by
  have hswap :
      ∑ T ∈ S.powersetCard k, ∑ i ∈ T, w i =
        ∑ i ∈ S, ∑ T ∈ (S.powersetCard k).filter (fun T => i ∈ T), w i := by
    calc
      ∑ T ∈ S.powersetCard k, ∑ i ∈ T, w i
          = ∑ T ∈ S.powersetCard k, ∑ i ∈ S, if i ∈ T then w i else 0 := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [Finset.mem_powersetCard] at hT
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT.1]
      _ = ∑ i ∈ S, ∑ T ∈ S.powersetCard k, if i ∈ T then w i else 0 := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ T ∈ (S.powersetCard k).filter (fun T => i ∈ T), w i := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((S.powersetCard k).filter (fun T => i ∈ T)).card =
      Nat.choose (S.card - 1) (k - 1) := by
    have hbij : ((S.powersetCard k).filter (fun T => i ∈ T)).card =
        ((S.erase i).powersetCard (k - 1)).card := by
      refine Finset.card_bij (fun T _ => T.erase i) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        refine ⟨Finset.erase_subset_erase i hT.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hT.2, hT.1.2]
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter] at hT₁ hT₂
        rw [← Finset.insert_erase hT₁.2, ← Finset.insert_erase hT₂.2, heq]
      · intro U hU
        simp only [Finset.mem_powersetCard] at hU
        have hiU : i ∉ U := fun h => (Finset.notMem_erase i S) (hU.1 h)
        refine ⟨insert i U, ?_, Finset.erase_insert hiU⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
        refine ⟨Finset.insert_subset hi (hU.1.trans (Finset.erase_subset i S)), ?_⟩
        rw [Finset.card_insert_of_notMem hiU, hU.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
  exact_mod_cast hcard

private lemma exists_half_card_sum_ge {γ : Type*} [Fintype γ] [DecidableEq γ]
    {a : ℕ} (hcard : Fintype.card γ = 2 * a) (w : γ → ℝ) (D : ℝ)
    (hD_max : ∀ S : Finset γ, |∑ i ∈ S, w i| ≤ D)
    (S : Finset γ) (hS : ∑ i ∈ S, w i ≥ D) :
    ∃ T : Finset γ, T.card = a ∧ ∑ i ∈ T, w i ≥ D / 2 := by
  have hD0 : 0 ≤ D := by
    have := hD_max ∅
    simp at this
    exact this
  by_cases ha : a = 0
  · refine ⟨∅, by simp [ha], ?_⟩
    have hcard0 : Fintype.card γ = 0 := by omega
    have hEmp : IsEmpty γ := Fintype.card_eq_zero_iff.mp hcard0
    have hS0 : ∑ i ∈ S, w i = 0 := by
      have : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [this]
    linarith
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
  by_cases hSc : a ≤ S.card
  · -- Average over a-element subsets of S
    have hpos : (0 : ℝ) < (S.powersetCard a).card := by
      rw [Finset.card_powersetCard]
      exact Nat.cast_pos.mpr (Nat.choose_pos hSc)
    have havg : ∑ T ∈ S.powersetCard a, ∑ i ∈ T, w i ≥
        ((S.powersetCard a).card : ℝ) * (D / 2) := by
      rw [sum_powersetCard_sum S a ha1 w, Finset.card_powersetCard]
      have hchoose : a * Nat.choose S.card a = S.card * Nat.choose (S.card - 1) (a - 1) := by
        have := Nat.add_one_mul_choose_eq (S.card - 1) (a - 1)
        have hs1 : S.card - 1 + 1 = S.card := by omega
        have ha1' : a - 1 + 1 = a := by omega
        rw [hs1, ha1'] at this
        linarith
      have hS_le : S.card ≤ 2 * a := by
        calc S.card ≤ Fintype.card γ := Finset.card_le_univ S
          _ = 2 * a := hcard
      have hS_pos : (0 : ℝ) < S.card := by
        have : 0 < S.card := by omega
        exact Nat.cast_pos.mpr this
      have hratio : (Nat.choose (S.card - 1) (a - 1) : ℝ) ≥
          (Nat.choose S.card a : ℝ) / 2 := by
        have hch_r : (a : ℝ) * (Nat.choose S.card a : ℝ) =
            (S.card : ℝ) * (Nat.choose (S.card - 1) (a - 1) : ℝ) := by exact_mod_cast hchoose
        have h2a : (S.card : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hS_le
        have hc0 : (0 : ℝ) ≤ (Nat.choose (S.card - 1) (a - 1) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hD_le : (Nat.choose (S.card - 1) (a - 1) : ℝ) * D ≤
          (Nat.choose (S.card - 1) (a - 1) : ℝ) * ∑ i ∈ S, w i :=
        mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
      nlinarith
    by_contra hnone
    push Not at hnone
    have hlt : ∑ T ∈ S.powersetCard a, ∑ i ∈ T, w i <
        ∑ _T ∈ S.powersetCard a, (D / 2) :=
      Finset.sum_lt_sum_of_nonempty
        (Finset.card_pos.mp (Nat.cast_pos.mp hpos))
        (fun T hT => hnone T (Finset.mem_powersetCard.mp hT).2)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  · -- |S| < a: average over S ∪ R where R ⊆ Sᶜ has size a - |S|
    push Not at hSc
    let k := a - S.card
    have hk1 : 1 ≤ k := by omega
    have hSc_card : Sᶜ.card = 2 * a - S.card := by
      rw [Finset.card_compl, hcard]
    have hk_le : k ≤ Sᶜ.card := by omega
    have hpos : (0 : ℝ) < (Sᶜ.powersetCard k).card := by
      rw [Finset.card_powersetCard]
      exact Nat.cast_pos.mpr (Nat.choose_pos hk_le)
    have hsum_union : ∀ R ∈ Sᶜ.powersetCard k,
        ∑ i ∈ S ∪ R, w i = (∑ i ∈ S, w i) + ∑ i ∈ R, w i := by
      intro R hR
      rw [Finset.mem_powersetCard] at hR
      exact Finset.sum_union (Finset.disjoint_of_subset_right hR.1 disjoint_compl_right)
    have hcompl_ge : ∑ i ∈ Sᶜ, w i ≥ -D := by
      have h := hD_max Sᶜ
      rw [abs_le] at h
      linarith
    have havg : ∑ R ∈ Sᶜ.powersetCard k, ∑ i ∈ S ∪ R, w i ≥
        ((Sᶜ.powersetCard k).card : ℝ) * (D / 2) := by
      have heq : ∑ R ∈ Sᶜ.powersetCard k, ∑ i ∈ S ∪ R, w i =
          ((Sᶜ.powersetCard k).card : ℝ) * (∑ i ∈ S, w i) +
            (Nat.choose (Sᶜ.card - 1) (k - 1) : ℝ) * ∑ i ∈ Sᶜ, w i := by
        rw [Finset.sum_congr rfl hsum_union, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, sum_powersetCard_sum Sᶜ k hk1 w]
      rw [heq, Finset.card_powersetCard]
      have hchoose : k * Nat.choose Sᶜ.card k = Sᶜ.card * Nat.choose (Sᶜ.card - 1) (k - 1) := by
        have := Nat.add_one_mul_choose_eq (Sᶜ.card - 1) (k - 1)
        have hs1 : Sᶜ.card - 1 + 1 = Sᶜ.card := by omega
        have hk1' : k - 1 + 1 = k := by omega
        rw [hs1, hk1'] at this
        linarith
      have h2k_le : 2 * k ≤ Sᶜ.card := by omega
      have hratio : (Nat.choose (Sᶜ.card - 1) (k - 1) : ℝ) ≤
          (Nat.choose Sᶜ.card k : ℝ) / 2 := by
        have hch_r : (k : ℝ) * (Nat.choose Sᶜ.card k : ℝ) =
            (Sᶜ.card : ℝ) * (Nat.choose (Sᶜ.card - 1) (k - 1) : ℝ) := by exact_mod_cast hchoose
        have h2kr : 2 * (k : ℝ) ≤ (Sᶜ.card : ℝ) := by exact_mod_cast h2k_le
        have hSc_pos : (0 : ℝ) < Sᶜ.card := Nat.cast_pos.mpr (by omega)
        have hc0 : (0 : ℝ) ≤ (Nat.choose (Sᶜ.card - 1) (k - 1) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h1 : (Nat.choose Sᶜ.card k : ℝ) * D ≤
          (Nat.choose Sᶜ.card k : ℝ) * ∑ i ∈ S, w i :=
        mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)
      have h2 : (Nat.choose (Sᶜ.card - 1) (k - 1) : ℝ) * (-D) ≤
          (Nat.choose (Sᶜ.card - 1) (k - 1) : ℝ) * ∑ i ∈ Sᶜ, w i :=
        mul_le_mul_of_nonneg_left hcompl_ge (Nat.cast_nonneg _)
      nlinarith
    by_contra hnone
    push Not at hnone
    have hlt : ∑ R ∈ Sᶜ.powersetCard k, ∑ i ∈ S ∪ R, w i <
        ∑ _R ∈ Sᶜ.powersetCard k, (D / 2) := by
      refine Finset.sum_lt_sum_of_nonempty
        (Finset.card_pos.mp (Nat.cast_pos.mp hpos)) (fun R hR => ?_)
      rw [Finset.mem_powersetCard] at hR
      have hdisj : Disjoint S R := Finset.disjoint_of_subset_right hR.1 disjoint_compl_right
      have hcard_u : (S ∪ R).card = a := by
        rw [Finset.card_union_of_disjoint hdisj, hR.2]
        omega
      exact hnone (S ∪ R) hcard_u
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith

private lemma exists_half_card_abs_sum_ge {γ : Type*} [Fintype γ] [DecidableEq γ]
    {a : ℕ} (hcard : Fintype.card γ = 2 * a) (w : γ → ℝ) (D : ℝ)
    (hD_max : ∀ S : Finset γ, |∑ i ∈ S, w i| ≤ D)
    (S : Finset γ) (hS : |∑ i ∈ S, w i| ≥ D) :
    ∃ T : Finset γ, T.card = a ∧ |∑ i ∈ T, w i| ≥ D / 2 := by
  rcases le_total 0 (∑ i ∈ S, w i) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hS
    obtain ⟨T, hTc, hTw⟩ := exists_half_card_sum_ge hcard w D hD_max S hS
    exact ⟨T, hTc, hTw.trans (le_abs_self _)⟩
  · rw [abs_of_nonpos hneg] at hS
    have hD_neg : ∀ U : Finset γ, |∑ i ∈ U, (-w i)| ≤ D := by
      intro U
      simpa [Finset.sum_neg_distrib, abs_neg] using hD_max U
    have hS_neg : ∑ i ∈ S, (-w i) ≥ D := by
      simpa [Finset.sum_neg_distrib] using hS
    obtain ⟨T, hTc, hTw⟩ := exists_half_card_sum_ge hcard (fun i => -w i) D hD_neg S hS_neg
    refine ⟨T, hTc, ?_⟩
    rw [Finset.sum_neg_distrib] at hTw
    exact hTw.trans (neg_le_abs _)

/-- Claim 2.2 (Sudakov–Tomon): for a `2a × 2b` matrix `M`, there exists an `a × b` submatrix
with `disc M X₀ Y₀ ≤ -discNeg M / 12`. -/
theorem exists_half_card_disc_le [DecidableEq α] [DecidableEq β] {a b : ℕ}
    (ha : Fintype.card α = 2 * a) (hb : Fintype.card β = 2 * b)
    (M : α → β → ℝ) :
    ∃ (X₀ : Finset α) (Y₀ : Finset β),
      X₀.card = a ∧ Y₀.card = b ∧ disc M X₀ Y₀ ≤ -discNeg M / 12 := by
  -- Let D = max_{X, Y} |disc M X Y|
  let D : ℝ := Finset.univ.sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun p : Finset α × Finset β => |disc M p.1 p.2|)
  have hD_ge_neg : discNeg M ≤ D := by
    unfold discNeg
    refine Finset.sup'_le _ _ ?_
    rintro ⟨X, Y⟩ _
    calc -disc M X Y ≤ |disc M X Y| := neg_le_abs _
      _ ≤ D := Finset.le_sup' (f := fun p : Finset α × Finset β => |disc M p.1 p.2|)
          (Finset.mem_univ (X, Y))
  obtain ⟨⟨X, Y⟩, _, hXY⟩ := Finset.exists_mem_eq_sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    (fun p : Finset α × Finset β => |disc M p.1 p.2|)
  -- Step 1: reduce X to size a while preserving |disc| ≥ D / 2
  have hD_row : ∀ X' : Finset α, |∑ i ∈ X', ∑ j ∈ Y, (M i j - density M)| ≤ D := fun X' =>
    Finset.le_sup' (f := fun p : Finset α × Finset β => |disc M p.1 p.2|)
      (Finset.mem_univ (X', Y))
  obtain ⟨X₁, hX₁c, hX₁d⟩ := exists_half_card_abs_sum_ge ha
    (fun i => ∑ j ∈ Y, (M i j - density M)) D hD_row X (by change |disc M X Y| ≥ D; exact hXY.le)
  -- Step 2: maximize |disc M X' Y'| over |X'| = a and arbitrary Y'
  let S_half : Finset (Finset α × Finset β) :=
    Finset.univ.filter (fun p => p.1.card = a)
  have hShalf_ne : S_half.Nonempty := ⟨(X₁, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX₁c⟩⟩
  let D₂ : ℝ := S_half.sup' hShalf_ne (fun p => |disc M p.1 p.2|)
  have hD₂_ge : D / 2 ≤ D₂ := by
    have hmem : (X₁, Y) ∈ S_half := Finset.mem_filter.mpr ⟨Finset.mem_univ (X₁, Y), hX₁c⟩
    calc D / 2 ≤ |disc M X₁ Y| := hX₁d
      _ ≤ D₂ := Finset.le_sup' (f := fun p : Finset α × Finset β => |disc M p.1 p.2|) hmem
  obtain ⟨⟨X₂, Y₁⟩, hX₂Y₁_mem, hX₂Y₁⟩ := Finset.exists_mem_eq_sup' hShalf_ne
    (fun p : Finset α × Finset β => |disc M p.1 p.2|)
  have hX₂c : X₂.card = a := (Finset.mem_filter.mp hX₂Y₁_mem).2
  -- Step 3: reduce Y₁ to size b while preserving |disc| ≥ D₂ / 2 ≥ D / 4
  have hD₂_col : ∀ Y' : Finset β, |∑ j ∈ Y', ∑ i ∈ X₂, (M i j - density M)| ≤ D₂ := by
    intro Y'
    have hswap : ∑ j ∈ Y', ∑ i ∈ X₂, (M i j - density M) = disc M X₂ Y' := Finset.sum_comm
    rw [hswap]
    have hmem : (X₂, Y') ∈ S_half := Finset.mem_filter.mpr ⟨Finset.mem_univ (X₂, Y'), hX₂c⟩
    exact Finset.le_sup' (f := fun p : Finset α × Finset β => |disc M p.1 p.2|) hmem
  have hY₁_eq : |∑ j ∈ Y₁, ∑ i ∈ X₂, (M i j - density M)| ≥ D₂ := by
    have hswap : ∑ j ∈ Y₁, ∑ i ∈ X₂, (M i j - density M) = disc M X₂ Y₁ := Finset.sum_comm
    rw [hswap]
    exact hX₂Y₁.le
  obtain ⟨Y₂, hY₂c, hY₂d⟩ := exists_half_card_abs_sum_ge hb
    (fun j => ∑ i ∈ X₂, (M i j - density M)) D₂ hD₂_col Y₁ hY₁_eq
  have hdisc2 : |disc M X₂ Y₂| ≥ D / 4 := by
    have hswap : ∑ j ∈ Y₂, ∑ i ∈ X₂, (M i j - density M) = disc M X₂ Y₂ := Finset.sum_comm
    rw [hswap] at hY₂d
    linarith
  have hD0 : 0 ≤ D := le_trans (discNeg_nonneg M) hD_ge_neg
  -- Step 4: flip to negative sign using the 4-way partition (all 4 blocks have size a × b!)
  rcases le_total (disc M X₂ Y₂) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hdisc2
    exact ⟨X₂, Y₂, hX₂c, hY₂c, by linarith⟩
  · rw [abs_of_nonneg hpos] at hdisc2
    have h4 := disc_four_partition M X₂ Y₂
    have hX₂cc : X₂ᶜ.card = a := by rw [Finset.card_compl, ha, hX₂c]; omega
    have hY₂cc : Y₂ᶜ.card = b := by rw [Finset.card_compl, hb, hY₂c]; omega
    by_cases c1 : disc M X₂ᶜ Y₂ ≤ -discNeg M / 12
    · exact ⟨X₂ᶜ, Y₂, hX₂cc, hY₂c, c1⟩
    · by_cases c2 : disc M X₂ Y₂ᶜ ≤ -discNeg M / 12
      · exact ⟨X₂, Y₂ᶜ, hX₂c, hY₂cc, c2⟩
      · exact ⟨X₂ᶜ, Y₂ᶜ, hX₂cc, hY₂cc, by linarith⟩

/-! ### Positive Semidefinite Discrepancy Bound via Grothendieck -/

private lemma bilinear_le_eight_mul_discNeg [DecidableEq α] [DecidableEq β] (M : α → β → ℝ)
    (x : α → ℝ) (y : β → ℝ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    ∑ i : α, ∑ j : β, (M i j - density M) * x i * y j ≤ 8 * discNeg M := by
  -- Step 1: replace x by s : α → {-1, 1}
  let s : α → ℝ := fun i => if 0 ≤ ∑ j : β, (M i j - density M) * y j then 1 else -1
  have hstep1 : ∑ i : α, ∑ j : β, (M i j - density M) * x i * y j ≤
      ∑ i : α, ∑ j : β, (M i j - density M) * s i * y j := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : ∑ j : β, (M i j - density M) * x i * y j =
        x i * ∑ j : β, (M i j - density M) * y j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : β, (M i j - density M) * s i * y j =
        s i * ∑ j : β, (M i j - density M) * y j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    have hxi := abs_le.mp (hx i)
    dsimp [s]
    split_ifs with hsum <;> nlinarith
  -- Step 2: replace y by t : β → {-1, 1}
  let t : β → ℝ := fun j => if 0 ≤ ∑ i : α, (M i j - density M) * s i then 1 else -1
  have hstep2 : ∑ i : α, ∑ j : β, (M i j - density M) * s i * y j ≤
      ∑ i : α, ∑ j : β, (M i j - density M) * s i * t j := by
    rw [Finset.sum_comm (f := fun i j => (M i j - density M) * s i * y j)]
    rw [Finset.sum_comm (f := fun i j => (M i j - density M) * s i * t j)]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ∑ i : α, (M i j - density M) * s i * y j =
        y j * ∑ i : α, (M i j - density M) * s i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i : α, (M i j - density M) * s i * t j =
        t j * ∑ i : α, (M i j - density M) * s i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
    have hyj := abs_le.mp (hy j)
    dsimp [t]
    split_ifs with hsum <;> nlinarith
  -- Step 3: decompose ±1 bilinear form into 4 discrepancy blocks
  let Xp : Finset α := Finset.univ.filter (fun i => s i = 1)
  let Yp : Finset β := Finset.univ.filter (fun j => t j = 1)
  have hs_val : ∀ i : α, s i = if i ∈ Xp then 1 else -1 := by
    intro i; simp only [Xp, Finset.mem_filter, Finset.mem_univ, true_and, s]
    split_ifs <;> norm_num at *
  have ht_val : ∀ j : β, t j = if j ∈ Yp then 1 else -1 := by
    intro j; simp only [Yp, Finset.mem_filter, Finset.mem_univ, true_and, t]
    split_ifs <;> norm_num at *
  have hdecomp : ∑ i : α, ∑ j : β, (M i j - density M) * s i * t j =
      disc M Xp Yp - disc M Xp Ypᶜ - disc M Xpᶜ Yp + disc M Xpᶜ Ypᶜ := by
    have hrow : ∀ i : α, ∑ j : β, (M i j - density M) * s i * t j =
        s i * ((∑ j ∈ Yp, (M i j - density M)) - (∑ j ∈ Ypᶜ, (M i j - density M))) := by
      intro i
      rw [← Finset.union_compl Yp, Finset.sum_union disjoint_compl_right]
      have h1 : ∑ j ∈ Yp, (M i j - density M) * s i * t j =
          s i * ∑ j ∈ Yp, (M i j - density M) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => by rw [ht_val j]; simp only [hj, ↓reduceIte]; ring
      have h2 : ∑ j ∈ Ypᶜ, (M i j - density M) * s i * t j =
          -(s i * ∑ j ∈ Ypᶜ, (M i j - density M)) := by
        rw [← neg_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => by
          have hnot : j ∉ Yp := Finset.mem_compl.mp hj
          rw [ht_val j]; simp only [hnot, ↓reduceIte]; ring
      rw [h1, h2]; ring
    simp_rw [hrow]
    rw [← Finset.union_compl Xp, Finset.sum_union disjoint_compl_right]
    have hp : ∑ i ∈ Xp, s i * ((∑ j ∈ Yp, (M i j - density M)) - ∑ j ∈ Ypᶜ, (M i j - density M)) =
        disc M Xp Yp - disc M Xp Ypᶜ := by
      unfold disc
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => by rw [hs_val i]; simp only [hi, ↓reduceIte]; ring
    have hm : ∑ i ∈ Xpᶜ, s i * ((∑ j ∈ Yp, (M i j - density M)) - ∑ j ∈ Ypᶜ, (M i j - density M)) =
        -(disc M Xpᶜ Yp - disc M Xpᶜ Ypᶜ) := by
      unfold disc
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => by
        have hnot : i ∉ Xp := Finset.mem_compl.mp hi
        rw [hs_val i]; simp only [hnot, ↓reduceIte]; ring
    rw [hp, hm]; ring
  have h1 := (disc_le_discPos M Xp Yp).trans (discPos_le_three_mul_discNeg M)
  have h2 := neg_disc_le_discNeg M Xp Ypᶜ
  have h3 := neg_disc_le_discNeg M Xpᶜ Yp
  have h4 := (disc_le_discPos M Xpᶜ Ypᶜ).trans (discPos_le_three_mul_discNeg M)
  linarith

/-- **Positive semidefinite discrepancy bound** (combining Claims 2.1, 2.3, 2.5, 2.6 of
Sudakov–Tomon via Grothendieck's inequality):
for any `D : ℕ` and any unit-ball vectors `u i, v j ∈ ℝ^D`,
`∑ i, ∑ j, (M i j - density M) * ⟨u i, v j⟩ ≤ 768 * discNeg M`. -/
theorem pdisc_le_mul_discNeg [DecidableEq α] [DecidableEq β] (M : α → β → ℝ) {D : ℕ}
    (u : α → Fin D → ℝ) (v : β → Fin D → ℝ)
    (hu : ∀ i, ∑ k, (u i k) ^ 2 ≤ 1) (hv : ∀ j, ∑ k, (v j k) ^ 2 ≤ 1) :
    ∑ i : α, ∑ j : β, (M i j - density M) * (∑ k, u i k * v j k) ≤ 768 * discNeg M := by
  have h := Grothendieck.grothendieck_real (fun i j => M i j - density M) (8 * discNeg M)
    (bilinear_le_eight_mul_discNeg M) u v hu hv
  linarith

end LogRankConjecture.Discrepancy
