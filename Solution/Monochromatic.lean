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
public import Solution.Spectral

@[expose] public section

/-!
# Large Monochromatic Subrectangles in Low-Rank Boolean Matrices

We formalize Section 4 of Sudakov–Tomon (`arXiv:2311.18524`):
1. `exists_zero_submatrix_of_low_density` (Lemma 4.1 / Gavinsky–Lovett): a `{0, 1}`-matrix
   `M ∈ {0, 1}^{n × n}` of rank `≤ r` and density `≤ 1 / (8 r)` contains an all-zero submatrix
   of size `≥ n / 4 × n / 4`.
2. `exists_zero_submatrix_pow_two` (Theorem 4.2): iterating Corollary 3.5 on a
   `(2^K * s) × (2^K * s)` matrix with `K = 10000000 * (Nat.sqrt r + 1)` reaches density
   `≤ 1 / (8 r)` within `K` halvings, yielding an all-zero submatrix of size `≥ s / 4 × s / 4`.
3. `exists_monochromatic_subrectangle` (Theorem 1.1): every `m × n` Boolean matrix of real rank
   `r` contains a monochromatic subrectangle `X₀ × Y₀` with
   `4 * 2^K * |X₀| ≥ m` and `4 * 2^K * |Y₀| ≥ n`, where `K = 10000000 * (Nat.sqrt (r + 1) + 1)`.
-/

namespace LogRankConjecture.Monochromatic

open Discrepancy Spectral Matrix

/-- Pullback of a matrix along index maps cannot increase rank. -/
lemma rank_submatrix_le {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℝ) (f : α' → α) (g : β' → β) :
    (M.submatrix f g).rank ≤ M.rank := by
  let P : Matrix α' α ℝ := Matrix.of fun a' a => if f a' = a then 1 else 0
  let Q : Matrix β β' ℝ := Matrix.of fun b b' => if b = g b' then 1 else 0
  have hfac : M.submatrix f g = P * M * Q := by
    ext a' b'
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    trans ∑ b, (M (f a') b) * (if b = g b' then 1 else 0)
    · rw [Finset.sum_eq_single (g b')]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [Finset.sum_eq_single (f a')]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- An induced `(k × k)` identity submatrix implies `k ≤ M.rank`. -/
private lemma card_le_rank_of_induced_id {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (row : Fin k → Fin n) (col : Fin k → Fin n)
    (hid : ∀ a b : Fin k, M (row a) (col b) = if a = b then 1 else 0) :
    k ≤ M.rank := by
  have hsub : M.submatrix row col = (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext a b; simp [Matrix.submatrix_apply, Matrix.one_apply, hid]
  have h1 : k = (1 : Matrix (Fin k) (Fin k) ℝ).rank := by
    rw [Matrix.rank_one, Fintype.card_fin]
  rw [h1, ← hsub]
  exact rank_submatrix_le M row col

/-- **Lemma 4.1 (Gavinsky–Lovett)**: If `M ∈ {0, 1}^{n × n}` has `M.rank ≤ r` (`r ≥ 1`, `n ≥ 1`)
and `density M ≤ 1 / (8 * r)`, then there exist `X₀, Y₀ ⊆ Fin n` with
`4 * X₀.card ≥ n`, `4 * Y₀.card ≥ n`, and `∀ i ∈ X₀, ∀ j ∈ Y₀, M i j = 0`. -/
theorem exists_zero_submatrix_of_low_density {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (M : Matrix (Fin n) (Fin n) ℝ) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrank : M.rank ≤ r)
    (hdens : density M ≤ (1 : ℝ) / (8 * (r : ℝ))) :
    ∃ (X₀ Y₀ : Finset (Fin n)),
      n ≤ 4 * X₀.card ∧ n ≤ 4 * Y₀.card ∧ ∀ i ∈ X₀, ∀ j ∈ Y₀, M i j = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hM_nonneg : ∀ i j, 0 ≤ M i j := fun i j => by rcases h01 i j with h | h <;> linarith
  have hsum_le : ∑ i, ∑ j, M i j ≤ (n : ℝ) * (n : ℝ) / (8 * (r : ℝ)) := by
    unfold density at hdens
    have hne0 : n * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hn) (Nat.ne_of_gt hn)
    simp only [Fintype.card_fin, hne0, ↓reduceIte] at hdens
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdens
    rw [le_div_iff₀ (by positivity)]
    linarith
  let Rlow : Finset (Fin n) := Finset.univ.filter (fun i => ∑ j, M i j ≤ (n : ℝ) / (4 * (r : ℝ)))
  let Clow : Finset (Fin n) := Finset.univ.filter (fun j => ∑ i, M i j ≤ (n : ℝ) / (4 * (r : ℝ)))
  have hRlow_card : (n : ℝ) / 2 ≤ Rlow.card := by
    have hcompl : (Rlowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) ≤ ∑ i, ∑ j, M i j := by
      calc (Rlowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ)))
          = ∑ _i ∈ Rlowᶜ, ((n : ℝ) / (4 * (r : ℝ))) := by simp
        _ ≤ ∑ i ∈ Rlowᶜ, ∑ j, M i j := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [Finset.mem_compl, Rlow, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hi
            exact hi.le
        _ ≤ ∑ i : Fin n, ∑ j, M i j :=
            Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hM_nonneg i j
    have hcc : (Rlowᶜ.card : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : (Rlowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) ≤
          ((n : ℝ) / 2) * ((n : ℝ) / (4 * (r : ℝ))) := by
        calc (Rlowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ)))
            ≤ (n : ℝ) * (n : ℝ) / (8 * (r : ℝ)) := hcompl.trans hsum_le
          _ = ((n : ℝ) / 2) * ((n : ℝ) / (4 * (r : ℝ))) := by ring
      exact le_of_mul_le_mul_right h1 (by positivity)
    have htot : (Rlow.card : ℝ) + (Rlowᶜ.card : ℝ) = (n : ℝ) := by
      have := Finset.card_add_card_compl Rlow
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    linarith
  have hClow_card : (n : ℝ) / 2 ≤ Clow.card := by
    have hcompl : (Clowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) ≤ ∑ j, ∑ i, M i j := by
      calc (Clowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ)))
          = ∑ _j ∈ Clowᶜ, ((n : ℝ) / (4 * (r : ℝ))) := by simp
        _ ≤ ∑ j ∈ Clowᶜ, ∑ i, M i j := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Finset.mem_compl, Clow, Finset.mem_filter, Finset.mem_univ, true_and,
              not_le] at hj
            exact hj.le
        _ ≤ ∑ j : Fin n, ∑ i, M i j :=
            Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun i _ => hM_nonneg i j
    have hsum_swap : ∑ j, ∑ i, M i j = ∑ i, ∑ j, M i j := Finset.sum_comm
    have hcc : (Clowᶜ.card : ℝ) ≤ (n : ℝ) / 2 := by
      have h1 : (Clowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) ≤
          ((n : ℝ) / 2) * ((n : ℝ) / (4 * (r : ℝ))) := by
        calc (Clowᶜ.card : ℝ) * ((n : ℝ) / (4 * (r : ℝ)))
            ≤ (n : ℝ) * (n : ℝ) / (8 * (r : ℝ)) := by rw [hsum_swap] at hcompl; exact hcompl.trans hsum_le
          _ = ((n : ℝ) / 2) * ((n : ℝ) / (4 * (r : ℝ))) := by ring
      exact le_of_mul_le_mul_right h1 (by positivity)
    have htot : (Clow.card : ℝ) + (Clowᶜ.card : ℝ) = (n : ℝ) := by
      have := Finset.card_add_card_compl Clow
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    linarith
  -- Greedy induction: if no large zero submatrix exists, we can build an induced I_t for any t ≤ r + 1
  by_contra hno
  push Not at hno
  have hbuild : ∀ t : ℕ, t ≤ r + 1 →
      ∃ (row col : Fin t → Fin n),
        (∀ a, row a ∈ Rlow) ∧ (∀ b, col b ∈ Clow) ∧
        (∀ a b, M (row a) (col b) = if a = b then 1 else 0) := by
    intro t ht
    induction t with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun b => b.elim0, fun a => a.elim0⟩
    | succ t ih =>
      obtain ⟨row, col, hrow_mem, hcol_mem, hid⟩ := ih (by omega)
      have ht_le_r : t ≤ r := by omega
      let At : Finset (Fin n) := Rlow.filter (fun i => ∀ s : Fin t, M i (col s) = 0)
      let Bt : Finset (Fin n) := Clow.filter (fun j => ∀ s : Fin t, M (row s) j = 0)
      have hAt_card : n ≤ 4 * At.card := by
        have hbad : (Rlow \ At).card ≤ ∑ s : Fin t, (Finset.univ.filter (fun i => M i (col s) = 1)).card := by
          calc (Rlow \ At).card
              ≤ (Finset.univ.biUnion (fun s : Fin t =>
                  Finset.univ.filter (fun i => M i (col s) = 1))).card := by
                apply Finset.card_le_card
                intro i hi
                simp only [Finset.mem_sdiff, At, Finset.mem_filter, not_and, not_forall] at hi
                obtain ⟨s, hs⟩ := hi.2 hi.1
                rw [Finset.mem_biUnion]
                refine ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                rcases h01 i (col s) with h0 | h1
                · exact (hs h0).elim
                · exact h1
            _ ≤ ∑ s : Fin t, (Finset.univ.filter (fun i => M i (col s) = 1)).card :=
                Finset.card_biUnion_le
        have hcol_card : ∀ s : Fin t,
            ((Finset.univ.filter (fun i => M i (col s) = 1)).card : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) := by
          intro s
          have h1 : ((Finset.univ.filter (fun i => M i (col s) = 1)).card : ℝ) = ∑ i, M i (col s) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases h01 i (col s) with h | h <;> simp [h]
          rw [h1]
          exact (Finset.mem_filter.mp (hcol_mem s)).2
        have hbad_r : ((Rlow \ At).card : ℝ) ≤ (t : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by
          calc ((Rlow \ At).card : ℝ)
              ≤ ∑ s : Fin t, ((Finset.univ.filter (fun i => M i (col s) = 1)).card : ℝ) := by
                exact_mod_cast hbad
            _ ≤ ∑ _s : Fin t, ((n : ℝ) / (4 * (r : ℝ))) := Finset.sum_le_sum fun s _ => hcol_card s
            _ = (t : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by simp
        have hbad_quarter : ((Rlow \ At).card : ℝ) ≤ (n : ℝ) / 4 := by
          have ht_r : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht_le_r
          calc ((Rlow \ At).card : ℝ)
              ≤ (t : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := hbad_r
            _ ≤ (r : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) :=
                mul_le_mul_of_nonneg_right ht_r (by positivity)
            _ = (n : ℝ) / 4 := by field_simp [ne_of_gt hr_pos]
        have hsub : At ⊆ Rlow := Finset.filter_subset _ _
        have hcard_eq : (At.card : ℝ) + ((Rlow \ At).card : ℝ) = (Rlow.card : ℝ) := by
          have := Finset.card_sdiff_add_card_eq_card hsub
          exact_mod_cast (by omega : At.card + (Rlow \ At).card = Rlow.card)
        have hAt_r : (n : ℝ) ≤ 4 * (At.card : ℝ) := by linarith
        exact_mod_cast hAt_r
      have hBt_card : n ≤ 4 * Bt.card := by
        have hbad : (Clow \ Bt).card ≤ ∑ s : Fin t, (Finset.univ.filter (fun j => M (row s) j = 1)).card := by
          calc (Clow \ Bt).card
              ≤ (Finset.univ.biUnion (fun s : Fin t =>
                  Finset.univ.filter (fun j => M (row s) j = 1))).card := by
                apply Finset.card_le_card
                intro j hj
                simp only [Finset.mem_sdiff, Bt, Finset.mem_filter, not_and, not_forall] at hj
                obtain ⟨s, hs⟩ := hj.2 hj.1
                rw [Finset.mem_biUnion]
                refine ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                rcases h01 (row s) j with h0 | h1
                · exact (hs h0).elim
                · exact h1
            _ ≤ ∑ s : Fin t, (Finset.univ.filter (fun j => M (row s) j = 1)).card :=
                Finset.card_biUnion_le
        have hrow_card : ∀ s : Fin t,
            ((Finset.univ.filter (fun j => M (row s) j = 1)).card : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) := by
          intro s
          have h1 : ((Finset.univ.filter (fun j => M (row s) j = 1)).card : ℝ) = ∑ j, M (row s) j := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases h01 (row s) j with h | h <;> simp [h]
          rw [h1]
          exact (Finset.mem_filter.mp (hrow_mem s)).2
        have hbad_r : ((Clow \ Bt).card : ℝ) ≤ (t : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by
          calc ((Clow \ Bt).card : ℝ)
              ≤ ∑ s : Fin t, ((Finset.univ.filter (fun j => M (row s) j = 1)).card : ℝ) := by
                exact_mod_cast hbad
            _ ≤ ∑ _s : Fin t, ((n : ℝ) / (4 * (r : ℝ))) := Finset.sum_le_sum fun s _ => hrow_card s
            _ = (t : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := by simp
        have hbad_quarter : ((Clow \ Bt).card : ℝ) ≤ (n : ℝ) / 4 := by
          have ht_r : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht_le_r
          calc ((Clow \ Bt).card : ℝ)
              ≤ (t : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) := hbad_r
            _ ≤ (r : ℝ) * ((n : ℝ) / (4 * (r : ℝ))) :=
                mul_le_mul_of_nonneg_right ht_r (by positivity)
            _ = (n : ℝ) / 4 := by field_simp [ne_of_gt hr_pos]
        have hsub : Bt ⊆ Clow := Finset.filter_subset _ _
        have hcard_eq : (Bt.card : ℝ) + ((Clow \ Bt).card : ℝ) = (Clow.card : ℝ) := by
          have := Finset.card_sdiff_add_card_eq_card hsub
          exact_mod_cast (by omega : Bt.card + (Clow \ Bt).card = Clow.card)
        have hBt_r : (n : ℝ) ≤ 4 * (Bt.card : ℝ) := by linarith
        exact_mod_cast hBt_r
      -- Since no large zero submatrix exists, M must have a 1 in At × Bt
      obtain ⟨i₀, hi₀, j₀, hj₀, hne0⟩ := hno At Bt hAt_card hBt_card
      have hM1 : M i₀ j₀ = 1 := by
        rcases h01 i₀ j₀ with h0 | h1
        · exact (hne0 h0).elim
        · exact h1
      refine ⟨Fin.snoc row i₀, Fin.snoc col j₀, ?_, ?_, ?_⟩
      · intro a; refine Fin.lastCases ?_ ?_ a
        · simpa using (Finset.mem_filter.mp hi₀).1
        · intro s; simpa using hrow_mem s
      · intro b; refine Fin.lastCases ?_ ?_ b
        · simpa using (Finset.mem_filter.mp hj₀).1
        · intro s; simpa using hcol_mem s
      · intro a b
        refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
        · simp [hM1]
        · intro s
          have hne : Fin.last t ≠ s.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last s)
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          exact (Finset.mem_filter.mp hi₀).2 s
        · intro s
          have hne : s.castSucc ≠ Fin.last t := Fin.ne_of_lt (Fin.castSucc_lt_last s)
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hne, ↓reduceIte]
          exact (Finset.mem_filter.mp hj₀).2 s
        · intro s₁ s₂
          simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hid s₂ s₁
  obtain ⟨row, col, _, _, hid⟩ := hbuild (r + 1) le_rfl
  have hle := card_le_rank_of_induced_id M row col hid
  omega

/-- Helper: extract a square submatrix indexed by `Fin k` from `X, Y : Finset (Fin n)` of card `k`. -/
private lemma exists_submatrix_fin {n k : ℕ} (X Y : Finset (Fin n))
    (hX : X.card = k) (hY : Y.card = k) :
    ∃ (f g : Fin k → Fin n),
      Function.Injective f ∧ Function.Injective g ∧
      (∀ i, f i ∈ X) ∧ (∀ j, g j ∈ Y) ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ,
        ∑ i : Fin k, ∑ j : Fin k, M (f i) (g j) = ∑ i ∈ X, ∑ j ∈ Y, M i j := by
  let eX : Fin k ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])).symm
  let eY : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])).symm
  refine ⟨fun i => (eX i).1, fun j => (eY j).1, ?_, ?_, fun i => (eX i).2, fun j => (eY j).2, ?_⟩
  · intro i₁ i₂ h; exact eX.injective (Subtype.ext h)
  · intro j₁ j₂ h; exact eY.injective (Subtype.ext h)
  · intro M
    calc ∑ i : Fin k, ∑ j : Fin k, M (eX i).1 (eY j).1
        = ∑ x : X, ∑ y : Y, M x.1 y.1 := by
          rw [Equiv.sum_comp eX (fun x => ∑ j : Fin k, M x.1 (eY j).1)]
          refine Finset.sum_congr rfl fun x _ => Equiv.sum_comp eY (fun y => M x.1 y.1)
      _ = ∑ i ∈ X, ∑ j ∈ Y, M i j := by
          rw [Finset.sum_coe_sort X (fun i => ∑ y : Y, M i y.1)]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort Y (fun j => M i j)

/-- **Theorem 4.2 (Iterated Halving on `(2^K * s) × (2^K * s)` Matrices)**:
Let `K = 10000000 * (Nat.sqrt r + 1)`. Every `(2^K * s) × (2^K * s)` `{0, 1}`-matrix `M`
with `M.rank ≤ r` (`r ≥ 1, s ≥ 1`) and `density M ≤ 1 / 2` contains an all-zero submatrix
`X₀ × Y₀` with `4 * X₀.card ≥ s` and `4 * Y₀.card ≥ s`. -/
theorem exists_zero_submatrix_pow_two {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (M : Matrix (Fin (2 ^ (10000000 * (Nat.sqrt r + 1)) * s))
                (Fin (2 ^ (10000000 * (Nat.sqrt r + 1)) * s)) ℝ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hrank : M.rank ≤ r)
    (hdens : density M ≤ (1 / 2 : ℝ)) :
    ∃ (X₀ Y₀ : Finset (Fin (2 ^ (10000000 * (Nat.sqrt r + 1)) * s))),
      s ≤ 4 * X₀.card ∧ s ≤ 4 * Y₀.card ∧ ∀ i ∈ X₀, ∀ j ∈ Y₀, M i j = 0 := by
  let K : ℕ := 10000000 * (Nat.sqrt r + 1)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  -- Induction on remaining steps t ≤ K:
  -- For any t ≤ K and any (2^t * s) × (2^t * s) matrix N with rank ≤ r and √(density N) ≤ t / (9360000 * √r),
  -- N contains an all-zero submatrix of size ≥ s/4 × s/4.
  have hind : ∀ (t : ℕ) (N : Matrix (Fin (2 ^ t * s)) (Fin (2 ^ t * s)) ℝ),
      (∀ i j, N i j = 0 ∨ N i j = 1) →
      N.rank ≤ r →
      density N ≤ (1 / 2 : ℝ) →
      Real.sqrt (density N) < ((t + 1 : ℕ) : ℝ) / (9360000 * Real.sqrt r) →
      ∃ (X₀ Y₀ : Finset (Fin (2 ^ t * s))),
        s ≤ 4 * X₀.card ∧ s ≤ 4 * Y₀.card ∧ ∀ i ∈ X₀, ∀ j ∈ Y₀, N i j = 0 := by
    intro t
    induction t with
    | zero =>
      intro N hN01 hNrank hNdens hNsqrt
      -- Wait: at t = 0, √(density N) < 1 / (9360000 * √r), so density N < 1 / (8 * r)
      have hden_nonneg : 0 ≤ density N := by
        unfold density
        split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
            rcases hN01 i j with h | h <;> linarith) (by positivity)
      have hlow : density N ≤ (1 : ℝ) / (8 * (r : ℝ)) := by
        have hsq : density N < (1 / (9360000 * Real.sqrt r)) ^ 2 := by
          have h1 : Real.sqrt (density N) < 1 / (9360000 * Real.sqrt r) := by simpa using hNsqrt
          have h2 : (Real.sqrt (density N)) ^ 2 < (1 / (9360000 * Real.sqrt r)) ^ 2 :=
            sq_lt_sq' (by linarith [Real.sqrt_nonneg (density N)]) h1
          rwa [Real.sq_sqrt hden_nonneg] at h2
        have hle : (1 / (9360000 * Real.sqrt r)) ^ 2 ≤ (1 : ℝ) / (8 * (r : ℝ)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hr_pos.le,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hpos : 0 < 2 ^ 0 * s := by simpa using hs
      obtain ⟨X₀, Y₀, hX, hY, hZ⟩ :=
        exists_zero_submatrix_of_low_density hpos hr N hN01 hNrank hlow
      exact ⟨X₀, Y₀, by simpa using hX, by simpa using hY, hZ⟩
    | succ t ih =>
      intro N hN01 hNrank hNdens hNsqrt
      by_cases hlow : density N ≤ (1 : ℝ) / (8 * (r : ℝ))
      · have hpos : 0 < 2 ^ (t + 1) * s := Nat.mul_pos (pow_pos (by norm_num) _) hs
        obtain ⟨X₀, Y₀, hX, hY, hZ⟩ :=
          exists_zero_submatrix_of_low_density hpos hr N hN01 hNrank hlow
        have hs_le : s ≤ 2 ^ (t + 1) * s := Nat.le_mul_of_pos_left s (pow_pos (by norm_num) _)
        exact ⟨X₀, Y₀, hs_le.trans hX, hs_le.trans hY, hZ⟩
      · push Not at hlow
        let a : ℕ := 2 ^ t * s
        have ha : 0 < a := Nat.mul_pos (pow_pos (by norm_num) _) hs
        have hdim : 2 ^ (t + 1) * s = 2 * a := by
          dsimp [a]; rw [pow_succ]; ring
        let e : Fin (2 * a) ≃ Fin (2 ^ (t + 1) * s) := finCongr hdim.symm
        let N_eq : Matrix (Fin (2 * a)) (Fin (2 * a)) ℝ := N.submatrix e e
        have hNeq_01 : ∀ i j, N_eq i j = 0 ∨ N_eq i j = 1 := fun i j => hN01 (e i) (e j)
        have hNeq_rank : N_eq.rank ≤ r := (rank_submatrix_le N e e).trans hNrank
        have hNeq_dens : density N_eq = density N := by
          unfold density
          have hne1 : (2 * a) * (2 * a) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
          have hne2 : (2 ^ (t + 1) * s) * (2 ^ (t + 1) * s) ≠ 0 := by rw [hdim]; exact hne1
          simp only [Fintype.card_fin, hne1, hne2, ↓reduceIte]
          congr 1
          · dsimp only [N_eq, Matrix.submatrix_apply]
            rw [Equiv.sum_comp e (fun i => ∑ j, N i (e j))]
            exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun j => N i j)
          · rw [hdim]
        obtain ⟨X₁, Y₁, hX₁c, hY₁c, hdrop⟩ :=
          exists_half_submatrix_density_drop ha hr N_eq hNeq_01 hNeq_rank
            (by rw [hNeq_dens]; exact hlow.le) (by rw [hNeq_dens]; exact hNdens)
        obtain ⟨f, g, hf_inj, hg_inj, hf_mem, hg_mem, hsum_eq⟩ :=
          exists_submatrix_fin X₁ Y₁ hX₁c hY₁c
        let N' : Matrix (Fin a) (Fin a) ℝ := N_eq.submatrix f g
        have hN'_01 : ∀ i j, N' i j = 0 ∨ N' i j = 1 := fun i j => hNeq_01 (f i) (g j)
        have hN'_rank : N'.rank ≤ r := (rank_submatrix_le N_eq f g).trans hNeq_rank
        have hN'_dens_eq : density N' = (∑ i ∈ X₁, ∑ j ∈ Y₁, N_eq i j) / ((a : ℝ) * (a : ℝ)) := by
          unfold density
          have hne0 : a * a ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt ha) (Nat.ne_of_gt ha)
          simp only [Fintype.card_fin, hne0, ↓reduceIte]
          congr 1
          exact hsum_eq N_eq
        have hN'_dens_le : density N' ≤
            density N - Real.sqrt (density N) / (4680000 * Real.sqrt r) := by
          rw [hN'_dens_eq, ← hNeq_dens]; exact hdrop
        have hN'_dens_half : density N' ≤ (1 / 2 : ℝ) := by
          have hpos : 0 ≤ Real.sqrt (density N) / (4680000 * Real.sqrt r) := by positivity
          linarith
        have hN'_nonneg : 0 ≤ density N' := by
          unfold density; split_ifs
          · exact le_rfl
          · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
              rcases hN'_01 i j with h | h <;> linarith) (by positivity)
        have hN_pos : 0 < density N := lt_of_lt_of_le (by positivity) hlow.le
        have hsqrt_drop : Real.sqrt (density N') ≤
            Real.sqrt (density N) - 1 / (9360000 * Real.sqrt r) := by
          have h1 : Real.sqrt (density N) ^ 2 - Real.sqrt (density N') ^ 2 ≥
              Real.sqrt (density N) / (4680000 * Real.sqrt r) := by
            rw [Real.sq_sqrt hN_pos.le, Real.sq_sqrt hN'_nonneg]; linarith
          have hle_sqrt : Real.sqrt (density N') ≤ Real.sqrt (density N) :=
            Real.sqrt_le_sqrt (by
              have : 0 ≤ Real.sqrt (density N) / (4680000 * Real.sqrt r) := by positivity
              linarith)
          have hsum_pos : 0 < Real.sqrt (density N) + Real.sqrt (density N') := by
            linarith [Real.sqrt_pos.mpr hN_pos, Real.sqrt_nonneg (density N')]
          have hsum_le : Real.sqrt (density N) + Real.sqrt (density N') ≤ 2 * Real.sqrt (density N) := by
            linarith
          have hdiff : (Real.sqrt (density N) - Real.sqrt (density N')) *
              (Real.sqrt (density N) + Real.sqrt (density N')) =
              Real.sqrt (density N) ^ 2 - Real.sqrt (density N') ^ 2 := by ring
          have hstep : (1 / (9360000 * Real.sqrt r)) * (2 * Real.sqrt (density N)) =
              Real.sqrt (density N) / (4680000 * Real.sqrt r) := by ring
          have hge : 1 / (9360000 * Real.sqrt r) ≤
              Real.sqrt (density N) - Real.sqrt (density N') := by
            have hmul : (1 / (9360000 * Real.sqrt r)) *
                (Real.sqrt (density N) + Real.sqrt (density N')) ≤
                (Real.sqrt (density N) - Real.sqrt (density N')) *
                (Real.sqrt (density N) + Real.sqrt (density N')) := by
              calc (1 / (9360000 * Real.sqrt r)) *
                    (Real.sqrt (density N) + Real.sqrt (density N'))
                  ≤ (1 / (9360000 * Real.sqrt r)) * (2 * Real.sqrt (density N)) :=
                    mul_le_mul_of_nonneg_left hsum_le (by positivity)
                _ = Real.sqrt (density N) / (4680000 * Real.sqrt r) := hstep
                _ ≤ Real.sqrt (density N) ^ 2 - Real.sqrt (density N') ^ 2 := h1
                _ = (Real.sqrt (density N) - Real.sqrt (density N')) *
                    (Real.sqrt (density N) + Real.sqrt (density N')) := hdiff.symm
            exact le_of_mul_le_mul_right hmul hsum_pos
          linarith
        have hN'_sqrt : Real.sqrt (density N') < ((t + 1 : ℕ) : ℝ) / (9360000 * Real.sqrt r) := by
          have hstep : ((t + 2 : ℕ) : ℝ) / (9360000 * Real.sqrt r) - 1 / (9360000 * Real.sqrt r) =
              ((t + 1 : ℕ) : ℝ) / (9360000 * Real.sqrt r) := by
            push_cast; ring
          linarith
        obtain ⟨X', Y', hX'c, hY'c, hZ'⟩ := ih N' hN'_01 hN'_rank hN'_dens_half hN'_sqrt
        -- Lift X', Y' back to Fin (2^(t+1) * s) via e ∘ f and e ∘ g
        refine ⟨X'.image (fun i => e (f i)), Y'.image (fun j => e (g j)), ?_, ?_, ?_⟩
        · change s ≤ 4 * (X'.image (e ∘ f)).card
          rw [Finset.card_image_of_injective X' (e.injective.comp hf_inj)]; exact hX'c
        · change s ≤ 4 * (Y'.image (e ∘ g)).card
          rw [Finset.card_image_of_injective Y' (e.injective.comp hg_inj)]; exact hY'c
        · intro i hi j hj
          rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
          rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
          exact hZ' i' hi' j' hj'
  -- Check initial condition √(density M) < (K + 1) / (9360000 * √r)
  have hinit : Real.sqrt (density M) < ((K + 1 : ℕ) : ℝ) / (9360000 * Real.sqrt r) := by
    have hsqrt_le_one : Real.sqrt (density M) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hnat_sqrt : Real.sqrt r < (Nat.sqrt r + 1 : ℕ) := by
      have hlt : r < (Nat.sqrt r + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt r; nlinarith
      have hlt_r : (r : ℝ) < ((Nat.sqrt r + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hlt
      calc Real.sqrt r < Real.sqrt (((Nat.sqrt r + 1 : ℕ) : ℝ) ^ 2) :=
            Real.sqrt_lt_sqrt hr_pos.le hlt_r
        _ = ((Nat.sqrt r + 1 : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
    have hK_gt : 9360000 * Real.sqrt r < ((K + 1 : ℕ) : ℝ) := by
      have hK_eq : ((K + 1 : ℕ) : ℝ) = 10000000 * ((Nat.sqrt r + 1 : ℕ) : ℝ) + 1 := by
        dsimp [K]; push_cast; ring
      rw [hK_eq]
      nlinarith
    have hgt1 : 1 < ((K + 1 : ℕ) : ℝ) / (9360000 * Real.sqrt r) := by
      rw [one_lt_div (by positivity)]
      exact hK_gt
    linarith
  exact hind K M h01 hrank hdens hinit

/-- **Theorem 1.1 (Sudakov–Tomon)**: For any finite nonempty types `X, Y` and Boolean function
`f : X → Y → Bool` with `r = (Matrix.of fun x y => if f x y then 1 else 0).rank`, there exists a
monochromatic subrectangle `X₀ × Y₀` with `4 * 2^K * X₀.card ≥ Fintype.card X` and
`4 * 2^K * Y₀.card ≥ Fintype.card Y`, where `K = 10000000 * (Nat.sqrt (r + 1) + 1)`. -/
theorem exists_monochromatic_subrectangle {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (f : X → Y → Bool) :
    let r := (Matrix.of (fun x y => if f x y then (1 : ℝ) else 0)).rank
    let K := 10000000 * (Nat.sqrt (r + 1) + 1)
    ∃ (X₀ : Finset X) (Y₀ : Finset Y) (b : Bool),
      Fintype.card X ≤ 4 * 2 ^ K * X₀.card ∧
      Fintype.card Y ≤ 4 * 2 ^ K * Y₀.card ∧
      ∀ x ∈ X₀, ∀ y ∈ Y₀, f x y = b := by
  intro r K
  let Mf : Matrix X Y ℝ := Matrix.of fun x y => if f x y then 1 else 0
  let Mnot : Matrix X Y ℝ := Matrix.of fun x y => if !f x y then 1 else 0
  -- Choose b ∈ {false, true} so the matrix of (f x y ≠ b) has density ≤ 1 / 2 and rank ≤ r + 1
  have hsum_compl : density Mf + density Mnot = 1 := by
    unfold density
    have hne0 : Fintype.card X * Fintype.card Y ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt hX) (Nat.ne_of_gt hY)
    simp only [hne0, ↓reduceIte]
    rw [← add_div, ← Finset.sum_add_distrib]
    have h1 : ∀ x : X, (∑ y : Y, Mf x y) + (∑ y : Y, Mnot x y) = (Fintype.card Y : ℝ) := by
      intro x
      rw [← Finset.sum_add_distrib]
      trans ∑ _y : Y, (1 : ℝ)
      · refine Finset.sum_congr rfl fun y _ => by cases hxy : f x y <;> simp [hxy, Mf, Mnot]
      · simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≠ 0 := by positivity
    exact div_self hpos
  have hrank_not : Mnot.rank ≤ r + 1 := by
    let J : Matrix X Y ℝ := Matrix.of fun _ _ => 1
    have hJeq : Mnot = J - Mf := by
      ext x y; cases hxy : f x y <;> simp [hxy, Mnot, Mf, J]
    have hJrank : J.rank ≤ 1 := by
      unfold Matrix.rank
      let L : ℝ →ₗ[ℝ] (X → ℝ) := LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (fun _ : X => (1 : ℝ))
      have hle : LinearMap.range J.mulVecLin ≤ LinearMap.range L := by
        rintro _ ⟨v, rfl⟩
        refine ⟨∑ y : Y, v y, ?_⟩
        ext x
        simp [L, J, Matrix.mulVec, dotProduct]
      calc Module.finrank ℝ (LinearMap.range J.mulVecLin)
          ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
        _ ≤ Module.finrank ℝ ℝ := LinearMap.finrank_range_le L
        _ = 1 := Module.finrank_self ℝ
    have hsub : (J - Mf).rank ≤ J.rank + Mf.rank := by
      unfold Matrix.rank
      have hneg : (-Mf).mulVecLin = -Mf.mulVecLin := by
        ext v x; simp
      rw [sub_eq_add_neg, Matrix.mulVecLin_add, hneg]
      have h1 := Submodule.finrank_mono (LinearMap.range_add_le J.mulVecLin (-Mf.mulVecLin))
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range J.mulVecLin) (LinearMap.range (-Mf.mulVecLin))
      rw [LinearMap.range_neg] at h1 h2
      omega
    have hMf_eq : Mf.rank = r := rfl
    rw [hJeq]; omega
  -- Pick g : X → Y → Bool and b : Bool such that g x y = false ↔ f x y = b,
  -- density (Mg) ≤ 1/2, and Mg.rank ≤ r + 1.
  have hchoose : ∃ (b : Bool) (g : X → Y → Bool),
      (∀ x y, g x y = false → f x y = b) ∧
      (Matrix.of (fun x y => if g x y then (1 : ℝ) else 0)).rank ≤ r + 1 ∧
      density (Matrix.of (fun x y => if g x y then (1 : ℝ) else 0)) ≤ (1 / 2 : ℝ) := by
    rcases le_total (density Mf) (1 / 2 : ℝ) with hle | hge
    · exact ⟨false, f, fun _ _ h => h, Nat.le_succ r, hle⟩
    · refine ⟨true, fun x y => !f x y, ?_, hrank_not, by linarith⟩
      intro x y h; cases hxy : f x y <;> simp [hxy] at h ⊢
  obtain ⟨b, g, hgb, hgrank, hgdens⟩ := hchoose
  let Mg : Matrix X Y ℝ := Matrix.of fun x y => if g x y then 1 else 0
  let m := Fintype.card X
  let n := Fintype.card Y
  let eX : Fin m ≃ X := (Fintype.equivFin X).symm
  let eY : Fin n ≃ Y := (Fintype.equivFin Y).symm
  let s : ℕ := 4 * m * n
  have hs : 0 < s := by dsimp [s]; positivity
  let N : ℕ := 2 ^ K * s
  let projX : Fin N → X := fun i => eX ⟨i.val % m, Nat.mod_lt _ hX⟩
  let projY : Fin N → Y := fun j => eY ⟨j.val % n, Nat.mod_lt _ hY⟩
  let Mbig : Matrix (Fin N) (Fin N) ℝ := Mg.submatrix projX projY
  have hMbig_01 : ∀ i j, Mbig i j = 0 ∨ Mbig i j = 1 := by
    intro i j; dsimp [Mbig, Mg]; cases g (projX i) (projY j) <;> simp
  have hMbig_rank : Mbig.rank ≤ r + 1 := (rank_submatrix_le Mg projX projY).trans hgrank
  -- Every fiber of projX has cardinality 2^K * 4 * n, and every fiber of projY has cardinality 2^K * 4 * m
  have hfiberX : ∀ x : X, (Finset.univ.filter (fun i : Fin N => projX i = x)).card = 2 ^ K * 4 * n := by
    intro x
    let idx := eX.symm x
    have hbij : (Finset.univ.filter (fun i : Fin N => projX i = x)).card =
        (Finset.univ : Finset (Fin (2 ^ K * 4 * n))).card := by
      refine Finset.card_bij
        (fun i _ => ⟨i.val / m, ?_⟩) ?_ ?_ ?_
      · have hi : i.val < 2 ^ K * (4 * m * n) := i.isLt
        have hmul : 2 ^ K * (4 * m * n) = m * (2 ^ K * 4 * n) := by
          generalize (2 ^ K) = p; ring
        rw [hmul] at hi
        exact Nat.div_lt_of_lt_mul hi
      · intro i _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hmod1 : i₁.val % m = idx.val := by
          have := congr_arg eX.symm hi₁
          simp only [projX, Equiv.symm_apply_apply] at this
          exact congr_arg Fin.val this
        have hmod2 : i₂.val % m = idx.val := by
          have := congr_arg eX.symm hi₂
          simp only [projX, Equiv.symm_apply_apply] at this
          exact congr_arg Fin.val this
        have hdiv : i₁.val / m = i₂.val / m := congr_arg Fin.val heq
        apply Fin.ext
        have hd1 := Nat.div_add_mod i₁.val m
        have hd2 := Nat.div_add_mod i₂.val m
        rw [hdiv, hmod1] at hd1
        rw [hmod2] at hd2
        omega
      · intro q _
        have hlt : q.val * m + idx.val < N := by
          have hq : q.val + 1 ≤ 2 ^ K * 4 * n := q.isLt
          have hidx : idx.val < m := idx.isLt
          have hN : N = (2 ^ K * 4 * n) * m := by
            dsimp [N, s]; generalize (2 ^ K) = p; ring
          rw [hN]
          calc q.val * m + idx.val < q.val * m + m := Nat.add_lt_add_left hidx _
            _ = (q.val + 1) * m := by ring
            _ ≤ (2 ^ K * 4 * n) * m := Nat.mul_le_mul_right m hq
        refine ⟨⟨q.val * m + idx.val, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, projX]
          have hmod : (q.val * m + idx.val) % m = idx.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.isLt]
          have hfin : (⟨(q.val * m + idx.val) % m, Nat.mod_lt _ hX⟩ : Fin m) = idx :=
            Fin.ext hmod
          rw [hfin]; exact eX.apply_symm_apply x
        · apply Fin.ext
          change (q.val * m + idx.val) / m = q.val
          rw [Nat.mul_comm q.val m, Nat.mul_add_div hX, Nat.div_eq_of_lt idx.isLt, add_zero]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hfiberY : ∀ y : Y, (Finset.univ.filter (fun j : Fin N => projY j = y)).card = 2 ^ K * 4 * m := by
    intro y
    let idx := eY.symm y
    have hbij : (Finset.univ.filter (fun j : Fin N => projY j = y)).card =
        (Finset.univ : Finset (Fin (2 ^ K * 4 * m))).card := by
      refine Finset.card_bij
        (fun j _ => ⟨j.val / n, ?_⟩) ?_ ?_ ?_
      · have hj : j.val < 2 ^ K * (4 * m * n) := j.isLt
        have hmul : 2 ^ K * (4 * m * n) = n * (2 ^ K * 4 * m) := by
          generalize (2 ^ K) = p; ring
        rw [hmul] at hj
        exact Nat.div_lt_of_lt_mul hj
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have hmod1 : j₁.val % n = idx.val := by
          have := congr_arg eY.symm hj₁
          simp only [projY, Equiv.symm_apply_apply] at this
          exact congr_arg Fin.val this
        have hmod2 : j₂.val % n = idx.val := by
          have := congr_arg eY.symm hj₂
          simp only [projY, Equiv.symm_apply_apply] at this
          exact congr_arg Fin.val this
        have hdiv : j₁.val / n = j₂.val / n := congr_arg Fin.val heq
        apply Fin.ext
        have hd1 := Nat.div_add_mod j₁.val n
        have hd2 := Nat.div_add_mod j₂.val n
        rw [hdiv, hmod1] at hd1
        rw [hmod2] at hd2
        omega
      · intro q _
        have hlt : q.val * n + idx.val < N := by
          have hq : q.val + 1 ≤ 2 ^ K * 4 * m := q.isLt
          have hidx : idx.val < n := idx.isLt
          have hN : N = (2 ^ K * 4 * m) * n := by
            dsimp [N, s]; generalize (2 ^ K) = p; ring
          rw [hN]
          calc q.val * n + idx.val < q.val * n + n := Nat.add_lt_add_left hidx _
            _ = (q.val + 1) * n := by ring
            _ ≤ (2 ^ K * 4 * m) * n := Nat.mul_le_mul_right n hq
        refine ⟨⟨q.val * n + idx.val, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, projY]
          have hmod : (q.val * n + idx.val) % n = idx.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.isLt]
          have hfin : (⟨(q.val * n + idx.val) % n, Nat.mod_lt _ hY⟩ : Fin n) = idx :=
            Fin.ext hmod
          rw [hfin]; exact eY.apply_symm_apply y
        · apply Fin.ext
          change (q.val * n + idx.val) / n = q.val
          rw [Nat.mul_comm q.val n, Nat.mul_add_div hY, Nat.div_eq_of_lt idx.isLt, add_zero]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hMbig_dens : density Mbig = density Mg := by
    have hsum_big : ∑ i : Fin N, ∑ j : Fin N, Mbig i j =
        ((2 ^ K * 4 * n : ℕ) : ℝ) * ((2 ^ K * 4 * m : ℕ) : ℝ) * ∑ x : X, ∑ y : Y, Mg x y := by
      have hinner : ∀ i : Fin N, ∑ j : Fin N, Mg (projX i) (projY j) =
          ((2 ^ K * 4 * m : ℕ) : ℝ) * ∑ y : Y, Mg (projX i) y := by
        intro i
        rw [← Finset.sum_fiberwise_of_maps_to (g := projY) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hconst : ∑ j ∈ Finset.univ.filter (fun j : Fin N => projY j = y),
            Mg (projX i) (projY j) =
            ∑ _j ∈ Finset.univ.filter (fun j : Fin N => projY j = y), Mg (projX i) y :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiberY y]
      calc ∑ i : Fin N, ∑ j : Fin N, Mbig i j
          = ∑ i : Fin N, ((2 ^ K * 4 * m : ℕ) : ℝ) * ∑ y : Y, Mg (projX i) y :=
            Finset.sum_congr rfl fun i _ => hinner i
        _ = ((2 ^ K * 4 * m : ℕ) : ℝ) * ∑ i : Fin N, ∑ y : Y, Mg (projX i) y := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ K * 4 * m : ℕ) : ℝ) *
            (((2 ^ K * 4 * n : ℕ) : ℝ) * ∑ x : X, ∑ y : Y, Mg x y) := by
            congr 1
            rw [← Finset.sum_fiberwise_of_maps_to (g := projX) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin N => projX i = x),
                ∑ y : Y, Mg (projX i) y =
                ∑ _i ∈ Finset.univ.filter (fun i : Fin N => projX i = x), ∑ y : Y, Mg x y :=
              Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiberX x]
        _ = ((2 ^ K * 4 * n : ℕ) : ℝ) * ((2 ^ K * 4 * m : ℕ) : ℝ) * ∑ x : X, ∑ y : Y, Mg x y := by
            ring
    unfold density
    have hneN : N * N ≠ 0 := Nat.mul_ne_zero (by dsimp [N]; positivity) (by dsimp [N]; positivity)
    have hneXY : m * n ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hX) (Nat.ne_of_gt hY)
    simp only [Fintype.card_fin, hneN, ↓reduceIte]
    change (∑ i : Fin N, ∑ j : Fin N, Mbig i j) / ((N : ℝ) * (N : ℝ)) =
      if m * n = 0 then 0 else (∑ x : X, ∑ y : Y, Mg x y) / ((m : ℝ) * (n : ℝ))
    simp only [hneXY, ↓reduceIte]
    rw [hsum_big]
    have hN_cast : (N : ℝ) * (N : ℝ) =
        ((2 ^ K * 4 * n : ℕ) : ℝ) * ((2 ^ K * 4 * m : ℕ) : ℝ) * ((m : ℝ) * (n : ℝ)) := by
      dsimp [N, s]; generalize (2 ^ K) = p; push_cast; ring
    rw [hN_cast]
    have h1 : ((2 ^ K * 4 * n : ℕ) : ℝ) * ((2 ^ K * 4 * m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ h1]
  -- Apply Theorem 4.2 to Mbig!
  obtain ⟨A, B, hAc, hBc, hZbig⟩ :=
    exists_zero_submatrix_pow_two (r := r + 1) (s := s) (Nat.succ_pos r) hs Mbig
      hMbig_01 hMbig_rank (by rw [hMbig_dens]; exact hgdens)
  refine ⟨A.image projX, B.image projY, b, ?_, ?_, ?_⟩
  · -- Pigeonhole on projX: |A| ≤ |A.image projX| * (2^K * 4 * n)
    have hle_A : A.card ≤ (A.image projX).card * (2 ^ K * 4 * n) := by
      calc A.card
          = ∑ x ∈ A.image projX, (A.filter (fun i => projX i = x)).card :=
            Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem projX hi)
        _ ≤ ∑ x ∈ A.image projX, (Finset.univ.filter (fun i : Fin N => projX i = x)).card :=
            Finset.sum_le_sum fun x _ => Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.subset_univ A))
        _ = ∑ _x ∈ A.image projX, (2 ^ K * 4 * n) :=
            Finset.sum_congr rfl fun x _ => hfiberX x
        _ = (A.image projX).card * (2 ^ K * 4 * n) := by simp
    have hAmn : m * n ≤ A.card := by
      have h4 : 4 * (m * n) = 4 * m * n := by ac_rfl
      dsimp [s] at hAc; omega
    have hmul : m * n ≤ (4 * 2 ^ K * (A.image projX).card) * n := by
      have : (A.image projX).card * (2 ^ K * 4 * n) = (4 * 2 ^ K * (A.image projX).card) * n := by
        generalize (2 ^ K) = p; ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul hY
  · -- Pigeonhole on projY: |B| ≤ |B.image projY| * (2^K * 4 * m)
    have hle_B : B.card ≤ (B.image projY).card * (2 ^ K * 4 * m) := by
      calc B.card
          = ∑ y ∈ B.image projY, (B.filter (fun j => projY j = y)).card :=
            Finset.card_eq_sum_card_fiberwise (fun j hj => Finset.mem_image_of_mem projY hj)
        _ ≤ ∑ y ∈ B.image projY, (Finset.univ.filter (fun j : Fin N => projY j = y)).card :=
            Finset.sum_le_sum fun y _ => Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.subset_univ B))
        _ = ∑ _y ∈ B.image projY, (2 ^ K * 4 * m) :=
            Finset.sum_congr rfl fun y _ => hfiberY y
        _ = (B.image projY).card * (2 ^ K * 4 * m) := by simp
    have hBmn : m * n ≤ B.card := by
      have h4 : 4 * (m * n) = 4 * m * n := by ac_rfl
      dsimp [s] at hBc; omega
    have hmul : n * m ≤ (4 * 2 ^ K * (B.image projY).card) * m := by
      have : (B.image projY).card * (2 ^ K * 4 * m) = (4 * 2 ^ K * (B.image projY).card) * m := by
        generalize (2 ^ K) = p; ring
      have hcomm : n * m = m * n := Nat.mul_comm n m
      omega
    exact Nat.le_of_mul_le_mul_right hmul hX
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hzero : Mbig i j = 0 := hZbig i hi j hj
    apply hgb
    dsimp [Mbig, Mg] at hzero
    cases hval : g (projX i) (projY j)
    · rfl
    · simp [hval] at hzero

end LogRankConjecture.Monochromatic
