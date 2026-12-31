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

@[expose] public section

/-!
# Real Grothendieck Inequality (Elementary Finite-Sum Proof)

We give a self-contained, elementary finite-sum proof of the real Grothendieck inequality with
explicit constant `K = 96`, using uniform Rademacher vectors on `Fin d → Bool` and fourth-moment
truncation at threshold `M = 4 √3` (requiring no measure theory or Gaussian integration).
-/

namespace LogRankConjecture.Grothendieck

private def rsign (b : Bool) : ℝ := if b then 1 else -1

private lemma rsign_sq (b : Bool) : rsign b * rsign b = 1 := by
  cases b <;> simp [rsign]

private lemma rsign_not (b : Bool) : rsign (!b) = -rsign b := by
  cases b <;> simp [rsign]

private def flipAt {d : ℕ} (k : Fin d) (ω : Fin d → Bool) : Fin d → Bool :=
  Function.update ω k !(ω k)

private lemma flipAt_involutive {d : ℕ} (k : Fin d) :
    Function.Involutive (flipAt k) := by
  intro ω
  ext i
  by_cases h : i = k
  · subst h; simp [flipAt]
  · simp [flipAt, h]

private lemma sum_flipAt_neg {d : ℕ} (k : Fin d) (g : (Fin d → Bool) → ℝ)
    (hg : ∀ ω, g (flipAt k ω) = -g ω) :
    ∑ ω : Fin d → Bool, g ω = 0 := by
  have hbij : ∑ ω : Fin d → Bool, g (flipAt k ω) = ∑ ω : Fin d → Bool, g ω :=
    Fintype.sum_bijective (flipAt k) (flipAt_involutive k).bijective _ _ (fun _ => rfl)
  have hneg : ∑ ω : Fin d → Bool, g (flipAt k ω) = -∑ ω : Fin d → Bool, g ω := by
    simp_rw [hg, Finset.sum_neg_distrib]
  linarith

private lemma sum_rsign_mul {d : ℕ} (k l : Fin d) :
    ∑ ω : Fin d → Bool, rsign (ω k) * rsign (ω l) =
      if k = l then (Fintype.card (Fin d → Bool) : ℝ) else 0 := by
  split_ifs with h
  · subst h
    simp [rsign_sq]
  · apply sum_flipAt_neg k
    intro ω
    have h1 : flipAt k ω k = !(ω k) := by simp [flipAt]
    have h2 : flipAt k ω l = ω l := by simp [flipAt, Ne.symm h]
    rw [h1, h2, rsign_not]
    ring

private lemma sum_rademacher_inner {d : ℕ} (x y : Fin d → ℝ) :
    (∑ ω : Fin d → Bool, (∑ k, x k * rsign (ω k)) * (∑ l, y l * rsign (ω l))) =
      (Fintype.card (Fin d → Bool) : ℝ) * ∑ k, x k * y k := by
  calc
    ∑ ω : Fin d → Bool, (∑ k, x k * rsign (ω k)) * (∑ l, y l * rsign (ω l))
        = ∑ ω : Fin d → Bool, ∑ k, ∑ l, (x k * y l) * (rsign (ω k) * rsign (ω l)) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, (x k * y l) * ∑ ω : Fin d → Bool, rsign (ω k) * rsign (ω l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ k, ∑ l, (x k * y l) *
          (if k = l then (Fintype.card (Fin d → Bool) : ℝ) else 0) := by
          simp_rw [sum_rsign_mul]
    _ = (Fintype.card (Fin d → Bool) : ℝ) * ∑ k, x k * y k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp [mul_comm]
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma sum_rsign_four_of_odd {d : ℕ} (a b c e : Fin d)
    (hodd : ∃ k : Fin d,
      ((if k = a then 1 else 0) + (if k = b then 1 else 0) +
       (if k = c then 1 else 0) + (if k = e then 1 else 0)) % 2 = 1) :
    ∑ ω : Fin d → Bool, rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e) = 0 := by
  rcases hodd with ⟨k, hk⟩
  apply sum_flipAt_neg k
  intro ω
  have hf : ∀ i : Fin d, rsign (flipAt k ω i) = (if k = i then -1 else 1) * rsign (ω i) := by
    intro i
    by_cases h : i = k
    · subst h; simp [flipAt, rsign_not]
    · have h' : k ≠ i := Ne.symm h
      simp [flipAt, h, h']
  rw [hf a, hf b, hf c, hf e]
  have hprod :
      (if k = a then (-1 : ℝ) else 1) * (if k = b then -1 else 1) *
      (if k = c then -1 else 1) * (if k = e then -1 else 1) = -1 := by
    split_ifs at hk ⊢ <;> norm_num at hk <;> norm_num
  calc
    (if k = a then (-1 : ℝ) else 1) * rsign (ω a) *
      ((if k = b then -1 else 1) * rsign (ω b)) *
      ((if k = c then -1 else 1) * rsign (ω c)) *
      ((if k = e then -1 else 1) * rsign (ω e))
        = ((if k = a then (-1 : ℝ) else 1) * (if k = b then -1 else 1) *
           (if k = c then -1 else 1) * (if k = e then -1 else 1)) *
          (rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e)) := by ring
    _ = -(rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e)) := by
          rw [hprod]; ring

private lemma even_four_cases {d : ℕ} (a b c e : Fin d)
    (h : ¬ ((a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c))) :
    ∃ k : Fin d,
      ((if k = a then 1 else 0) + (if k = b then 1 else 0) +
       (if k = c then 1 else 0) + (if k = e then 1 else 0)) % 2 = 1 := by
  by_cases hab : a = b
  · have hce : c ≠ e := fun hce => h (Or.inl ⟨hab, hce⟩)
    by_cases hac : a = c
    · refine ⟨e, ?_⟩
      have hae : e ≠ a := fun h' => hce (hac.symm.trans h'.symm)
      have hbe : e ≠ b := by rwa [← hab]
      simp [hae, hbe, Ne.symm hce]
    · refine ⟨c, ?_⟩
      have hca : c ≠ a := Ne.symm hac
      have hcb : c ≠ b := by rwa [← hab]
      simp [hca, hcb, hce]
  · by_cases hac : a = c
    · have hbe : b ≠ e := fun hbe => h (Or.inr (Or.inl ⟨hac, hbe⟩))
      by_cases hae : a = e
      · refine ⟨b, ?_⟩
        have hba : b ≠ a := Ne.symm hab
        have hbc : b ≠ c := by rwa [← hac]
        simp [hba, hbc, hbe]
      · refine ⟨b, ?_⟩
        have hba : b ≠ a := Ne.symm hab
        have hbc : b ≠ c := by rwa [← hac]
        simp [hba, hbc, hbe]
    · by_cases hae : a = e
      · have hbc : b ≠ c := fun hbc => h (Or.inr (Or.inr ⟨hae, hbc⟩))
        refine ⟨b, ?_⟩
        have hba : b ≠ a := Ne.symm hab
        have hbe : b ≠ e := by rwa [← hae]
        simp [hba, hbc, hbe]
      · refine ⟨a, ?_⟩
        simp [hab, hac, hae]

private lemma sum_rademacher_fourth_le {d : ℕ} (x : Fin d → ℝ) :
    (∑ ω : Fin d → Bool, (∑ k, x k * rsign (ω k)) ^ 4) ≤
      3 * (Fintype.card (Fin d → Bool) : ℝ) * (∑ k, (x k) ^ 2) ^ 2 := by
  have hexpand :
      ∑ ω : Fin d → Bool, (∑ k, x k * rsign (ω k)) ^ 4 =
        ∑ a, ∑ b, ∑ c, ∑ e, (x a * x b * x c * x e) *
          ∑ ω : Fin d → Bool, rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e) := by
    have hpow : ∀ ω : Fin d → Bool,
        (∑ k, x k * rsign (ω k)) ^ 4 =
          ∑ a, ∑ b, ∑ c, ∑ e,
            (x a * x b * x c * x e) * (rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e)) := by
      intro ω
      have h1 : (∑ k, x k * rsign (ω k)) ^ 4 =
          (∑ a, x a * rsign (ω a)) *
          ((∑ b, x b * rsign (ω b)) *
           ((∑ c, x c * rsign (ω c)) * (∑ e, x e * rsign (ω e)))) := by ring
      rw [h1]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    simp_rw [hpow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  let N : ℝ := (Fintype.card (Fin d → Bool) : ℝ)
  have hterm : ∀ a b c e : Fin d,
      (x a * x b * x c * x e) *
        (∑ ω : Fin d → Bool, rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e)) ≤
      N * ((if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) +
           (if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0) +
           (if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0)) := by
    intro a b c e
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    by_cases hpair : (a = b ∧ c = e) ∨ (a = c ∧ b = e) ∨ (a = e ∧ b = c)
    · have hsum_le :
          ∑ ω : Fin d → Bool, rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e) = N := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : ∀ ω : Fin d → Bool,
              rsign (ω a) * rsign (ω a) * rsign (ω c) * rsign (ω c) = 1 := fun ω => by
            rw [rsign_sq, one_mul, rsign_sq]
          simp [this, N]
        · have : ∀ ω : Fin d → Bool,
              rsign (ω a) * rsign (ω b) * rsign (ω a) * rsign (ω b) = 1 := fun ω => by
            calc rsign (ω a) * rsign (ω b) * rsign (ω a) * rsign (ω b)
                = (rsign (ω a) * rsign (ω a)) * (rsign (ω b) * rsign (ω b)) := by ring
              _ = 1 := by rw [rsign_sq, rsign_sq, mul_one]
          simp [this, N]
        · have : ∀ ω : Fin d → Bool,
              rsign (ω a) * rsign (ω b) * rsign (ω b) * rsign (ω a) = 1 := fun ω => by
            calc rsign (ω a) * rsign (ω b) * rsign (ω b) * rsign (ω a)
                = (rsign (ω a) * rsign (ω a)) * (rsign (ω b) * rsign (ω b)) := by ring
              _ = 1 := by rw [rsign_sq, rsign_sq, mul_one]
          simp [this, N]
      rw [hsum_le, mul_comm _ N]
      apply mul_le_mul_of_nonneg_left _ hN0
      have h1 : 0 ≤ (if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0) := by
        split_ifs <;> positivity
      have h3 : 0 ≤ (if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0) := by
        split_ifs <;> positivity
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have heq : x a * x a * x c * x c = (x a) ^ 2 * (x c) ^ 2 := by ring
        have h1' : (if a = a ∧ c = c then (x a) ^ 2 * (x c) ^ 2 else 0) = (x a) ^ 2 * (x c) ^ 2 := by simp
        linarith
      · have heq : x a * x b * x a * x b = (x a) ^ 2 * (x b) ^ 2 := by ring
        have h2' : (if a = a ∧ b = b then (x a) ^ 2 * (x b) ^ 2 else 0) = (x a) ^ 2 * (x b) ^ 2 := by simp
        linarith
      · have heq : x a * x b * x b * x a = (x a) ^ 2 * (x b) ^ 2 := by ring
        have h3' : (if a = a ∧ b = b then (x a) ^ 2 * (x b) ^ 2 else 0) = (x a) ^ 2 * (x b) ^ 2 := by simp
        linarith
    · rw [sum_rsign_four_of_odd a b c e (even_four_cases a b c e hpair), mul_zero]
      apply mul_nonneg hN0
      have h1 : 0 ≤ (if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0) := by
        split_ifs <;> positivity
      have h3 : 0 ≤ (if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
  calc
    ∑ a, ∑ b, ∑ c, ∑ e, (x a * x b * x c * x e) *
        ∑ ω : Fin d → Bool, rsign (ω a) * rsign (ω b) * rsign (ω c) * rsign (ω e)
      ≤ ∑ a, ∑ b, ∑ c, ∑ e, N *
          ((if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) +
           (if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0) +
           (if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => hterm a b c e
    _ = N * ((∑ a, ∑ b, ∑ c, ∑ e, if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) +
             (∑ a, ∑ b, ∑ c, ∑ e, if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0) +
             (∑ a, ∑ b, ∑ c, ∑ e, if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 3 * N * (∑ k, (x k) ^ 2) ^ 2 := by
          have s1 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) = (∑ k, (x k) ^ 2) ^ 2 := by
            have : ∀ a c : Fin d,
                (∑ e : Fin d, if a = a ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0) =
                  (x a) ^ 2 * (x c) ^ 2 := by
              intro a c
              rw [Finset.sum_eq_single c]
              · simp
              · intro e _ hec; simp [Ne.symm hec]
              · intro hc; exact (hc (Finset.mem_univ c)).elim
            calc
              (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                  if a = b ∧ c = e then (x a) ^ 2 * (x c) ^ 2 else 0)
                = ∑ a : Fin d, ∑ c : Fin d, (x a) ^ 2 * (x c) ^ 2 := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_eq_single a]
                    · exact Finset.sum_congr rfl fun c _ => this a c
                    · intro b _ hba
                      simp [Ne.symm hba]
                    · intro ha; exact (ha (Finset.mem_univ a)).elim
              _ = (∑ k, (x k) ^ 2) ^ 2 := by
                    rw [sq, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
          have s2 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0) = (∑ k, (x k) ^ 2) ^ 2 := by
            calc
              (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                  if a = c ∧ b = e then (x a) ^ 2 * (x b) ^ 2 else 0)
                = ∑ a : Fin d, ∑ b : Fin d, (x a) ^ 2 * (x b) ^ 2 := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_eq_single a]
                    · rw [Finset.sum_eq_single b]
                      · simp
                      · intro e _ heb; simp [Ne.symm heb]
                      · intro hb; exact (hb (Finset.mem_univ b)).elim
                    · intro c _ hca; simp [Ne.symm hca]
                    · intro ha; exact (ha (Finset.mem_univ a)).elim
              _ = (∑ k, (x k) ^ 2) ^ 2 := by
                    rw [sq, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
          have s3 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0) = (∑ k, (x k) ^ 2) ^ 2 := by
            calc
              (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
                  if a = e ∧ b = c then (x a) ^ 2 * (x b) ^ 2 else 0)
                = ∑ a : Fin d, ∑ b : Fin d, (x a) ^ 2 * (x b) ^ 2 := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_eq_single b]
                    · rw [Finset.sum_eq_single a]
                      · simp
                      · intro e _ hea; simp [Ne.symm hea]
                      · intro ha; exact (ha (Finset.mem_univ a)).elim
                    · intro c _ hcb; simp [Ne.symm hcb]
                    · intro hb; exact (hb (Finset.mem_univ b)).elim
              _ = (∑ k, (x k) ^ 2) ^ 2 := by
                    rw [sq, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
          rw [s1, s2, s3]; ring

private def clampM (M t : ℝ) : ℝ := max (-M) (min M t)
private def remM (M t : ℝ) : ℝ := t - clampM M t

private lemma abs_clampM_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampM M t| ≤ M := by
  unfold clampM
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma clampM_sq_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : (clampM M t) ^ 2 ≤ t ^ 2 := by
  unfold clampM
  rcases le_total t (-M) with h1 | h1
  · have hmin : min M t = t := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1]
    nlinarith
  · rcases le_total t M with h2 | h2
    · have hmin : min M t = t := min_eq_right h2
      rw [hmin, max_eq_right h1]
    · have hmin : min M t = M := min_eq_left h2
      rw [hmin, max_eq_right (by linarith)]
      nlinarith

private lemma mul_remM_sq_le_pow_four {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    M ^ 2 * (remM M t) ^ 2 ≤ t ^ 4 := by
  unfold remM clampM
  rcases le_total t (-M) with h1 | h1
  · have hmin : min M t = t := min_eq_right (by linarith)
    rw [hmin, max_eq_left h1]
    have hsq1 : (t - -M) ^ 2 ≤ t ^ 2 := by nlinarith
    have hsq2 : M ^ 2 ≤ t ^ 2 := by nlinarith
    nlinarith [sq_nonneg (t - -M)]
  · rcases le_total t M with h2 | h2
    · have hmin : min M t = t := min_eq_right h2
      rw [hmin, max_eq_right h1, sub_self, zero_pow two_ne_zero, mul_zero]
      positivity
    · have hmin : min M t = M := min_eq_left h2
      rw [hmin, max_eq_right (by linarith)]
      have hsq1 : (t - M) ^ 2 ≤ t ^ 2 := by nlinarith
      have hsq2 : M ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith [sq_nonneg (t - M)]

/-- **Real Grothendieck's inequality** with explicit constant `K = 96`:
if `∑ i, ∑ j, Q i j * x i * y j ≤ B` for all `x : α → ℝ, y : β → ℝ` in `[-1, 1]`,
then `∑ i, ∑ j, Q i j * ⟨u i, v j⟩ ≤ 96 * B` for all unit-ball vectors `u i, v j ∈ ℝ^D`. -/
theorem grothendieck_real {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → β → ℝ) (B : ℝ)
    (hB : ∀ (x : α → ℝ) (y : β → ℝ),
      (∀ i, |x i| ≤ 1) → (∀ j, |y j| ≤ 1) → ∑ i, ∑ j, Q i j * x i * y j ≤ B)
    {D : ℕ} (u : α → Fin D → ℝ) (v : β → Fin D → ℝ)
    (hu : ∀ i, ∑ k, (u i k) ^ 2 ≤ 1) (hv : ∀ j, ∑ k, (v j k) ^ 2 ≤ 1) :
    ∑ i, ∑ j, Q i j * (∑ k, u i k * v j k) ≤ 96 * B := by
  let S : Set ℝ :=
    {val : ℝ | ∃ (d : ℕ) (u' : α → Fin d → ℝ) (v' : β → Fin d → ℝ),
      (∀ i, ∑ k, (u' i k) ^ 2 ≤ 1) ∧ (∀ j, ∑ k, (v' j k) ^ 2 ≤ 1) ∧
      val = ∑ i, ∑ j, Q i j * (∑ k, u' i k * v' j k)}
  have hSne : S.Nonempty := by
    refine ⟨0, 0, fun _ => Fin.elim0, fun _ => Fin.elim0, ?_, ?_, ?_⟩ <;> simp
  have hSbdd : BddAbove S := by
    refine ⟨∑ i, ∑ j, |Q i j|, ?_⟩
    rintro _ ⟨d, u', v', hu', hv', rfl⟩
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hcs : |∑ k, u' i k * v' j k| ≤ 1 := by
      have h1 : (∑ k, u' i k * v' j k) ^ 2 ≤ (∑ k, (u' i k) ^ 2) * (∑ k, (v' j k) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u' i) (v' j)
      have h2 : (∑ k, u' i k * v' j k) ^ 2 ≤ 1 := by
        calc (∑ k, u' i k * v' j k) ^ 2
            ≤ (∑ k, (u' i k) ^ 2) * (∑ k, (v' j k) ^ 2) := h1
          _ ≤ 1 * 1 := mul_le_mul (hu' i) (hv' j)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [sq_abs (∑ k, u' i k * v' j k), abs_nonneg (∑ k, u' i k * v' j k)]
    calc Q i j * (∑ k, u' i k * v' j k)
        ≤ |Q i j * (∑ k, u' i k * v' j k)| := le_abs_self _
      _ = |Q i j| * |∑ k, u' i k * v' j k| := abs_mul _ _
      _ ≤ |Q i j| * 1 := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = |Q i j| := mul_one _
  let K : ℝ := sSup S
  have hK_le : K ≤ 48 * B + K / 2 := by
    apply csSup_le hSne
    rintro _ ⟨d, u', v', hu', hv', rfl⟩
    let M : ℝ := 4 * Real.sqrt 3
    have hM0 : 0 < M := by positivity
    have hMsq : M ^ 2 = 48 := by
      dsimp [M]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    let Ω := Fin d → Bool
    let N : ℝ := (Fintype.card Ω : ℝ)
    have hNpos : 0 < N := by
      dsimp [N, Ω]; exact Nat.cast_pos.mpr Fintype.card_pos
    let U : α → Ω → ℝ := fun i ω => ∑ k, u' i k * rsign (ω k)
    let V : β → Ω → ℝ := fun j ω => ∑ k, v' j k * rsign (ω k)
    have hdecomp :
        ∑ i, ∑ j, Q i j * (∑ k, u' i k * v' j k) =
          N⁻¹ * (∑ ω : Ω, ∑ i, ∑ j, Q i j * clampM M (U i ω) * clampM M (V j ω)) +
          N⁻¹ * (∑ i, ∑ j, Q i j * ∑ ω : Ω, clampM M (U i ω) * remM M (V j ω)) +
          N⁻¹ * (∑ i, ∑ j, Q i j * ∑ ω : Ω, remM M (U i ω) * V j ω) := by
      have hinner : ∀ i j, ∑ k, u' i k * v' j k = N⁻¹ * ∑ ω : Ω, U i ω * V j ω := by
        intro i j
        rw [sum_rademacher_inner (u' i) (v' j), inv_mul_cancel_left₀ (ne_of_gt hNpos)]
      simp_rw [hinner]
      have hsplit : ∀ i j ω,
          U i ω * V j ω =
            clampM M (U i ω) * clampM M (V j ω) +
            clampM M (U i ω) * remM M (V j ω) +
            remM M (U i ω) * V j ω := by
        intro i j ω; unfold remM; ring
      have hswap :
          ∑ ω : Ω, ∑ i, ∑ j, Q i j * clampM M (U i ω) * clampM M (V j ω) =
            ∑ i, ∑ j, Q i j * ∑ ω : Ω, clampM M (U i ω) * clampM M (V j ω) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hswap]
      have hcomb : ∀ i j,
          Q i j * (N⁻¹ * ∑ ω : Ω, U i ω * V j ω) =
            N⁻¹ * (Q i j * ∑ ω : Ω, clampM M (U i ω) * clampM M (V j ω)) +
            N⁻¹ * (Q i j * ∑ ω : Ω, clampM M (U i ω) * remM M (V j ω)) +
            N⁻¹ * (Q i j * ∑ ω : Ω, remM M (U i ω) * V j ω) := by
        intro i j
        simp_rw [hsplit i j, Finset.sum_add_distrib]
        ring
      simp_rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdecomp]
    -- Term 1: bounded by M^2 * B = 48 * B
    have hT1 : N⁻¹ * (∑ ω : Ω, ∑ i, ∑ j, Q i j * clampM M (U i ω) * clampM M (V j ω)) ≤ 48 * B := by
      have hper : ∀ ω : Ω,
          ∑ i, ∑ j, Q i j * clampM M (U i ω) * clampM M (V j ω) ≤ 48 * B := by
        intro ω
        have hx : ∀ i, |clampM M (U i ω) / M| ≤ 1 := fun i => by
          rw [abs_div, abs_of_pos hM0, div_le_one hM0]
          exact abs_clampM_le hM0.le _
        have hy : ∀ j, |clampM M (V j ω) / M| ≤ 1 := fun j => by
          rw [abs_div, abs_of_pos hM0, div_le_one hM0]
          exact abs_clampM_le hM0.le _
        have hstep := hB (fun i => clampM M (U i ω) / M) (fun j => clampM M (V j ω) / M) hx hy
        have hscale : ∑ i, ∑ j, Q i j * clampM M (U i ω) * clampM M (V j ω) =
            M ^ 2 * ∑ i, ∑ j, Q i j * (clampM M (U i ω) / M) * (clampM M (V j ω) / M) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp [ne_of_gt hM0]
        rw [hscale, hMsq]
        linarith
      calc N⁻¹ * ∑ ω : Ω, ∑ i, ∑ j, Q i j * clampM M (U i ω) * clampM M (V j ω)
          ≤ N⁻¹ * ∑ _ω : Ω, (48 * B) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hper ω) (inv_nonneg.mpr hNpos.le)
        _ = N⁻¹ * (N * (48 * B)) := by simp [N]
        _ = 48 * B := inv_mul_cancel_left₀ (ne_of_gt hNpos) _
    -- Equivalence Ω ≃ Fin (Fintype.card Ω) to embed into S
    let e : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
    have hremU : ∀ i, ∑ k : Fin (Fintype.card Ω),
        ((4 / Real.sqrt N) * remM M (U i (e k))) ^ 2 ≤ 1 := by
      intro i
      have hsum : ∑ k : Fin (Fintype.card Ω), ((4 / Real.sqrt N) * remM M (U i (e k))) ^ 2 =
          (16 / N) * ∑ ω : Ω, (remM M (U i ω)) ^ 2 := by
        have h1 : ∀ k, ((4 / Real.sqrt N) * remM M (U i (e k))) ^ 2 =
            (16 / N) * (remM M (U i (e k))) ^ 2 := fun k => by
          rw [mul_pow, div_pow, Real.sq_sqrt hNpos.le]; ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp e (fun ω => (remM M (U i ω)) ^ 2)
      rw [hsum]
      have h4 := sum_rademacher_fourth_le (u' i)
      have hrem4 : M ^ 2 * ∑ ω : Ω, (remM M (U i ω)) ^ 2 ≤ ∑ ω : Ω, (U i ω) ^ 4 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ω _ => mul_remM_sq_le_pow_four hM0.le _
      have hu2 : (∑ k, (u' i k) ^ 2) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ ∑ k, (u' i k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [hu' i]
      have hbound : 48 * ∑ ω : Ω, (remM M (U i ω)) ^ 2 ≤ 3 * N := by
        rw [← hMsq]
        have : 3 * N * (∑ k, (u' i k) ^ 2) ^ 2 ≤ 3 * N * 1 :=
          mul_le_mul_of_nonneg_left hu2 (by positivity)
        linarith
      have : ∑ ω : Ω, (remM M (U i ω)) ^ 2 ≤ N / 16 := by linarith
      calc (16 / N) * ∑ ω : Ω, (remM M (U i ω)) ^ 2
          ≤ (16 / N) * (N / 16) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 := by field_simp [ne_of_gt hNpos]
    have hremV : ∀ j, ∑ k : Fin (Fintype.card Ω),
        ((4 / Real.sqrt N) * remM M (V j (e k))) ^ 2 ≤ 1 := by
      intro j
      have hsum : ∑ k : Fin (Fintype.card Ω), ((4 / Real.sqrt N) * remM M (V j (e k))) ^ 2 =
          (16 / N) * ∑ ω : Ω, (remM M (V j ω)) ^ 2 := by
        have h1 : ∀ k, ((4 / Real.sqrt N) * remM M (V j (e k))) ^ 2 =
            (16 / N) * (remM M (V j (e k))) ^ 2 := fun k => by
          rw [mul_pow, div_pow, Real.sq_sqrt hNpos.le]; ring
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp e (fun ω => (remM M (V j ω)) ^ 2)
      rw [hsum]
      have h4 := sum_rademacher_fourth_le (v' j)
      have hrem4 : M ^ 2 * ∑ ω : Ω, (remM M (V j ω)) ^ 2 ≤ ∑ ω : Ω, (V j ω) ^ 4 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ω _ => mul_remM_sq_le_pow_four hM0.le _
      have hv2 : (∑ k, (v' j k) ^ 2) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ ∑ k, (v' j k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [hv' j]
      have hbound : 48 * ∑ ω : Ω, (remM M (V j ω)) ^ 2 ≤ 3 * N := by
        rw [← hMsq]
        have : 3 * N * (∑ k, (v' j k) ^ 2) ^ 2 ≤ 3 * N * 1 :=
          mul_le_mul_of_nonneg_left hv2 (by positivity)
        linarith
      have : ∑ ω : Ω, (remM M (V j ω)) ^ 2 ≤ N / 16 := by linarith
      calc (16 / N) * ∑ ω : Ω, (remM M (V j ω)) ^ 2
          ≤ (16 / N) * (N / 16) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 := by field_simp [ne_of_gt hNpos]
    have hclU : ∀ i, ∑ k : Fin (Fintype.card Ω),
        ((1 / Real.sqrt N) * clampM M (U i (e k))) ^ 2 ≤ 1 := by
      intro i
      have hsum : ∑ k : Fin (Fintype.card Ω), ((1 / Real.sqrt N) * clampM M (U i (e k))) ^ 2 =
          N⁻¹ * ∑ ω : Ω, (clampM M (U i ω)) ^ 2 := by
        have h1 : ∀ k, ((1 / Real.sqrt N) * clampM M (U i (e k))) ^ 2 =
            N⁻¹ * (clampM M (U i (e k))) ^ 2 := fun k => by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hNpos.le, one_div]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp e (fun ω => (clampM M (U i ω)) ^ 2)
      rw [hsum]
      have hle : ∑ ω : Ω, (clampM M (U i ω)) ^ 2 ≤ ∑ ω : Ω, (U i ω) ^ 2 :=
        Finset.sum_le_sum fun ω _ => clampM_sq_le hM0.le _
      have heq : ∑ ω : Ω, (U i ω) ^ 2 = N * ∑ k, (u' i k) ^ 2 := by
        have h2 := sum_rademacher_inner (u' i) (u' i)
        simp_rw [sq]; exact h2
      calc N⁻¹ * ∑ ω : Ω, (clampM M (U i ω)) ^ 2
          ≤ N⁻¹ * (N * ∑ k, (u' i k) ^ 2) := by
            rw [← heq]; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNpos.le)
        _ = ∑ k, (u' i k) ^ 2 := inv_mul_cancel_left₀ (ne_of_gt hNpos) _
        _ ≤ 1 := hu' i
    have hVnorm : ∀ j, ∑ k : Fin (Fintype.card Ω),
        ((1 / Real.sqrt N) * V j (e k)) ^ 2 ≤ 1 := by
      intro j
      have hsum : ∑ k : Fin (Fintype.card Ω), ((1 / Real.sqrt N) * V j (e k)) ^ 2 =
          N⁻¹ * ∑ ω : Ω, (V j ω) ^ 2 := by
        have h1 : ∀ k, ((1 / Real.sqrt N) * V j (e k)) ^ 2 =
            N⁻¹ * (V j (e k)) ^ 2 := fun k => by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hNpos.le, one_div]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp e (fun ω => (V j ω) ^ 2)
      rw [hsum]
      have heq : ∑ ω : Ω, (V j ω) ^ 2 = N * ∑ k, (v' j k) ^ 2 := by
        have h2 := sum_rademacher_inner (v' j) (v' j)
        simp_rw [sq]; exact h2
      rw [heq, inv_mul_cancel_left₀ (ne_of_gt hNpos)]
      exact hv' j
    -- Term 2 ≤ K / 4
    have hT2 : N⁻¹ * (∑ i, ∑ j, Q i j * ∑ ω : Ω, clampM M (U i ω) * remM M (V j ω)) ≤ K / 4 := by
      have hmem :
          4 * (N⁻¹ * ∑ i, ∑ j, Q i j * ∑ ω : Ω, clampM M (U i ω) * remM M (V j ω)) ∈ S := by
        refine ⟨Fintype.card Ω,
          fun i k => (1 / Real.sqrt N) * clampM M (U i (e k)),
          fun j k => (4 / Real.sqrt N) * remM M (V j (e k)),
          hclU, hremV, ?_⟩
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hinner :
            ∑ k : Fin (Fintype.card Ω),
              ((1 / Real.sqrt N) * clampM M (U i (e k))) *
              ((4 / Real.sqrt N) * remM M (V j (e k))) =
            4 * N⁻¹ * ∑ ω : Ω, clampM M (U i ω) * remM M (V j ω) := by
          have h1 : ∀ k,
              ((1 / Real.sqrt N) * clampM M (U i (e k))) *
              ((4 / Real.sqrt N) * remM M (V j (e k))) =
              4 * N⁻¹ * (clampM M (U i (e k)) * remM M (V j (e k))) := fun k => by
            have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hNpos), ne_of_gt hNpos]
            rw [hsq]; ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp e (fun ω => clampM M (U i ω) * remM M (V j ω))
        rw [hinner]; ring
      have hle : 4 * (N⁻¹ * ∑ i, ∑ j, Q i j * ∑ ω : Ω, clampM M (U i ω) * remM M (V j ω)) ≤ K :=
        le_csSup hSbdd hmem
      linarith
    -- Term 3 ≤ K / 4
    have hT3 : N⁻¹ * (∑ i, ∑ j, Q i j * ∑ ω : Ω, remM M (U i ω) * V j ω) ≤ K / 4 := by
      have hmem :
          4 * (N⁻¹ * ∑ i, ∑ j, Q i j * ∑ ω : Ω, remM M (U i ω) * V j ω) ∈ S := by
        refine ⟨Fintype.card Ω,
          fun i k => (4 / Real.sqrt N) * remM M (U i (e k)),
          fun j k => (1 / Real.sqrt N) * V j (e k),
          hremU, hVnorm, ?_⟩
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hinner :
            ∑ k : Fin (Fintype.card Ω),
              ((4 / Real.sqrt N) * remM M (U i (e k))) *
              ((1 / Real.sqrt N) * V j (e k)) =
            4 * N⁻¹ * ∑ ω : Ω, remM M (U i ω) * V j ω := by
          have h1 : ∀ k,
              ((4 / Real.sqrt N) * remM M (U i (e k))) *
              ((1 / Real.sqrt N) * V j (e k)) =
              4 * N⁻¹ * (remM M (U i (e k)) * V j (e k)) := fun k => by
            have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hNpos), ne_of_gt hNpos]
            rw [hsq]; ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp e (fun ω => remM M (U i ω) * V j ω)
        rw [hinner]; ring
      have hle : 4 * (N⁻¹ * ∑ i, ∑ j, Q i j * ∑ ω : Ω, remM M (U i ω) * V j ω) ≤ K :=
        le_csSup hSbdd hmem
      linarith
    linarith
  have hK96 : K ≤ 96 * B := by linarith
  have hmem : (∑ i, ∑ j, Q i j * (∑ k, u i k * v j k)) ∈ S :=
    ⟨D, u, v, hu, hv, rfl⟩
  exact (le_csSup hSbdd hmem).trans hK96

end LogRankConjecture.Grothendieck
