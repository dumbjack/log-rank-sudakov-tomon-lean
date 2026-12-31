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
public import Solution.Monochromatic

/-!
# Communication Protocols, Spira Balancing, and Nisan–Wigderson Recursion

This module defines deterministic two-party communication protocols (`Protocol`, `Protocol.eval`,
`Protocol.depth`, `detCommComplexity`, `commMatrix`) and proves the reduction from large
monochromatic subrectangles (`Solution.Monochromatic.exists_monochromatic_subrectangle`) to the
Sudakov–Tomon $O(\sqrt{\operatorname{rank}})$ communication complexity upper bound:

1. **Spira Tree Balancing** (`exists_balanced_protocol`): every protocol $P$ with $L$ leaves
   can be rebalanced to a protocol $Q$ computing the same function with $2^{Q.\text{depth}} \le L^4$.
2. **Row and Column Deduplication** (`dedup_rows_cols`): a $\{0, 1\}$-matrix of real rank $r$
   has at most $2^r$ distinct rows and at most $2^r$ distinct columns.
3. **Block Rank Splitting** (`block_rank_split`): if $M$ has rank $\le r$ and is monochromatic
   on $X_0 \times Y_0$, then either $M[X_0 \times Y]$ or $M[X \times Y_0]$ has rank
   $\le \lfloor (r + 1) / 2 \rfloor + 1$.
4. **Nisan–Wigderson Leaf-Count Recursion** (`exists_protocol_leaves_bound`): combining
   `exists_monochromatic_subrectangle` with block rank splitting yields a protocol with
   $\log_2(P.\text{leaves}) \le 2 \cdot 10^8 \sqrt{r} + 6$.
-/

@[expose] public section

namespace LogRankConjecture

/-- A deterministic two-party communication protocol tree on domains `X` and `Y` with Boolean
output. At each internal step, either the first party sends one bit (`sendLeft`) or the second
party sends one bit (`sendRight`). -/
inductive Protocol (X Y : Type*) : Type _
  | leaf (b : Bool) : Protocol X Y
  | sendLeft (f : X → Bool) (next : Bool → Protocol X Y) : Protocol X Y
  | sendRight (g : Y → Bool) (next : Bool → Protocol X Y) : Protocol X Y

/-- Evaluates a deterministic communication protocol `P` on input `(x, y)`. -/
def Protocol.eval {X Y : Type*} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .sendLeft f next, x, y => (next (f x)).eval x y
  | .sendRight g next, x, y => (next (g y)).eval x y

/-- Worst-case number of bits exchanged (tree depth) in a deterministic protocol `P`. -/
def Protocol.depth {X Y : Type*} : Protocol X Y → ℕ
  | .leaf _ => 0
  | .sendLeft _ next => 1 + max (next false).depth (next true).depth
  | .sendRight _ next => 1 + max (next false).depth (next true).depth

/-- Deterministic communication complexity $D(f)$ of $f : X \to Y \to \mathrm{Bool}$, defined as
the least depth of a protocol tree computing $f$. -/
noncomputable def detCommComplexity {X Y : Type*} (f : X → Y → Bool) : ℕ :=
  sInf {d : ℕ | ∃ P : Protocol X Y, P.eval = f ∧ P.depth ≤ d}

/-- Real $\{0, 1\}$-matrix $M_f$ associated with $f : X \to Y \to \mathrm{Bool}$. -/
def commMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  fun x y => if f x y then 1 else 0

namespace ProtocolProof

open Matrix

/-- Number of leaves of a protocol tree. -/
def leaves {X Y : Type*} : Protocol X Y → ℕ
  | .leaf _ => 1
  | .sendLeft _ next => leaves (next false) + leaves (next true)
  | .sendRight _ next => leaves (next false) + leaves (next true)

lemma leaves_pos {X Y : Type*} : ∀ P : Protocol X Y, 1 ≤ leaves P
  | .leaf _ => le_rfl
  | .sendLeft _ next => by
      have h0 := leaves_pos (next false)
      have h1 := leaves_pos (next true)
      simp only [leaves]; omega
  | .sendRight _ next => by
      have h0 := leaves_pos (next false)
      have h1 := leaves_pos (next true)
      simp only [leaves]; omega

/-- Pull back a protocol along maps `pX : X' → X` and `pY : Y' → Y`. -/
def pullback {X X' Y Y' : Type*} (pX : X' → X) (pY : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .leaf b => .leaf b
  | .sendLeft h next => .sendLeft (h ∘ pX) (fun b => pullback pX pY (next b))
  | .sendRight h next => .sendRight (h ∘ pY) (fun b => pullback pX pY (next b))

lemma eval_pullback {X X' Y Y' : Type*} (pX : X' → X) (pY : Y' → Y) :
    ∀ (P : Protocol X Y) (x' : X') (y' : Y'),
      (pullback pX pY P).eval x' y' = P.eval (pX x') (pY y')
  | .leaf _, _, _ => rfl
  | .sendLeft h next, x', y' => eval_pullback pX pY (next (h (pX x'))) x' y'
  | .sendRight h next, x', y' => eval_pullback pX pY (next (h (pY y'))) x' y'

lemma leaves_pullback {X X' Y Y' : Type*} (pX : X' → X) (pY : Y' → Y) :
    ∀ (P : Protocol X Y), leaves (pullback pX pY P) = leaves P
  | .leaf _ => rfl
  | .sendLeft _ next => by
      simp only [pullback, leaves, leaves_pullback pX pY (next false),
        leaves_pullback pX pY (next true)]
  | .sendRight _ next => by
      simp only [pullback, leaves, leaves_pullback pX pY (next false),
        leaves_pullback pX pY (next true)]

lemma depth_pullback {X X' Y Y' : Type*} (pX : X' → X) (pY : Y' → Y) :
    ∀ (P : Protocol X Y), (pullback pX pY P).depth = P.depth
  | .leaf _ => rfl
  | .sendLeft _ next => by
      simp only [pullback, Protocol.depth, depth_pullback pX pY (next false),
        depth_pullback pX pY (next true)]
  | .sendRight _ next => by
      simp only [pullback, Protocol.depth, depth_pullback pX pY (next false),
        depth_pullback pX pY (next true)]

/-! ### Part 1: Spira Tree Balancing -/

/-- Given a protocol `P` and target threshold `L` with `2 * L < 3 * leaves P`, there exists a
strict subtree `T` of `P`, a rectangle `(rX, rY)` characterizing inputs reaching `T`, and a
pruned protocol `P'` obtained by bypassing `T` (replacing its parent by its sibling) such that:
- `L < 3 * leaves T` and `3 * leaves T ≤ 2 * L` (Wait: `3 * leaves T ≤ 2 * L` and `3 * leaves P' ≤ 2 * L`),
- `leaves P' + leaves T = leaves P`,
- For all `(x, y)`, if `rX x && rY y` then `P.eval x y = T.eval x y`, else `P.eval x y = P'.eval x y`.
-/
private lemma exists_balanced_cut {X Y : Type*} (L : ℕ) (hL : 2 ≤ L) :
    ∀ (P : Protocol X Y), 2 * L < 3 * leaves P →
      ∃ (T P' : Protocol X Y) (rX : X → Bool) (rY : Y → Bool),
        L < 3 * leaves T ∧
        3 * leaves T ≤ 2 * L ∧
        leaves P' + leaves T = leaves P ∧
        ∀ x y, ((rX x && rY y) = true → P.eval x y = T.eval x y) ∧
               ((rX x && rY y) = false → P.eval x y = P'.eval x y) := by
  intro P
  induction P with
  | leaf b =>
    intro h
    simp only [leaves] at h
    omega
  | sendLeft f next ih =>
    intro h
    -- Pick the child with more leaves
    have hsum : leaves (next false) + leaves (next true) = leaves (.sendLeft f next) := rfl
    have hpos0 := leaves_pos (next false)
    have hpos1 := leaves_pos (next true)
    -- Choose heavy direction b₀
    have hheavy : ∃ b₀ : Bool, 2 * leaves (next b₀) ≥ leaves (.sendLeft f next) := by
      by_cases hle : leaves (next false) ≤ leaves (next true)
      · exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    obtain ⟨b₀, hb₀⟩ := hheavy
    have hb₀_gt : L < 3 * leaves (next b₀) := by omega
    by_cases hstop : 3 * leaves (next b₀) ≤ 2 * L
    · -- Stop here! T = next b₀, P' = next (!b₀), rX x = (f x == b₀), rY _ = true
      refine ⟨next b₀, next (!b₀), fun x => f x == b₀, fun _ => true, hb₀_gt, hstop, ?_, ?_⟩
      · cases b₀ <;> simp [leaves, add_comm]
      · intro x y
        constructor
        · intro hcond
          simp only [Bool.and_true, beq_iff_eq] at hcond
          simp only [Protocol.eval, hcond]
        · intro hcond
          simp only [Bool.and_true, beq_eq_false_iff_ne] at hcond
          have hne : f x = !b₀ := by cases hfx : f x <;> cases b₀ <;> simp_all
          simp only [Protocol.eval, hne]
    · -- Recurse into next b₀
      push Not at hstop
      obtain ⟨T, P₀', rX, rY, hT1, hT2, hleaves, heval⟩ := ih b₀ hstop
      refine ⟨T, .sendLeft f (fun b => if b = b₀ then P₀' else next b),
        fun x => (f x == b₀) && rX x, rY, hT1, hT2, ?_, ?_⟩
      · cases b₀ <;> simp only [leaves, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> omega
      · intro x y
        constructor
        · intro hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨hfx, hrX⟩, hrY⟩
          simp only [Protocol.eval, hfx]
          exact (heval x y).1 (by simp [hrX, hrY])
        · intro hcond
          by_cases hfx : f x = b₀
          · have hsub : (rX x && rY y) = false := by
              cases hrX : rX x <;> cases hrY : rY y <;> simp [hfx, hrX, hrY] at hcond ⊢
            simp only [Protocol.eval, hfx, ↓reduceIte]
            exact (heval x y).2 hsub
          · simp only [Protocol.eval, hfx, ↓reduceIte]
  | sendRight g next ih =>
    intro h
    have hsum : leaves (next false) + leaves (next true) = leaves (.sendRight g next) := rfl
    have hpos0 := leaves_pos (next false)
    have hpos1 := leaves_pos (next true)
    have hheavy : ∃ b₀ : Bool, 2 * leaves (next b₀) ≥ leaves (.sendRight g next) := by
      by_cases hle : leaves (next false) ≤ leaves (next true)
      · exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    obtain ⟨b₀, hb₀⟩ := hheavy
    have hb₀_gt : L < 3 * leaves (next b₀) := by omega
    by_cases hstop : 3 * leaves (next b₀) ≤ 2 * L
    · refine ⟨next b₀, next (!b₀), fun _ => true, fun y => g y == b₀, hb₀_gt, hstop, ?_, ?_⟩
      · cases b₀ <;> simp [leaves, add_comm]
      · intro x y
        constructor
        · intro hcond
          simp only [Bool.true_and, beq_iff_eq] at hcond
          simp only [Protocol.eval, hcond]
        · intro hcond
          simp only [Bool.true_and, beq_eq_false_iff_ne] at hcond
          have hne : g y = !b₀ := by cases hgy : g y <;> cases b₀ <;> simp_all
          simp only [Protocol.eval, hne]
    · push Not at hstop
      obtain ⟨T, P₀', rX, rY, hT1, hT2, hleaves, heval⟩ := ih b₀ hstop
      refine ⟨T, .sendRight g (fun b => if b = b₀ then P₀' else next b),
        rX, fun y => (g y == b₀) && rY y, hT1, hT2, ?_, ?_⟩
      · cases b₀ <;> simp only [leaves, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;> omega
      · intro x y
        constructor
        · intro hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨hrX, ⟨hgy, hrY⟩⟩
          simp only [Protocol.eval, hgy]
          exact (heval x y).1 (by simp [hrX, hrY])
        · intro hcond
          by_cases hgy : g y = b₀
          · have hsub : (rX x && rY y) = false := by
              cases hrX : rX x <;> cases hrY : rY y <;> simp [hgy, hrX, hrY] at hcond ⊢
            simp only [Protocol.eval, hgy, ↓reduceIte]
            exact (heval x y).2 hsub
          · simp only [Protocol.eval, hgy, ↓reduceIte]

/-- **Spira Tree Balancing**: Every protocol `P` can be rebalanced to a protocol `Q` with the
same evaluation and `3 ^ Q.depth ≤ 2 ^ Q.depth * (leaves P) ^ 2`. -/
theorem exists_balanced_protocol {X Y : Type*} (P : Protocol X Y) :
    ∃ Q : Protocol X Y, Q.eval = P.eval ∧
      3 ^ Q.depth ≤ 2 ^ Q.depth * (leaves P) ^ 2 := by
  suffices h : ∀ (n : ℕ) (P : Protocol X Y), leaves P = n →
      ∃ Q : Protocol X Y, Q.eval = P.eval ∧ 3 ^ Q.depth ≤ 2 ^ Q.depth * (leaves P) ^ 2 by
    exact h (leaves P) P rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hL
    have hpos := leaves_pos P
    by_cases h1 : n ≤ 1
    · -- leaves P = 1 implies P is a leaf
      cases P with
      | leaf b =>
        refine ⟨.leaf b, rfl, ?_⟩
        simp [Protocol.depth, leaves]
      | sendLeft _ next =>
        have := leaves_pos (next false)
        have := leaves_pos (next true)
        simp only [leaves] at hL; omega
      | sendRight _ next =>
        have := leaves_pos (next false)
        have := leaves_pos (next true)
        simp only [leaves] at hL; omega
    · push Not at h1
      obtain ⟨T, P', rX, rY, hT1, hT2, hsum, heval⟩ :=
        exists_balanced_cut n (by omega) P (by omega)
      have hT_lt : leaves T < n := by omega
      have hP'_lt : leaves P' < n := by omega
      have hP'_le : 3 * leaves P' ≤ 2 * n := by omega
      obtain ⟨QT, hQT_eval, hQT_dep⟩ := ih (leaves T) hT_lt T rfl
      obtain ⟨QP', hQP'_eval, hQP'_dep⟩ := ih (leaves P') hP'_lt P' rfl
      -- Build Q: Alice sends rX x, Bob sends rY y; if both true run QT else run QP'
      let Q : Protocol X Y :=
        .sendLeft rX (fun bX =>
          if bX then .sendRight rY (fun bY => if bY then QT else QP') else QP')
      refine ⟨Q, ?_, ?_⟩
      · funext x y
        cases hrX : rX x <;> cases hrY : rY y
        · simp only [Q, Protocol.eval, hrX, ↓reduceIte, Bool.false_eq_true, hQP'_eval]
          exact ((heval x y).2 (by simp [hrX, hrY])).symm
        · simp only [Q, Protocol.eval, hrX, ↓reduceIte, Bool.false_eq_true, hQP'_eval]
          exact ((heval x y).2 (by simp [hrX, hrY])).symm
        · simp only [Q, Protocol.eval, hrX, hrY, ↓reduceIte, Bool.false_eq_true, hQP'_eval]
          exact ((heval x y).2 (by simp [hrX, hrY])).symm
        · simp only [Q, Protocol.eval, hrX, hrY, ↓reduceIte, hQT_eval]
          exact ((heval x y).1 (by simp [hrX, hrY])).symm
      · have hQdep : Q.depth ≤ max QT.depth QP'.depth + 2 := by
          simp only [Q, Protocol.depth, ↓reduceIte, Bool.false_eq_true]
          omega
        -- Check 3 ^ (d + 2) ≤ 2 ^ (d + 2) * n ^ 2 for d = QT.depth and d = QP'.depth
        have hstep : ∀ (d m : ℕ), 3 ^ d ≤ 2 ^ d * m ^ 2 → 3 * m ≤ 2 * n →
            3 ^ (d + 2) ≤ 2 ^ (d + 2) * n ^ 2 := by
          intro d m hd hm
          have hsq : 9 * m ^ 2 ≤ 4 * n ^ 2 := by nlinarith
          calc 3 ^ (d + 2) = 9 * 3 ^ d := by ring
            _ ≤ 9 * (2 ^ d * m ^ 2) := Nat.mul_le_mul_left 9 hd
            _ = 2 ^ d * (9 * m ^ 2) := by ring
            _ ≤ 2 ^ d * (4 * n ^ 2) := Nat.mul_le_mul_left (2 ^ d) hsq
            _ = 2 ^ (d + 2) * n ^ 2 := by ring
        have hbound_max : 3 ^ (max QT.depth QP'.depth + 2) ≤
            2 ^ (max QT.depth QP'.depth + 2) * n ^ 2 := by
          rcases le_total QT.depth QP'.depth with hle | hle
          · rw [max_eq_right hle]; exact hstep QP'.depth (leaves P') hQP'_dep hP'_le
          · rw [max_eq_left hle]; exact hstep QT.depth (leaves T) hQT_dep hT2
        -- Since Q.depth ≤ M, (3/2)^Q.depth ≤ (3/2)^M, i.e., 3^Q.depth * 2^M ≤ 2^Q.depth * 3^M
        have hmono : ∀ a b : ℕ, a ≤ b → 3 ^ a * 2 ^ b ≤ 2 ^ a * 3 ^ b := by
          intro a b hab
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
          have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
          calc 3 ^ a * 2 ^ (a + k) = 3 ^ a * 2 ^ a * 2 ^ k := by rw [pow_add]; ring
            _ ≤ 3 ^ a * 2 ^ a * 3 ^ k := Nat.mul_le_mul_left _ h23
            _ = 2 ^ a * 3 ^ (a + k) := by rw [pow_add]; ring
        have hM := hmono Q.depth (max QT.depth QP'.depth + 2) hQdep
        have hmul : 3 ^ Q.depth * 2 ^ (max QT.depth QP'.depth + 2) ≤
            2 ^ Q.depth * (2 ^ (max QT.depth QP'.depth + 2) * n ^ 2) :=
          hM.trans (Nat.mul_le_mul_left _ hbound_max)
        have hmul' : 3 ^ Q.depth * 2 ^ (max QT.depth QP'.depth + 2) ≤
            (2 ^ Q.depth * n ^ 2) * 2 ^ (max QT.depth QP'.depth + 2) := by
          linarith [show 2 ^ Q.depth * (2 ^ (max QT.depth QP'.depth + 2) * n ^ 2) =
            (2 ^ Q.depth * n ^ 2) * 2 ^ (max QT.depth QP'.depth + 2) by ring]
        rw [hL]
        exact Nat.le_of_mul_le_mul_right hmul' (pow_pos (by norm_num) _)

/-- Corollary of Spira balancing: `2 ^ Q.depth ≤ (leaves P) ^ 4`. -/
theorem exists_balanced_protocol_pow_two {X Y : Type*} (P : Protocol X Y) :
    ∃ Q : Protocol X Y, Q.eval = P.eval ∧ 2 ^ Q.depth ≤ (leaves P) ^ 4 := by
  obtain ⟨Q, hQeval, hQdep⟩ := exists_balanced_protocol P
  refine ⟨Q, hQeval, ?_⟩
  have hsq : 9 ^ Q.depth ≤ 4 ^ Q.depth * (leaves P) ^ 4 := by
    calc 9 ^ Q.depth = (3 ^ Q.depth) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 ^ Q.depth * (leaves P) ^ 2) ^ 2 := Nat.pow_le_pow_left hQdep 2
      _ = (2 ^ Q.depth) ^ 2 * ((leaves P) ^ 2) ^ 2 := by ring
      _ = 4 ^ Q.depth * (leaves P) ^ 4 := by
          have h4 : (2 ^ Q.depth) ^ 2 = 4 ^ Q.depth := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4]; ring
  have h89 : 2 ^ Q.depth * 4 ^ Q.depth ≤ 9 ^ Q.depth := by
    calc 2 ^ Q.depth * 4 ^ Q.depth = (2 * 4) ^ Q.depth := (mul_pow 2 4 Q.depth).symm
      _ = 8 ^ Q.depth := by norm_num
      _ ≤ 9 ^ Q.depth := Nat.pow_le_pow_left (by norm_num) _
  have hle : 2 ^ Q.depth * 4 ^ Q.depth ≤ (leaves P) ^ 4 * 4 ^ Q.depth := by
    linarith [h89.trans hsq, mul_comm (4 ^ Q.depth) ((leaves P) ^ 4)]
  exact Nat.le_of_mul_le_mul_right hle (pow_pos (by norm_num) _)

/-! ### Part 2: Row and Column Deduplication -/

/-- A `{0, 1}`-matrix of real rank `r` has at most `2 ^ r` distinct rows. -/
private lemma card_distinct_rows_le_two_pow_rank {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (f : X → Y → Bool) :
    (Finset.univ.image (fun x : X => f x)).card ≤ 2 ^ (commMatrix f).rank := by
  classical
  let M : Matrix X Y ℝ := commMatrix f
  -- Find a linearly independent subset of the column vectors of M spanning the column space
  let col : Y → (X → ℝ) := fun y x => M x y
  obtain ⟨S, hS_sub, hS_span, hS_indep⟩ :=
    exists_linearIndependent ℝ (Set.range col)
  have hS_range : S ⊆ (LinearMap.range M.mulVecLin : Set (X → ℝ)) := by
    intro v hv
    rcases hS_sub hv with ⟨y, rfl⟩
    refine ⟨Pi.single y 1, ?_⟩
    ext x
    simp [col, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hS_fin : S.Finite := Set.Finite.subset (Set.finite_range col) hS_sub
  let Sfin : Finset (X → ℝ) := hS_fin.toFinset
  have hS_card : Sfin.card ≤ M.rank := by
    -- Linearly independent vectors in `LinearMap.range M.mulVecLin` have card ≤ finrank
    let lift : Sfin → LinearMap.range M.mulVecLin := fun v => ⟨v.1, hS_range (hS_fin.mem_toFinset.mp v.2)⟩
    have hli : LinearIndependent ℝ lift := by
      have hli' : LinearIndependent ℝ (fun v : Sfin => (v.1 : X → ℝ)) := by
        refine hS_indep.comp (fun v : Sfin => ⟨v.1, hS_fin.mem_toFinset.mp v.2⟩) ?_
        intro a b hab
        exact Subtype.ext (congr_arg (Subtype.val : S → X → ℝ) hab)
      exact LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hli'
    have hle := hli.fintype_card_le_finrank
    unfold Matrix.rank
    simpa only [Fintype.card_coe] using hle
  -- Choose one column index y_v ∈ Y for each v ∈ Sfin
  have hpick : ∀ v ∈ Sfin, ∃ y : Y, col y = v := fun v hv => hS_sub (hS_fin.mem_toFinset.mp hv)
  let C : Finset Y := Sfin.attach.image (fun v => Classical.choose (hpick v.1 v.2))
  have hC_card : C.card ≤ M.rank :=
    (Finset.card_image_le.trans (by simp [Finset.card_attach])).trans hS_card
  have hcol_span : ∀ y : Y, col y ∈ Submodule.span ℝ (Set.image col (C : Set Y)) := by
    intro y
    have hmem : col y ∈ Submodule.span ℝ S := by
      rw [hS_span]; exact Submodule.subset_span ⟨y, rfl⟩
    refine Submodule.span_mono ?_ hmem
    intro v hv
    have hv' : v ∈ Sfin := hS_fin.mem_toFinset.mpr hv
    refine ⟨Classical.choose (hpick v hv'), ?_, Classical.choose_spec (hpick v hv')⟩
    exact Finset.mem_image.mpr ⟨⟨v, hv'⟩, Finset.mem_attach _ _, rfl⟩
  -- Two rows that agree on C must agree on all of Y!
  let restrict : (Y → Bool) → (C → Bool) := fun r c => r c.1
  have hinj : Set.InjOn restrict (Finset.univ.image (fun x : X => f x) : Set (Y → Bool)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hr₁) with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hr₂) with ⟨x₂, _, rfl⟩
    -- The evaluation functional (v ↦ v x₁ - v x₂) vanishes on col c for all c ∈ C
    let ev : (X → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v x₁ - v x₂
        map_add' := fun u v => by simp; ring
        map_smul' := fun c v => by simp; ring }
    have hev_zero : ∀ v ∈ Submodule.span ℝ (Set.image col (C : Set Y)), ev v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun a b _ hb => by simp [hb]) hv
      rintro _ ⟨c, hc, rfl⟩
      have hfc : f x₁ c = f x₂ c := congr_fun heq ⟨c, hc⟩
      simp [ev, col, M, commMatrix, hfc]
    funext y
    have hMy : M x₁ y = M x₂ y := by
      have := hev_zero (col y) (hcol_span y)
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, col, sub_eq_zero] at this
      exact this
    dsimp only [M, commMatrix] at hMy
    cases h1 : f x₁ y <;> cases h2 : f x₂ y <;> simp [h1, h2] at hMy ⊢
  calc (Finset.univ.image (fun x : X => f x)).card
      = ((Finset.univ.image (fun x : X => f x)).image restrict).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (C → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ C.card := by simp
    _ ≤ 2 ^ M.rank := Nat.pow_le_pow_right (by norm_num) hC_card

/-- Deduplicating identical rows and columns preserves the function up to projection, does not
increase rank, and bounds both domain sizes by `2 ^ r`. -/
lemma dedup_rows_cols {X Y : Type*} [Fintype X] [Fintype Y]
    (hX : 0 < Fintype.card X) (hY : 0 < Fintype.card Y)
    (f : X → Y → Bool) :
    ∃ (m n : ℕ) (pX : X → Fin m) (pY : Y → Fin n) (f' : Fin m → Fin n → Bool),
      0 < m ∧ 0 < n ∧
      m ≤ 2 ^ (commMatrix f).rank ∧
      n ≤ 2 ^ (commMatrix f).rank ∧
      (commMatrix f').rank ≤ (commMatrix f).rank ∧
      ∀ x y, f' (pX x) (pY y) = f x y := by
  classical
  let R := Finset.univ.image (fun x : X => f x)
  have hR_le : R.card ≤ 2 ^ (commMatrix f).rank := card_distinct_rows_le_two_pow_rank f
  have hR_pos : 0 < R.card := by
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hX
    exact Finset.card_pos.mpr ⟨f x₀, Finset.mem_image_of_mem _ (Finset.mem_univ x₀)⟩
  let eR : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let pX : X → Fin R.card := fun x => eR ⟨f x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let f1 : Fin R.card → Y → Bool := fun i y => (eR.symm i).1 y
  have hf1_eq : ∀ x y, f1 (pX x) y = f x y := by
    intro x y; simp [f1, pX]
  -- Pick a section sX : Fin R.card → X so commMatrix f1 is a submatrix of commMatrix f
  have hsX_ex : ∀ i : Fin R.card, ∃ x : X, f x = (eR.symm i).1 := fun i => by
    rcases Finset.mem_image.mp (eR.symm i).2 with ⟨x, _, hx⟩; exact ⟨x, hx⟩
  let sX : Fin R.card → X := fun i => Classical.choose (hsX_ex i)
  have hf1_sub : commMatrix f1 = (commMatrix f).submatrix sX id := by
    ext i y; simp [commMatrix, f1, sX, Classical.choose_spec (hsX_ex i)]
  have hf1_rank : (commMatrix f1).rank ≤ (commMatrix f).rank := by
    rw [hf1_sub]; exact Monochromatic.rank_submatrix_le _ _ _
  -- Now deduplicate columns of f1 (i.e. rows of f1.flip)
  let f1T : Y → Fin R.card → Bool := fun y i => f1 i y
  have hrank_T : (commMatrix f1T).rank = (commMatrix f1).rank := by
    have htr : commMatrix f1T = (commMatrix f1)ᵀ := by ext y i; rfl
    rw [htr, Matrix.rank_transpose]
  let C := Finset.univ.image (fun y : Y => f1T y)
  have hC_le : C.card ≤ 2 ^ (commMatrix f).rank := by
    calc C.card ≤ 2 ^ (commMatrix f1T).rank := card_distinct_rows_le_two_pow_rank f1T
      _ = 2 ^ (commMatrix f1).rank := by rw [hrank_T]
      _ ≤ 2 ^ (commMatrix f).rank := Nat.pow_le_pow_right (by norm_num) hf1_rank
  have hC_pos : 0 < C.card := by
    obtain ⟨y₀⟩ := Fintype.card_pos_iff.mp hY
    exact Finset.card_pos.mpr ⟨f1T y₀, Finset.mem_image_of_mem _ (Finset.mem_univ y₀)⟩
  let eC : C ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  let pY : Y → Fin C.card := fun y => eC ⟨f1T y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  let f' : Fin R.card → Fin C.card → Bool := fun i j => (eC.symm j).1 i
  have hf'_eq : ∀ x y, f' (pX x) (pY y) = f x y := by
    intro x y
    simp only [f', pY, Equiv.symm_apply_apply, f1T]
    exact hf1_eq x y
  have hsY_ex : ∀ j : Fin C.card, ∃ y : Y, f1T y = (eC.symm j).1 := fun j => by
    rcases Finset.mem_image.mp (eC.symm j).2 with ⟨y, _, hy⟩; exact ⟨y, hy⟩
  let sY : Fin C.card → Y := fun j => Classical.choose (hsY_ex j)
  have hf'_sub : commMatrix f' = (commMatrix f1).submatrix id sY := by
    ext i j
    have hspec : f1T (sY j) = (eC.symm j).1 := Classical.choose_spec (hsY_ex j)
    have hval : f1 i (sY j) = (eC.symm j).1 i := congr_fun hspec i
    simp [commMatrix, f', hval]
  have hf'_rank : (commMatrix f').rank ≤ (commMatrix f).rank := by
    rw [hf'_sub]
    exact (Monochromatic.rank_submatrix_le _ _ _).trans hf1_rank
  exact ⟨R.card, C.card, pX, pY, f', hR_pos, hC_pos, hR_le, hC_le, hf'_rank, hf'_eq⟩

/-! ### Part 3: Block Rank Splitting -/

/-- If `M` vanishes on `X₀ × Y₀`, then `rank(M[X₀ × Y]) + rank(M[X × Y₀]) ≤ rank(M)`. -/
private lemma rank_add_rank_le_of_zero_block {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (X₀ : Finset X) (Y₀ : Finset Y)
    (hzero : ∀ x ∈ X₀, ∀ y ∈ Y₀, M x y = 0) :
    (M.submatrix (fun x : X₀ => x.1) id).rank +
      (M.submatrix id (fun y : Y₀ => y.1)).rank ≤ M.rank := by
  let W := LinearMap.range M.mulVecLin
  -- Restriction map π : W → (X₀ → ℝ)
  let π : W →ₗ[ℝ] (X₀ → ℝ) :=
    { toFun := fun w x => w.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrm := LinearMap.finrank_range_add_finrank_ker π
  -- 1. range π = range (M[X₀ × Y].mulVecLin)
  have hrange_eq : LinearMap.range π =
      LinearMap.range (M.submatrix (fun x : X₀ => x.1) id).mulVecLin := by
    ext u
    simp only [LinearMap.mem_range, π, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨w, v, rfl⟩, rfl⟩
      refine ⟨v, ?_⟩
      ext x
      simp [Matrix.mulVec, dotProduct]
    · rintro ⟨v, rfl⟩
      refine ⟨⟨M.mulVecLin v, v, rfl⟩, ?_⟩
      ext x
      simp [Matrix.mulVec, dotProduct]
  -- 2. range (M[X × Y₀].mulVecLin) embeds injectively into ker π
  have hmem_ker : ∀ u ∈ LinearMap.range (M.submatrix id (fun y : Y₀ => y.1)).mulVecLin,
      ∃ hw : u ∈ W, π ⟨u, hw⟩ = 0 := by
    rintro u ⟨v, rfl⟩
    let v' : Y → ℝ := fun y => if h : y ∈ Y₀ then v ⟨y, h⟩ else 0
    have hsum : M.mulVecLin v' = (M.submatrix id (fun y : Y₀ => y.1)).mulVecLin v := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        id_eq, v']
      rw [← Finset.sum_subset (Finset.subset_univ Y₀) (fun y _ hy => by simp [hy])]
      rw [← Finset.sum_coe_sort Y₀ (fun y => M x y * if h : y ∈ Y₀ then v ⟨y, h⟩ else 0)]
      refine Finset.sum_congr rfl fun y _ => by simp [y.2]
    refine ⟨⟨v', hsum⟩, ?_⟩
    ext x
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [hzero x.1 x.2 y.1 y.2, zero_mul]
  let emb : (LinearMap.range (M.submatrix id (fun y : Y₀ => y.1)).mulVecLin) →ₗ[ℝ]
      LinearMap.ker π :=
    { toFun := fun u => ⟨⟨u.1, (hmem_ker u.1 u.2).choose⟩, (hmem_ker u.1 u.2).choose_spec⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact Subtype.ext (congr_arg (fun z => z.1.1) hab)
  have hker_ge : (M.submatrix id (fun y : Y₀ => y.1)).rank ≤ Module.finrank ℝ (LinearMap.ker π) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hrange_fin : (M.submatrix (fun x : X₀ => x.1) id).rank =
      Module.finrank ℝ (LinearMap.range π) := by
    unfold Matrix.rank; rw [hrange_eq]
  have hW_fin : Module.finrank ℝ W = M.rank := rfl
  omega

/-- Rank of `J - M` is at most `M.rank + 1`, where `J` is the all-ones matrix. -/
private lemma rank_allOnes_sub_le {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) :
    (Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ)) - M).rank ≤ M.rank + 1 := by
  let J : Matrix X Y ℝ := Matrix.of fun _ _ => 1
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
  unfold Matrix.rank
  have hneg : (-M).mulVecLin = -M.mulVecLin := by ext v x; simp
  change Module.finrank ℝ (LinearMap.range (J - M).mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range M.mulVecLin) + 1
  rw [sub_eq_add_neg, Matrix.mulVecLin_add, hneg]
  have h1 := Submodule.finrank_mono (LinearMap.range_add_le J.mulVecLin (-M.mulVecLin))
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range J.mulVecLin) (LinearMap.range (-M.mulVecLin))
  rw [LinearMap.range_neg] at h1 h2
  have hJ : Module.finrank ℝ (LinearMap.range J.mulVecLin) ≤ 1 := hJrank
  omega

/-- **Block Rank Splitting**: If `f : X → Y → Bool` is monochromatic on `X₀ × Y₀` and
`(commMatrix f).rank ≤ r`, then either the submatrix on `X₀ × Y` or the submatrix on `X × Y₀`
has rank at most `(r + 1) / 2 + 1`. -/
lemma block_rank_split {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (r : ℕ) (hrank : (commMatrix f).rank ≤ r)
    (X₀ : Finset X) (Y₀ : Finset Y) (b : Bool)
    (hmono : ∀ x ∈ X₀, ∀ y ∈ Y₀, f x y = b) :
    (commMatrix (fun (x : X₀) (y : Y) => f x.1 y)).rank ≤ (r + 1) / 2 + 1 ∨
    (commMatrix (fun (x : X) (y : Y₀) => f x y.1)).rank ≤ (r + 1) / 2 + 1 := by
  let M := commMatrix f
  have hMrank : M.rank ≤ r := hrank
  have hsubX : commMatrix (fun (x : X₀) (y : Y) => f x.1 y) = M.submatrix (fun x : X₀ => x.1) id := by
    ext x y; rfl
  have hsubY : commMatrix (fun (x : X) (y : Y₀) => f x y.1) = M.submatrix id (fun y : Y₀ => y.1) := by
    ext x y; rfl
  rw [hsubX, hsubY]
  cases b with
  | false =>
    have hzero : ∀ x ∈ X₀, ∀ y ∈ Y₀, M x y = 0 := by
      intro x hx y hy; simp [M, commMatrix, hmono x hx y hy]
    have hsum := rank_add_rank_le_of_zero_block M X₀ Y₀ hzero
    by_cases hle : (M.submatrix (fun x : X₀ => x.1) id).rank ≤ (r + 1) / 2 + 1
    · exact Or.inl hle
    · exact Or.inr (by omega)
  | true =>
    let J : Matrix X Y ℝ := Matrix.of fun _ _ => 1
    let M' : Matrix X Y ℝ := J - M
    have hzero : ∀ x ∈ X₀, ∀ y ∈ Y₀, M' x y = 0 := by
      intro x hx y hy; simp [M', J, M, commMatrix, hmono x hx y hy]
    have hM'rank : M'.rank ≤ r + 1 := (rank_allOnes_sub_le M).trans (by omega)
    have hsum := rank_add_rank_le_of_zero_block M' X₀ Y₀ hzero
    have hbackX : M.submatrix (fun x : X₀ => x.1) id =
        Matrix.of (fun (_ : X₀) (_ : Y) => (1 : ℝ)) - M'.submatrix (fun x : X₀ => x.1) id := by
      ext x y; simp [M', J]
    have hbackY : M.submatrix id (fun y : Y₀ => y.1) =
        Matrix.of (fun (_ : X) (_ : Y₀) => (1 : ℝ)) - M'.submatrix id (fun y : Y₀ => y.1) := by
      ext x y; simp [M', J]
    have hleX : (M.submatrix (fun x : X₀ => x.1) id).rank ≤
        (M'.submatrix (fun x : X₀ => x.1) id).rank + 1 := by
      rw [hbackX]; exact rank_allOnes_sub_le _
    have hleY : (M.submatrix id (fun y : Y₀ => y.1)).rank ≤
        (M'.submatrix id (fun y : Y₀ => y.1)).rank + 1 := by
      rw [hbackY]; exact rank_allOnes_sub_le _
    by_cases hle : (M'.submatrix (fun x : X₀ => x.1) id).rank ≤ (r + 1) / 2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-! ### Part 4: Trivial Protocol and Nisan–Wigderson Leaf-Count Recursion -/

/-- Any Boolean function `f : X → Y → Bool` on a finite domain `X` has a deterministic protocol
with at most `2 * Fintype.card X + 1` leaves (Alice sends her input element by element, and Bob
replies with the single output bit). -/
private lemma exists_trivial_protocol {X Y : Type*} [Fintype X] (f : X → Y → Bool) :
    ∃ P : Protocol X Y, P.eval = f ∧ leaves P ≤ 2 * Fintype.card X + 1 := by
  classical
  suffices h : ∀ (S : Finset X),
      ∃ P : Protocol X Y, (∀ x ∈ S, ∀ y, P.eval x y = f x y) ∧ leaves P ≤ 2 * S.card + 1 by
    obtain ⟨P, hPeval, hPleaves⟩ := h Finset.univ
    exact ⟨P, funext fun x => funext fun y => hPeval x (Finset.mem_univ x) y,
      by simpa only [Finset.card_univ] using hPleaves⟩
  intro S
  induction S using Finset.induction with
  | empty =>
    exact ⟨.leaf false, fun _ hx => (Finset.notMem_empty _ hx).elim, by simp [leaves]⟩
  | @insert x₀ S hx₀ ih =>
    obtain ⟨P₀, hP₀eval, hP₀leaves⟩ := ih
    let P : Protocol X Y :=
      .sendLeft (fun x => decide (x = x₀))
        (fun b => if b then .sendRight (fun y => f x₀ y) (fun c => .leaf c) else P₀)
    refine ⟨P, ?_, ?_⟩
    · intro x hx y
      dsimp only [P, Protocol.eval]
      by_cases hxx₀ : x = x₀
      · subst hxx₀; simp [Protocol.eval]
      · simp only [decide_eq_false hxx₀, Bool.false_eq_true, ↓reduceIte]
        have hxS : x ∈ S := (Finset.mem_insert.mp hx).resolve_left hxx₀
        exact hP₀eval x hxS y
    · have hcard : (insert x₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hx₀
      have hl : leaves P = leaves P₀ + 2 := by
        simp only [P, leaves, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Helper: `(k + 1) ^ 2 ≤ 4 ^ (k + 1)` for all `k : ℕ`. -/
private lemma succ_sq_le_four_pow (k : ℕ) : (k + 1) ^ 2 ≤ 4 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h4 : (k + 2) ^ 2 ≤ 4 * (k + 1) ^ 2 := by
      have h1 : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
      have h2 : 4 * (k + 1) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
      omega
    calc (k + 2) ^ 2 ≤ 4 * (k + 1) ^ 2 := h4
      _ ≤ 4 * 4 ^ (k + 1) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 2) := by ring

/-- Helper: arithmetic bound for the Nisan–Wigderson outer recursion step (`r ≥ 6`). -/
private lemma nw_leaf_step_bound {r m n K : ℕ} (hr5 : 5 < r) (hm : 0 < m) (hn : 0 < n)
    (hm_r : m ≤ 2 ^ r) (hn_r : n ≤ 2 ^ r)
    (hK_def : K = 10000000 * (Nat.sqrt (r + 1) + 1)) :
    (1 + (4 : ℝ) * (2 : ℝ) ^ K * Real.log ((m : ℝ) * (n : ℝ))) *
      (2 : ℝ) ^ (200000000 * Real.sqrt ((r + 1) / 2 + 1 : ℕ) + 7) ≤
      (2 : ℝ) ^ (200000000 * Real.sqrt r + 7) := by
  let r' : ℕ := (r + 1) / 2 + 1
  have hmn_le : (m : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hm_r
    have hn' : (n : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hn_r
    calc (m : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ r :=
          mul_le_mul hm' hn' (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 * r) := by rw [← pow_add, two_mul]
  have hlog_mn : Real.log ((m : ℝ) * (n : ℝ)) ≤ 2 * (r : ℝ) := by
    calc Real.log ((m : ℝ) * (n : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (2 * r)) := Real.log_le_log (by positivity) hmn_le
      _ = ((2 * r : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * r)
      _ ≤ ((2 * r : ℕ) : ℝ) * 1 := by
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 2 * (r : ℝ) := by push_cast; ring
  have hfac_le : 1 + (4 : ℝ) * (2 : ℝ) ^ K * Real.log ((m : ℝ) * (n : ℝ)) ≤
      (2 : ℝ) ^ ((K + 2 * Nat.sqrt r + 6 : ℕ) : ℝ) := by
    have hr_le_sq : r ≤ (Nat.sqrt r + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt r; nlinarith
    have hsq_pow : (Nat.sqrt r + 1) ^ 2 ≤ 4 ^ (Nat.sqrt r + 1) := succ_sq_le_four_pow (Nat.sqrt r)
    have hr_pow : (r : ℝ) ≤ (2 : ℝ) ^ (2 * Nat.sqrt r + 2) := by
      have h1 : r ≤ 2 ^ (2 * Nat.sqrt r + 2) := by
        calc r ≤ 4 ^ (Nat.sqrt r + 1) := hr_le_sq.trans hsq_pow
          _ = (2 ^ 2) ^ (Nat.sqrt r + 1) := by norm_num
          _ = 2 ^ (2 * Nat.sqrt r + 2) := by rw [← pow_mul]; ring_nf
      exact_mod_cast h1
    have h1_le : (1 : ℝ) ≤ 8 * (r : ℝ) * (2 : ℝ) ^ K := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      nlinarith
    have hMlog : (4 : ℝ) * (2 : ℝ) ^ K * Real.log ((m : ℝ) * (n : ℝ)) ≤ 8 * (r : ℝ) * (2 : ℝ) ^ K := by
      have h1 := mul_le_mul_of_nonneg_left hlog_mn (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ K)
      have h2 : (4 : ℝ) * (2 : ℝ) ^ K * (2 * (r : ℝ)) = 8 * (r : ℝ) * (2 : ℝ) ^ K := by ring
      linarith
    calc 1 + (4 : ℝ) * (2 : ℝ) ^ K * Real.log ((m : ℝ) * (n : ℝ))
        ≤ 16 * (r : ℝ) * (2 : ℝ) ^ K := by linarith
      _ ≤ 16 * (2 : ℝ) ^ (2 * Nat.sqrt r + 2) * (2 : ℝ) ^ K := by
          have : 16 * (r : ℝ) ≤ 16 * (2 : ℝ) ^ (2 * Nat.sqrt r + 2) := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (2 : ℝ) ^ (K + 2 * Nat.sqrt r + 6) := by
          have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          rw [h16, ← pow_add, ← pow_add]
          congr 1; omega
      _ = (2 : ℝ) ^ ((K + 2 * Nat.sqrt r + 6 : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
  have hsqrt_r' : Real.sqrt r' ≤ (7 / 8 : ℝ) * Real.sqrt r := by
    have hr'_r : (r' : ℝ) ≤ (49 / 64 : ℝ) * (r : ℝ) := by
      have hnat : 64 * r' ≤ 49 * r := by dsimp [r']; omega
      have hcast : (64 : ℝ) * (r' : ℝ) ≤ (49 : ℝ) * (r : ℝ) := by exact_mod_cast hnat
      linarith
    calc Real.sqrt r' ≤ Real.sqrt ((49 / 64 : ℝ) * (r : ℝ)) := Real.sqrt_le_sqrt hr'_r
      _ = Real.sqrt (49 / 64 : ℝ) * Real.sqrt r := Real.sqrt_mul (by norm_num) _
      _ = (7 / 8 : ℝ) * Real.sqrt r := by
          have : (49 / 64 : ℝ) = (7 / 8 : ℝ) ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
  have hsqrt_r_ge2 : (2 : ℝ) ≤ Real.sqrt r := by
    have h4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4 ≤ r)
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt h4
  have hnat_sqrt_le : (Nat.sqrt r : ℝ) ≤ Real.sqrt r := by
    have hsq : ((Nat.sqrt r : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) := by
      rw [sq]; exact_mod_cast Nat.sqrt_le r
    calc (Nat.sqrt r : ℝ) = Real.sqrt ((Nat.sqrt r : ℝ) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hsq
  have hnat_sqrt_succ : (Nat.sqrt (r + 1) : ℝ) ≤ Real.sqrt r + 1 := by
    have hsq : ((Nat.sqrt (r + 1) : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) + 1 := by
      rw [sq]; exact_mod_cast Nat.sqrt_le (r + 1)
    have hle : (r : ℝ) + 1 ≤ (Real.sqrt r + 1) ^ 2 := by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r)
      nlinarith [Real.sqrt_nonneg r]
    calc (Nat.sqrt (r + 1) : ℝ) = Real.sqrt ((Nat.sqrt (r + 1) : ℝ) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((Real.sqrt r + 1) ^ 2) := Real.sqrt_le_sqrt (hsq.trans hle)
      _ = Real.sqrt r + 1 := Real.sqrt_sq (by positivity)
  have hexp_le : ((K + 2 * Nat.sqrt r + 6 : ℕ) : ℝ) + (200000000 * Real.sqrt r' + 7) ≤
      200000000 * Real.sqrt r + 7 := by
    have hK_cast : ((K + 2 * Nat.sqrt r + 6 : ℕ) : ℝ) =
        10000000 * ((Nat.sqrt (r + 1) : ℝ) + 1) + 2 * (Nat.sqrt r : ℝ) + 6 := by
      rw [hK_def]; push_cast; ring
    rw [hK_cast]
    linarith
  have hL'_pos : (0 : ℝ) < (2 : ℝ) ^ (200000000 * Real.sqrt r' + 7) :=
    Real.rpow_pos_of_pos (by norm_num) _
  calc (1 + (4 : ℝ) * (2 : ℝ) ^ K * Real.log ((m : ℝ) * (n : ℝ))) *
        (2 : ℝ) ^ (200000000 * Real.sqrt r' + 7)
      ≤ (2 : ℝ) ^ ((K + 2 * Nat.sqrt r + 6 : ℕ) : ℝ) *
        (2 : ℝ) ^ (200000000 * Real.sqrt r' + 7) :=
        mul_le_mul_of_nonneg_right hfac_le hL'_pos.le
    _ = (2 : ℝ) ^ (((K + 2 * Nat.sqrt r + 6 : ℕ) : ℝ) + (200000000 * Real.sqrt r' + 7)) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (200000000 * Real.sqrt r + 7) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le

/-- **Nisan–Wigderson Leaf-Count Recursion**: For every `r : ℕ` and every finite nonempty `X, Y`
and `f : X → Y → Bool` with `(commMatrix f).rank ≤ r`, there exists a protocol `P` computing `f`
with `(leaves P : ℝ) ≤ (2 : ℝ) ^ (200000000 * Real.sqrt r + 7)`. -/
theorem exists_protocol_leaves_bound :
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y]
      (_hX : 0 < Fintype.card X) (_hY : 0 < Fintype.card Y)
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      ∃ P : Protocol X Y, P.eval = f ∧
        (leaves P : ℝ) ≤ (2 : ℝ) ^ (200000000 * Real.sqrt r + 7) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro X Y _ _ hX hY f hrank
    -- Step 1: Deduplicate rows and columns so domain sizes are ≤ 2^r
    obtain ⟨m, n, pX, pY, f', hm, hn, hm_le, hn_le, hf'_rank, hf'_eq⟩ :=
      dedup_rows_cols hX hY f
    have hf'_r : (commMatrix f').rank ≤ r := hf'_rank.trans hrank
    have hm_r : m ≤ 2 ^ r := hm_le.trans (Nat.pow_le_pow_right (by norm_num) hrank)
    have hn_r : n ≤ 2 ^ r := hn_le.trans (Nat.pow_le_pow_right (by norm_num) hrank)
    -- Suffices to build a protocol P' for f' and pull back along (pX, pY)
    suffices hP' : ∃ P' : Protocol (Fin m) (Fin n), P'.eval = f' ∧
        (leaves P' : ℝ) ≤ (2 : ℝ) ^ (200000000 * Real.sqrt r + 7) by
      obtain ⟨P', hP'eval, hP'leaves⟩ := hP'
      refine ⟨pullback pX pY P', ?_, ?_⟩
      · funext x y
        rw [eval_pullback, hP'eval, hf'_eq]
      · rw [leaves_pullback]; exact hP'leaves
    -- Base case: r ≤ 5
    by_cases hr5 : r ≤ 5
    · obtain ⟨P', hP'eval, hP'leaves⟩ := exists_trivial_protocol f'
      refine ⟨P', hP'eval, ?_⟩
      have hm32 : m ≤ 32 := hm_r.trans (Nat.pow_le_pow_right (by norm_num) hr5)
      have hL128 : leaves P' ≤ 128 := by
        rw [Fintype.card_fin] at hP'leaves; omega
      have hL_r : (leaves P' : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by
        have h128 : (128 : ℝ) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
        rw [← h128]; exact_mod_cast hL128
      exact hL_r.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Real.sqrt_nonneg r]))
    -- Inductive step: r ≥ 6
    push Not at hr5
    let r' : ℕ := (r + 1) / 2 + 1
    have hr'_lt : r' < r := by dsimp [r']; omega
    obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = 10000000 * (Nat.sqrt (r + 1) + 1) := ⟨_, rfl⟩
    obtain ⟨M_fac, hM_def⟩ : ∃ M_fac : ℝ, M_fac = (4 : ℝ) * (2 : ℝ) ^ K := ⟨_, rfl⟩
    have hM_pos : 0 < M_fac := by rw [hM_def]; positivity
    have hM_gt1 : (1 : ℝ) < M_fac := by
      have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      rw [hM_def]; linarith
    obtain ⟨L', hL'_def⟩ : ∃ L' : ℝ, L' = (2 : ℝ) ^ (200000000 * Real.sqrt r' + 7) := ⟨_, rfl⟩
    have hL'_pos : 0 < L' := by rw [hL'_def]; exact Real.rpow_pos_of_pos (by norm_num) _
    -- Inner induction on |A| + |B| for nonempty A : Finset (Fin m), B : Finset (Fin n)
    have hinner : ∀ (s : ℕ) (A : Finset (Fin m)) (B : Finset (Fin n)),
        A.card + B.card = s → A.Nonempty → B.Nonempty →
        (commMatrix (fun (x : A) (y : B) => f' x.1 y.1)).rank ≤ r →
        ∃ P : Protocol A B, P.eval = (fun x y => f' x.1 y.1) ∧
          (leaves P : ℝ) ≤ (1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ))) * L' := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s ih_s =>
        intro A B hs hAne hBne hAB_rank
        have hApos : 0 < Fintype.card A := by
          rw [Fintype.card_coe]; exact Finset.card_pos.mpr hAne
        have hBpos : 0 < Fintype.card B := by
          rw [Fintype.card_coe]; exact Finset.card_pos.mpr hBne
        -- Apply Theorem 1.1 (exists_monochromatic_subrectangle) to f'|_{A × B}
        obtain ⟨X₀, Y₀, b, hX₀c, hY₀c, hmono⟩ :=
          Monochromatic.exists_monochromatic_subrectangle hApos hBpos (fun (x : A) (y : B) => f' x.1 y.1)
        -- Since rank(f'|_{A × B}) ≤ r, K₀ ≤ K, so A.card ≤ 4 * 2^K * X₀.card and B.card ≤ 4 * 2^K * Y₀.card
        have hK₀_le : 10000000 * (Nat.sqrt ((Matrix.of (fun (x : A) (y : B) =>
            if f' x.1 y.1 then (1 : ℝ) else 0)).rank + 1) + 1) ≤ K := by
          rw [hK_def]
          have hreq : (Matrix.of (fun (x : A) (y : B) =>
              if f' x.1 y.1 then (1 : ℝ) else 0)).rank =
              (commMatrix (fun (x : A) (y : B) => f' x.1 y.1)).rank := rfl
          rw [hreq]
          exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.succ_le_succ hAB_rank)))
        have h2K₀_le : 2 ^ (10000000 * (Nat.sqrt ((Matrix.of (fun (x : A) (y : B) =>
            if f' x.1 y.1 then (1 : ℝ) else 0)).rank + 1) + 1)) ≤ 2 ^ K :=
          Nat.pow_le_pow_right (by norm_num) hK₀_le
        have hX₀_big : A.card ≤ 4 * 2 ^ K * X₀.card := by
          rw [Fintype.card_coe] at hX₀c
          exact hX₀c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2K₀_le))
        have hY₀_big : B.card ≤ 4 * 2 ^ K * Y₀.card := by
          rw [Fintype.card_coe] at hY₀c
          exact hY₀c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2K₀_le))
        have hX₀_ne : X₀.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp; rw [hemp, Finset.card_empty, mul_zero] at hX₀_big
          have := Finset.card_pos.mpr hAne; omega
        have hY₀_ne : Y₀.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp; rw [hemp, Finset.card_empty, mul_zero] at hY₀_big
          have := Finset.card_pos.mpr hBne; omega
        -- Apply block_rank_split
        have hsplit := block_rank_split (fun (x : A) (y : B) => f' x.1 y.1) r hAB_rank X₀ Y₀ b hmono
        have hlog_nonneg : 0 ≤ Real.log ((A.card : ℝ) * (B.card : ℝ)) := by
          apply Real.log_nonneg
          have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr hAne
          have hB1 : (1 : ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.mpr hBne
          nlinarith
        rcases hsplit with hleft | hright
        · -- Case 1: rank on X₀ × B ≤ r'
          obtain ⟨P₁, hP₁eval, hP₁leaves⟩ := ih r' hr'_lt X₀ B
            (by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hX₀_ne) hBpos
            (fun x y => f' x.1.1 y.1) hleft
          rw [← hL'_def] at hP₁leaves
          -- Let A' = A \ (X₀.image Subtype.val)
          let A' : Finset (Fin m) := A.filter (fun x => ∀ h : x ∈ A, (⟨x, h⟩ : A) ∉ X₀)
          have hA'_card : A'.card + X₀.card = A.card := by
            have hbij : A'.card = (Finset.univ \ X₀ : Finset A).card := by
              refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx).1
              · intro x₁ _ x₂ _ h; exact congr_arg Subtype.val h
              · intro x hx
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
                exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, fun _ => hx⟩, rfl⟩
            rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
            have hle : X₀.card ≤ A.card := by
              simpa [Fintype.card_coe] using Finset.card_le_univ X₀
            omega
          by_cases hA'_empty : A' = ∅
          · -- All of A is in X₀! Just lift P₁ directly
            have hX₀_all : ∀ x : A, x ∈ X₀ := by
              intro x; by_contra hnx
              have hmem : x.1 ∈ A' := Finset.mem_filter.mpr ⟨x.2, fun _ => hnx⟩
              rw [hA'_empty] at hmem; exact Finset.notMem_empty _ hmem
            let P : Protocol A B := pullback (fun x => ⟨x, hX₀_all x⟩) id P₁
            refine ⟨P, ?_, ?_⟩
            · funext x y; rw [eval_pullback, hP₁eval]; rfl
            · rw [leaves_pullback]
              have hge1 : 1 ≤ 1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ)) := by
                have := mul_nonneg hM_pos.le hlog_nonneg; linarith
              calc (leaves P₁ : ℝ) ≤ L' := hP₁leaves
                _ ≤ (1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ))) * L' :=
                    le_mul_of_one_le_left hL'_pos.le hge1
          · -- Both X₀ and A' are nonempty! Recurse on A' × B
            have hA'_ne : A'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA'_empty
            have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
            have hA'_rank : (commMatrix (fun (x : A') (y : B) => f' x.1 y.1)).rank ≤ r := by
              have hsub : commMatrix (fun (x : A') (y : B) => f' x.1 y.1) =
                  (commMatrix (fun (x : A) (y : B) => f' x.1 y.1)).submatrix
                    (fun x : A' => ⟨x.1, hA'_sub x.2⟩) id := by ext x y; rfl
              rw [hsub]
              exact (Monochromatic.rank_submatrix_le _ _ _).trans hAB_rank
            have hlt_s : A'.card + B.card < s := by
              have hX₀p : 0 < X₀.card := Finset.card_pos.mpr hX₀_ne
              omega
            obtain ⟨P₂, hP₂eval, hP₂leaves⟩ := ih_s (A'.card + B.card) hlt_s A' B rfl hA'_ne hBne hA'_rank
            -- Combine P₁ (on X₀) and P₂ (on A') via Alice sending decide (x ∈ X₀)
            have hA'_pos : (0 : ℝ) < A'.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hA'_ne)
            obtain ⟨x₁, hx₁⟩ := hX₀_ne
            obtain ⟨x₂, hx₂⟩ := hA'_ne
            let proj₁ : A → X₀ := fun x => if h : x ∈ X₀ then ⟨x, h⟩ else ⟨x₁, hx₁⟩
            let proj₂ : A → A' := fun x =>
              if h : x.1 ∈ A' then ⟨x.1, h⟩ else ⟨x₂, hx₂⟩
            let P : Protocol A B :=
              .sendLeft (fun x => decide (x ∈ X₀))
                (fun b => if b then pullback proj₁ id P₁ else pullback proj₂ id P₂)
            refine ⟨P, ?_, ?_⟩
            · funext x y
              dsimp only [P, Protocol.eval]
              by_cases hx : x ∈ X₀
              · rw [decide_eq_true hx]
                simp only [↓reduceIte, eval_pullback, hP₁eval, proj₁, hx, ↓reduceDIte, id_eq]
              · have hxA' : x.1 ∈ A' := Finset.mem_filter.mpr ⟨x.2, fun _ => hx⟩
                rw [decide_eq_false hx]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_pullback,
                  hP₂eval, proj₂, hxA', ↓reduceDIte, id_eq]
            · -- Bound leaves P = leaves P₁ + leaves P₂
              have hP_leaves : (leaves P : ℝ) = (leaves P₁ : ℝ) + (leaves P₂ : ℝ) := by
                simp only [P, leaves, Bool.false_eq_true, ↓reduceIte, leaves_pullback, Nat.cast_add]
                ring
              -- Log drop: M_fac * log (A'.card * B.card) ≤ M_fac * log (A.card * B.card) - 1
              have hA'_ratio : (A'.card : ℝ) ≤ (1 - 1 / M_fac) * (A.card : ℝ) := by
                have hX₀_r : (A.card : ℝ) ≤ M_fac * (X₀.card : ℝ) := by
                  rw [hM_def]; exact_mod_cast hX₀_big
                have hsum_r : (A'.card : ℝ) + (X₀.card : ℝ) = (A.card : ℝ) := by
                  exact_mod_cast hA'_card
                have h1 : (A.card : ℝ) / M_fac ≤ (X₀.card : ℝ) :=
                  (div_le_iff₀ hM_pos).mpr (by linarith)
                have h2 : (1 - 1 / M_fac) * (A.card : ℝ) = (A.card : ℝ) - (A.card : ℝ) / M_fac := by
                  ring
                linarith
              have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
              have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
              have h1sub_pos : 0 < 1 - 1 / M_fac := by
                have : 1 / M_fac < 1 := (div_lt_one hM_pos).mpr hM_gt1
                linarith
              have hlog_drop : Real.log ((A'.card : ℝ) * (B.card : ℝ)) ≤
                  Real.log ((A.card : ℝ) * (B.card : ℝ)) - 1 / M_fac := by
                have hmul_le : (A'.card : ℝ) * (B.card : ℝ) ≤
                    (1 - 1 / M_fac) * ((A.card : ℝ) * (B.card : ℝ)) := by nlinarith
                calc Real.log ((A'.card : ℝ) * (B.card : ℝ))
                    ≤ Real.log ((1 - 1 / M_fac) * ((A.card : ℝ) * (B.card : ℝ))) :=
                      Real.log_le_log (by positivity) hmul_le
                  _ = Real.log (1 - 1 / M_fac) + Real.log ((A.card : ℝ) * (B.card : ℝ)) :=
                      Real.log_mul (ne_of_gt h1sub_pos) (by positivity)
                  _ ≤ -(1 / M_fac) + Real.log ((A.card : ℝ) * (B.card : ℝ)) := by
                      have := Real.log_le_sub_one_of_pos h1sub_pos
                      linarith
                  _ = Real.log ((A.card : ℝ) * (B.card : ℝ)) - 1 / M_fac := by ring
              have hM_drop : M_fac * Real.log ((A'.card : ℝ) * (B.card : ℝ)) ≤
                  M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ)) - 1 := by
                have := mul_le_mul_of_nonneg_left hlog_drop hM_pos.le
                have hcancel : M_fac * (1 / M_fac) = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
                linarith
              rw [hP_leaves]
              calc (leaves P₁ : ℝ) + (leaves P₂ : ℝ)
                  ≤ L' + (1 + M_fac * Real.log ((A'.card : ℝ) * (B.card : ℝ))) * L' :=
                    add_le_add hP₁leaves hP₂leaves
                _ = (2 + M_fac * Real.log ((A'.card : ℝ) * (B.card : ℝ))) * L' := by ring
                _ ≤ (1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ))) * L' :=
                    mul_le_mul_of_nonneg_right (by linarith) hL'_pos.le
        · -- Case 2: rank on A × Y₀ ≤ r' (symmetric!)
          obtain ⟨P₁, hP₁eval, hP₁leaves⟩ := ih r' hr'_lt A Y₀
            hApos (by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hY₀_ne)
            (fun x y => f' x.1 y.1.1) hright
          rw [← hL'_def] at hP₁leaves
          let B' : Finset (Fin n) := B.filter (fun y => ∀ h : y ∈ B, (⟨y, h⟩ : B) ∉ Y₀)
          have hB'_card : B'.card + Y₀.card = B.card := by
            have hbij : B'.card = (Finset.univ \ Y₀ : Finset B).card := by
              refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
              · intro y hy
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
                exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy).1
              · intro y₁ _ y₂ _ h; exact congr_arg Subtype.val h
              · intro y hy
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
                exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, fun _ => hy⟩, rfl⟩
            rw [hbij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe]
            have hle : Y₀.card ≤ B.card := by
              simpa [Fintype.card_coe] using Finset.card_le_univ Y₀
            omega
          by_cases hB'_empty : B' = ∅
          · have hY₀_all : ∀ y : B, y ∈ Y₀ := by
              intro y; by_contra hny
              have hmem : y.1 ∈ B' := Finset.mem_filter.mpr ⟨y.2, fun _ => hny⟩
              rw [hB'_empty] at hmem; exact Finset.notMem_empty _ hmem
            let P : Protocol A B := pullback id (fun y => ⟨y, hY₀_all y⟩) P₁
            refine ⟨P, ?_, ?_⟩
            · funext x y; rw [eval_pullback, hP₁eval]; rfl
            · rw [leaves_pullback]
              have hge1 : 1 ≤ 1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ)) := by
                have := mul_nonneg hM_pos.le hlog_nonneg; linarith
              calc (leaves P₁ : ℝ) ≤ L' := hP₁leaves
                _ ≤ (1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ))) * L' :=
                    le_mul_of_one_le_left hL'_pos.le hge1
          · have hB'_ne : B'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB'_empty
            have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
            have hB'_rank : (commMatrix (fun (x : A) (y : B') => f' x.1 y.1)).rank ≤ r := by
              have hsub : commMatrix (fun (x : A) (y : B') => f' x.1 y.1) =
                  (commMatrix (fun (x : A) (y : B) => f' x.1 y.1)).submatrix
                    id (fun y : B' => ⟨y.1, hB'_sub y.2⟩) := by ext x y; rfl
              rw [hsub]
              exact (Monochromatic.rank_submatrix_le _ _ _).trans hAB_rank
            have hlt_s : A.card + B'.card < s := by
              have hY₀p : 0 < Y₀.card := Finset.card_pos.mpr hY₀_ne
              omega
            obtain ⟨P₂, hP₂eval, hP₂leaves⟩ := ih_s (A.card + B'.card) hlt_s A B' rfl hAne hB'_ne hB'_rank
            have hB'_pos : (0 : ℝ) < B'.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB'_ne)
            obtain ⟨y₁, hy₁⟩ := hY₀_ne
            obtain ⟨y₂, hy₂⟩ := hB'_ne
            let proj₁ : B → Y₀ := fun y => if h : y ∈ Y₀ then ⟨y, h⟩ else ⟨y₁, hy₁⟩
            let proj₂ : B → B' := fun y =>
              if h : y.1 ∈ B' then ⟨y.1, h⟩ else ⟨y₂, hy₂⟩
            let P : Protocol A B :=
              .sendRight (fun y => decide (y ∈ Y₀))
                (fun b => if b then pullback id proj₁ P₁ else pullback id proj₂ P₂)
            refine ⟨P, ?_, ?_⟩
            · funext x y
              dsimp only [P, Protocol.eval]
              by_cases hy : y ∈ Y₀
              · rw [decide_eq_true hy]
                simp only [↓reduceIte, eval_pullback, hP₁eval, proj₁, hy, ↓reduceDIte, id_eq]
              · have hyB' : y.1 ∈ B' := Finset.mem_filter.mpr ⟨y.2, fun _ => hy⟩
                rw [decide_eq_false hy]
                simp only [Bool.false_eq_true, ↓reduceIte, eval_pullback,
                  hP₂eval, proj₂, hyB', ↓reduceDIte, id_eq]
            · have hP_leaves : (leaves P : ℝ) = (leaves P₁ : ℝ) + (leaves P₂ : ℝ) := by
                simp only [P, leaves, Bool.false_eq_true, ↓reduceIte, leaves_pullback, Nat.cast_add]
                ring
              have hB'_ratio : (B'.card : ℝ) ≤ (1 - 1 / M_fac) * (B.card : ℝ) := by
                have hY₀_r : (B.card : ℝ) ≤ M_fac * (Y₀.card : ℝ) := by
                  rw [hM_def]; exact_mod_cast hY₀_big
                have hsum_r : (B'.card : ℝ) + (Y₀.card : ℝ) = (B.card : ℝ) := by
                  exact_mod_cast hB'_card
                have h1 : (B.card : ℝ) / M_fac ≤ (Y₀.card : ℝ) :=
                  (div_le_iff₀ hM_pos).mpr (by linarith)
                have h2 : (1 - 1 / M_fac) * (B.card : ℝ) = (B.card : ℝ) - (B.card : ℝ) / M_fac := by
                  ring
                linarith
              have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
              have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
              have h1sub_pos : 0 < 1 - 1 / M_fac := by
                have : 1 / M_fac < 1 := (div_lt_one hM_pos).mpr hM_gt1
                linarith
              have hlog_drop : Real.log ((A.card : ℝ) * (B'.card : ℝ)) ≤
                  Real.log ((A.card : ℝ) * (B.card : ℝ)) - 1 / M_fac := by
                have hmul_le : (A.card : ℝ) * (B'.card : ℝ) ≤
                    (1 - 1 / M_fac) * ((A.card : ℝ) * (B.card : ℝ)) := by nlinarith
                calc Real.log ((A.card : ℝ) * (B'.card : ℝ))
                    ≤ Real.log ((1 - 1 / M_fac) * ((A.card : ℝ) * (B.card : ℝ))) :=
                      Real.log_le_log (by positivity) hmul_le
                  _ = Real.log (1 - 1 / M_fac) + Real.log ((A.card : ℝ) * (B.card : ℝ)) :=
                      Real.log_mul (ne_of_gt h1sub_pos) (by positivity)
                  _ ≤ -(1 / M_fac) + Real.log ((A.card : ℝ) * (B.card : ℝ)) := by
                      have := Real.log_le_sub_one_of_pos h1sub_pos
                      linarith
                  _ = Real.log ((A.card : ℝ) * (B.card : ℝ)) - 1 / M_fac := by ring
              have hM_drop : M_fac * Real.log ((A.card : ℝ) * (B'.card : ℝ)) ≤
                  M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ)) - 1 := by
                have := mul_le_mul_of_nonneg_left hlog_drop hM_pos.le
                have hcancel : M_fac * (1 / M_fac) = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
                linarith
              rw [hP_leaves]
              calc (leaves P₁ : ℝ) + (leaves P₂ : ℝ)
                  ≤ L' + (1 + M_fac * Real.log ((A.card : ℝ) * (B'.card : ℝ))) * L' :=
                    add_le_add hP₁leaves hP₂leaves
                _ = (2 + M_fac * Real.log ((A.card : ℝ) * (B'.card : ℝ))) * L' := by ring
                _ ≤ (1 + M_fac * Real.log ((A.card : ℝ) * (B.card : ℝ))) * L' :=
                    mul_le_mul_of_nonneg_right (by linarith) hL'_pos.le
    -- Apply hinner to A = Finset.univ, B = Finset.univ
    have hAne_u : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; exact hm)
    have hBne_u : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
    have hrank_u : (commMatrix (fun (x : (Finset.univ : Finset (Fin m)))
        (y : (Finset.univ : Finset (Fin n))) => f' x.1 y.1)).rank ≤ r := by
      have hsub : commMatrix (fun (x : (Finset.univ : Finset (Fin m)))
          (y : (Finset.univ : Finset (Fin n))) => f' x.1 y.1) =
          (commMatrix f').submatrix Subtype.val Subtype.val := by ext x y; rfl
      rw [hsub]
      exact (Monochromatic.rank_submatrix_le _ _ _).trans hf'_r
    obtain ⟨Pu, hPu_eval, hPu_leaves⟩ :=
      hinner _ Finset.univ Finset.univ rfl hAne_u hBne_u hrank_u
    let P' : Protocol (Fin m) (Fin n) :=
      pullback (fun x => ⟨x, Finset.mem_univ x⟩) (fun y => ⟨y, Finset.mem_univ y⟩) Pu
    refine ⟨P', ?_, ?_⟩
    · funext x y; rw [eval_pullback, hPu_eval]
    · rw [leaves_pullback]
      have hcard_u : ((Finset.univ : Finset (Fin m)).card : ℝ) *
          ((Finset.univ : Finset (Fin n)).card : ℝ) = (m : ℝ) * (n : ℝ) := by
        simp [Finset.card_univ, Fintype.card_fin]
      rw [hcard_u, hM_def, hL'_def] at hPu_leaves
      exact hPu_leaves.trans (nw_leaf_step_bound hr5 hm hn hm_r hn_r hK_def)

/-! ### Part 5: Final Communication Complexity Upper Bound -/

/-- **Sudakov–Tomon Upper Bound**: For every finite `X, Y` and `f : X → Y → Bool`,
`detCommComplexity f ≤ 800000000 * Real.sqrt (commMatrix f).rank + 800000000`. -/
theorem detCommComplexity_le_root_rank (X Y : Type) [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    (detCommComplexity f : ℝ) ≤
      800000000 * Real.sqrt (commMatrix f).rank + 800000000 := by
  by_cases hX : 0 < Fintype.card X
  · by_cases hY : 0 < Fintype.card Y
    · obtain ⟨P, hPeval, hPleaves⟩ :=
        exists_protocol_leaves_bound (commMatrix f).rank X Y hX hY f le_rfl
      obtain ⟨Q, hQeval, hQdep⟩ := exists_balanced_protocol_pow_two P
      have hQcomp : Q.eval = f := hQeval.trans hPeval
      have hdet_le : detCommComplexity f ≤ Q.depth :=
        Nat.sInf_le ⟨Q, hQcomp, le_rfl⟩
      have hQdep_r : (2 : ℝ) ^ (Q.depth : ℝ) ≤
          (2 : ℝ) ^ (800000000 * Real.sqrt (commMatrix f).rank + 28) := by
        have h1 : (2 : ℝ) ^ (Q.depth : ℝ) = ((2 ^ Q.depth : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; norm_cast
        have h2 : ((2 ^ Q.depth : ℕ) : ℝ) ≤ (leaves P : ℝ) ^ 4 := by
          exact_mod_cast hQdep
        have h3 : (leaves P : ℝ) ^ 4 ≤
            ((2 : ℝ) ^ (200000000 * Real.sqrt (commMatrix f).rank + 7)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hPleaves 4
        have h4 : ((2 : ℝ) ^ (200000000 * Real.sqrt (commMatrix f).rank + 7)) ^ 4 =
            (2 : ℝ) ^ (800000000 * Real.sqrt (commMatrix f).rank + 28) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        linarith
      have hQ_bound : (Q.depth : ℝ) ≤ 800000000 * Real.sqrt (commMatrix f).rank + 28 :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hQdep_r
      have hdet_r : (detCommComplexity f : ℝ) ≤ (Q.depth : ℝ) := by exact_mod_cast hdet_le
      linarith
    · -- Y is empty: trivial leaf protocol has depth 0
      have hY0 : IsEmpty Y := Fintype.card_eq_zero_iff.mp (by omega)
      have hdet0 : detCommComplexity f = 0 := by
        apply Nat.eq_zero_of_le_zero
        exact Nat.sInf_le ⟨.leaf false, funext fun x => funext fun y => hY0.elim y, le_rfl⟩
      rw [hdet0, Nat.cast_zero]
      positivity
  · -- X is empty: trivial leaf protocol has depth 0
    have hX0 : IsEmpty X := Fintype.card_eq_zero_iff.mp (by omega)
    have hdet0 : detCommComplexity f = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.sInf_le ⟨.leaf false, funext fun x => hX0.elim x, le_rfl⟩
    rw [hdet0, Nat.cast_zero]
    positivity

end ProtocolProof

end LogRankConjecture
