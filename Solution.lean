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
public import Solution.Protocol

/-!
# Sudakov–Tomon $O(\sqrt{\operatorname{rank}})$ Communication Complexity Upper Bound

Main entry point proving `LogRankConjecture.sudakov_tomon_root_rank_bound`
(B. Sudakov and I. Tomon, *Matrix discrepancy and the log-rank conjecture*,
Math. Program. 212 (2025), 567–579, arXiv:2311.18524).
-/

@[expose] public section

namespace LogRankConjecture

/--
**Sudakov–Tomon bound** [ST23]: there exists an absolute constant $C > 0$ such that every finite
two-party Boolean function $f$ satisfies
$D(f) \le C \sqrt{\operatorname{rank}_{\mathbb{R}}(M_f)} + C$.
-/
theorem sudakov_tomon_root_rank_bound :
    ∃ C > (0 : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (detCommComplexity f : ℝ) ≤ C * Real.sqrt (commMatrix f).rank + C :=
  ⟨800000000, by norm_num, fun X Y _ _ f => ProtocolProof.detCommComplexity_le_root_rank X Y f⟩

end LogRankConjecture
