# Log-Rank Conjecture: Sudakov–Tomon $O(\sqrt{\operatorname{rank}})$ Bound

## 1. Overview & Motivation

This repository contains a complete, self-contained Lean 4 formalization of the **Sudakov–Tomon theorem** on deterministic two-party communication complexity toward the **log-rank conjecture**:

$$D(f) \le C \sqrt{\operatorname{rank}_{\mathbb{R}}(M_f)} + C$$

for every finite Boolean function $f : X \times Y \to \{\mathrm{false}, \mathrm{true}\}$ and an explicit absolute constant $C > 0$ (formalized with $C = 8 \times 10^8$). This removes the logarithmic factor from Lovett's $O(\sqrt{r} \log r)$ bound (2014) and matches the target statement `LogRankConjecture.sudakov_tomon_root_rank_bound` in `google-deepmind/formal-conjectures` verbatim.

## 2. Target Statement & Upstream Alignment

- **Upstream repository**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
- **Upstream file**: [`FormalConjectures/Wikipedia/LogRankConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Wikipedia/LogRankConjecture.lean)
- **Upstream commit**: `384a0d0e79b08027ae992a3feda8fa75c794806a`
- **Alignment status**: `EXACT` (all 5 definitions `Protocol`, `Protocol.eval`, `Protocol.depth`, `detCommComplexity`, `commMatrix` and the theorem `LogRankConjecture.sudakov_tomon_root_rank_bound` match upstream verbatim).

```lean
theorem sudakov_tomon_root_rank_bound :
    ∃ C > (0 : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (detCommComplexity f : ℝ) ≤ C * Real.sqrt (commMatrix f).rank + C
```

## 3. Mathematical Proof Architecture

The formalization implements the complete proof chain of Sudakov–Tomon (2023/2025) together with the Nisan–Wigderson (1995) communication protocol reduction, entirely from first principles over Mathlib:

1. **Real Grothendieck Inequality (`Solution/Grothendieck.lean`, 645 lines)**:
   - Elementary finite-sum proof over uniform Rademacher vectors on $\{-1, +1\}^d$ using Khintchine 4th-moment truncation at $M = 4\sqrt{3}$ (explicit constant $K_G^{\mathbb{R}} \le 96$), avoiding any measure-theoretic Gaussian machinery.
2. **Matrix Discrepancy Relations (`Solution/Discrepancy.lean`, 494 lines)**:
   - Proves $\operatorname{disc}^+(M) \le 3\,\operatorname{disc}^-(M)$ (Claim 2.1), exact half-size submatrix extraction via deterministic `Finset.powersetCard` averaging (Claim 2.2), and $\operatorname{pdisc}(M) \le 768\,\operatorname{disc}^-(M)$ via Grothendieck's inequality.
3. **Spectral Lower Bound & Density Drop (`Solution/Spectral.lean`, 1,198 lines)**:
   - Constructs the bipartite symmetrization $B(M) = \begin{pmatrix} 0 & M \\ M^\top & 0 \end{pmatrix}$, proves spectrum symmetry via block sign-flip conjugation, bounds the number of positive eigenvalues by $\operatorname{rank}(M)$, proves the near-regular lower bound via Bessel's inequality (Lemma 3.3), handles general $\{0,1\}$-matrices via high-degree row/column pruning (Lemma 3.4), and deduces the half-size submatrix density drop $p' \le p - c_0 \sqrt{p/r}$ with $c_0 = 1/4{,}680{,}000$ (Corollary 3.5).
4. **Iterated Halving & Large Monochromatic Subrectangles (`Solution/Monochromatic.lean`, 769 lines)**:
   - Proves the low-density base case (Lemma 4.1 / Gavinsky–Lovett induced identity submatrix bound), iterated halving on $(2^K s) \times (2^K s)$ matrices with $K = 10^7(\lfloor\sqrt{r}\rfloor + 1)$ (Theorem 4.2), and lifts to arbitrary rectangular finite domains via a $2^K \cdot 4mn$ blowup (Theorem 1.1).
5. **Communication Protocols & Nisan–Wigderson Recursion (`Solution/Protocol.lean`, 1,183 lines & `Solution.lean`, 44 lines)**:
   - Proves Spira's tree balancing lemma in pure integer arithmetic ($3^{Q.\mathrm{depth}} \le 2^{Q.\mathrm{depth}} \cdot L^2 \implies 2^{Q.\mathrm{depth}} \le L^4$), row/column deduplication ($|X'|, |Y'| \le 2^r$), block rank splitting ($\min(\operatorname{rank}(M[X_0 \times Y]), \operatorname{rank}(M[X \times Y_0])) \le \lfloor(r+1)/2\rfloor + 1$), and the Nisan–Wigderson leaf-count recursion $\log_2 L(f) \le 2 \cdot 10^8 \sqrt{r} + 7$, yielding $D(f) \le 8 \cdot 10^8 \sqrt{r} + 8 \cdot 10^8$.

## 4. Repository Structure

| File | Lines | Role |
| :--- | ---: | :--- |
| `Challenge.lean` | 64 | Verbatim upstream statement (`sorry` placeholder for comparator) |
| `Solution/Grothendieck.lean` | 645 | Elementary finite-sum real Grothendieck inequality ($K = 96$) |
| `Solution/Discrepancy.lean` | 494 | Matrix discrepancy bounds (`discPos`, `discNeg`, `pdisc`) |
| `Solution/Spectral.lean` | 1,198 | Bipartite symmetrization, Bessel spectral bound, density drop |
| `Solution/Monochromatic.lean` | 769 | Low-density base case, iterated halving, Theorem 1.1 |
| `Solution/Protocol.lean` | 1,183 | Spira balancing, deduplication, block rank split, NW recursion |
| `Solution.lean` | 44 | Main entry point proving `LogRankConjecture.sudakov_tomon_root_rank_bound` |
| `comparator.json` | 18 | Comparator configuration (`enable_nanoda: false`) |
| `formalization.yaml` | 76 | Structured formalization metadata |

Total Lean source: **4,397 lines** (4,333 lines in `Solution` + `Solution/*`, 0 `sorry`, 0 `admit`, 0 `native_decide`).

## 5. Verification & Build Instructions

```bash
lake build Challenge Solution
```

Axiom verification:
```bash
lake env lean --stdin <<'EOF'
import Solution
#print axioms LogRankConjecture.sudakov_tomon_root_rank_bound
EOF
```

Expected output:
```text
'LogRankConjecture.sudakov_tomon_root_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Dependencies & Toolchain

- **Lean 4**: `leanprover/lean4:v4.36.0`
- **Mathlib**: revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: Standard Lean/Mathlib axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## 7. Completeness, Limitations & Caveats

- `Solution.lean` and all five `Solution/*.lean` submodules compile with **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and **0 warnings**.
- `Challenge.lean` intentionally retains the single `sorry` in `sudakov_tomon_root_rank_bound` so that statement-equivalence tools (`comparator`) can verify exact agreement against `Solution.lean`.
- The explicit constant $C = 8 \times 10^8$ is unoptimized (prioritizing proof clarity and elementary finite-sum bounds over sharp constants).

## 8. Authorship & AI Disclosure

**Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`).

**AI Assistance Disclosure**: Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction. All mathematical claims are mechanically checked by Lean 4 (`v4.36.0`) and Mathlib; no independent human peer review of the formal proof is claimed.

## 9. References

1. B. Sudakov and I. Tomon, *Matrix discrepancy and the log-rank conjecture*, Mathematical Programming 212 (2025), 567–579. [`arXiv:2311.18524`](https://arxiv.org/abs/2311.18524).
2. N. Nisan and A. Wigderson, *On rank vs. communication complexity*, Combinatorica 15 (1995), 557–565.
3. D. Gavinsky and S. Lovett, *En route to the log-rank conjecture: New reductions and equivalent formulations*, ICALP 2014 / arXiv:1311.3917.
4. S. Lovett, *Communication is bounded by root of rank*, Journal of the ACM 63(1) (2016), Article 1.
5. A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*, Bol. Soc. Mat. São Paulo 8 (1953), 1–79.

## 10. Related Formalizations

- Upstream conjecture statement: [`google-deepmind/formal-conjectures` — `FormalConjectures/Wikipedia/LogRankConjecture.lean`](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Wikipedia/LogRankConjecture.lean).

## 11. License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) for details.
