# Infinite Two-Generator Bounded Engel Groups of Prime Exponent and Torsion-Free Counterexamples

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25758991
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25866952 (v1.0.4, 29 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/infinite-two-generator-bounded-engel-groups

## Mathematical Scope Summary

Self-contained Lean 4 specification and verified proof development resolving Plotkin's Problem 14.70 in the *Kourovka Notebook* and Bajorska–Macedońska's Question 2: there exists a uniform positive integer `k < 2^(10^36)` (explicitly bounded via `n F` and `P F < 2^(n F)`) such that for every prime `p > 2^k` (and in fact every `k ≥ n F` and prime `p > P F`), the relatively free two-generator `k`-Engel group `B(k, p)` of exponent `p` is infinite of exponent `p`, has infinitely many conjugacy classes of elements of exact order `p`, and admits an infinite nonabelian simple perfect `k`-Engel two-generator quotient of exponent `p`. Moreover, the finite residual of `B(k, p)` has finite index and maps onto the same simple quotient without assuming Wilson's theorem (`Engel.Bounds.section_result` and `Engel.Bounds.prime_residual_index`). The development also establishes two torsion-free two-generator `k`-Engel counterexamples to local nilpotence (a perfect one in `Engel.Bounds.main_result` and the diagonal group `Diagonal k` with abelianization `ℤ²` via `Engel.diagonal_torsionFree`, `Engel.diagonal_law`, `Engel.abelianization`, and `Engel.ordinary_example`), together with Section 11.3 non-finite-presentation and countable kernel-quotient embeddings (`KernelCopies`) for finitely presented covers. Full proofs reside in `Engel/` and `EngelSolution.lean`.

## Structure

- `Engel/` and `Engel.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `EngelChallenge.lean`: standalone theorem and definition interface importing Mathlib only and declaring `EngelChallenge` targets (`:= by sorry` on the 22 target theorems for `lake comparator`).
- `EngelSolution.lean`: solution module re-exporting `Engel`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4).

## Exported Challenge Targets (22)

- `Engel.Bounds.main_result`: Theorem 1.1 & Corollary 1.2: unconditional existence of `0 < k < 2^(10^36)`, a torsion-free perfect two-generator `k`-Engel non-locally-nilpotent group, and for every prime `p > 2^k` infinite `B(k, p)` of exponent `p`, infinitely many order-`p` conjugacy classes, and an infinite nonabelian simple perfect `k`-Engel two-generator quotient.
- `Engel.Bounds.all_indices`: Effectiveness extension of Theorem 1.1 to all `k ≥ n F` and primes `p > P F`.
- `Engel.Bounds.radius`, `Engel.Bounds.index_lt`, `Engel.Bounds.threshold`: Section 2.2–2.3 explicit bounds `2^(10^35) < F < 2^(3*(5*10^34))`, `n f < 2^(10^36)`, and `P f < 2^(n f)`.
- `Engel.exponent_B`, `Engel.lowering`: Section 1 exact exponent `p` of `B(k, p)` (`k > 0`, `p` prime) and mark-preserving surjection `B(k, p) →* B(n, p)` (`n ≤ k`).
- `Engel.Bounds.section_result`: Corollary 11.2: `(residual (B k p)).FiniteIndex` and one surjection onto the simple quotient whose restriction to `residual (B k p)` remains surjective (proved without assuming Wilson's theorem).
- `Engel.Bounds.prime_residual_index`: Section 11.1 two-generator prime-exponent `p > 5` finite-residual index theorem without any Engel hypothesis.
- `Engel.Bounds.residual_properties`: Section 11.1: `residual (B k p)` is finitely generated and has no proper finite-index subgroup.
- `Engel.diagonal_torsionFree`, `Engel.diagonal_law`, `Engel.abelianization`, `Engel.ordinary_example`: Section 11.2 torsion-free `k`-Engel group `Diagonal k` with abelianization `Zpair ≅ ℤ²` and failure of local nilpotence (`Engel.ordinary_example` takes eventual infinitude of `B k p` over all sufficiently large primes `∀ p, p.Prime → P < p → Infinite (B k p)` explicitly as a hypothesis, discharged in range by `Engel.Bounds.all_indices` or `Engel.Bounds.main_result`).
- `Engel.Bounds.infinite_relations`, `Engel.Bounds.diagonal_relations`, `Engel.Bounds.residual_relations`, `Engel.Bounds.free_relations`: Section 11.3 non-finite-presentation of `B(k, p)`, `Diagonal k`, `residual (B k p)`, and `RelFree I k` (`[Nontrivial I]`).
- `Engel.Bounds.copies_presented`, `Engel.Bounds.copies_ordinary`, `Engel.Bounds.copies_residual`, `Engel.Bounds.copies_free`: Section 11.3 `KernelCopies` countable-group embeddings into `K/L` for finitely presented covers of `B(k, p)`, `Diagonal k`, `residual (B k p)` (which takes `(residual (B k p)).FiniteIndex` explicitly as a hypothesis, discharged in range by `Engel.Bounds.section_result`), and `RelFree I k`.

## Alignment & Exclusions

The 22 targets above export the headline existence, effectiveness, finite-residual, torsion-free diagonal, non-finite-presentation, and countable kernel-quotient theorems of the paper. Upstream compilation of `Engel/` (`Lean 4.35.0`, pinned `mathlib4`) and standalone compilation / `lake comparator` verification of `EngelChallenge.lean` against `EngelSolution.lean` are tracked separately. Intermediate geometric small-cancellation results proved inside `Engel/` (Theorem 2.1 cone quotient, Sections 3–10, Proposition 11.1, and `MarkedSequence`-indexed targets `Engel.Bounds.perfect_all_primes`, `Engel.Bounds.series_relations`, `Engel.Bounds.copies_limit`, `Engel.Bounds.copies_perfect`, and `Engel.composite`) remain in `Engel/` and `EngelSolution.lean`. Inside `Engel/`, four intermediate prose arguments in Section 7 and Appendix A are bypassed by alternative proofs as documented in the manuscript's companion `SCOPE.md`.

## AI Assistance

Antigravity and Codex contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting. Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content.

## License

Qian Peng and Peiwei Wu license this Lean 4 repository branch under the [MIT License](LICENSE). The companion Zenodo manuscript and bundled upstream `main.tex` remain under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
