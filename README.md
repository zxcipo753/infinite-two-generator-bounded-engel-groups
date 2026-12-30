# Infinite Two-Generator Bounded Engel Groups of Prime Exponent and Torsion-Free Counterexamples

Qian Peng and Peiwei Wu · December 29, 2026

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Companion checks](verify.py) · [Zenodo collection](https://doi.org/10.5281/zenodo.25758991)

## Result

Plotkin’s [Problem 14.70 in the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=82) asks whether a finitely generated group can satisfy a fixed Engel identity and fail to be nilpotent.

In a [2018 Amitsur Symposium abstract](https://mathematics.huji.ac.il/event/amitsur-symposium-elyiahu-rips-free-engel-groups-joint-work-arye-juhasz), Rips announced joint work with Juhász asserting that free $n$-Engel groups of rank at least two are not locally nilpotent for $n\ge 20$. Section 1.2 discusses the earlier reports and subsequent work. The construction here also imposes prime exponent while keeping one Engel index across all sufficiently large primes.

Set $n_\star=2^{10^{36}}$. For each prime $p>2^{n_\star}$ the paper constructs an infinite two-generator $n_\star$-Engel group of exponent $p$. The group has infinitely many conjugacy classes of elements of order $p$. Its finite residual has an infinite finitely generated simple quotient. The paper also constructs a torsion-free two-generator group satisfying the same law that is not locally nilpotent.

The two-generator assertion applies to the original groups. The proof leaves the number of generators of the simple section and the least possible Engel index open. It makes no claim of finite presentability.

## Reading the proof

- Sections 1–2 define the group and compare the parameters with the stated bounds. Appendix A supplies the explicit constants for the cone quotient.
- Sections 3–8 prove the finite-subgroup and geometric estimates that persist through the quotients.
- Sections 9–11 bound runs of reversals, establish a common Engel index and pass to the limit. Sections 11.1 and 11.2 give the simple section and the torsion-free example.

## Lean 4 formalization

The companion archive for this revision is `Engel-lean4-stage1-v102.tar.gz`. The [Zenodo collection](https://zenodo.org/records/25758991) links to the latest public deposit. For the exact premises see `SCOPE.md`, the result-by-result links and `gap_index` in `verification.json`, and `logs/statements.log` in the archive.

The 42 modules contain 492 named declarations, including 343 theorems. The local proofs cover Lemmas 3.3, 3.5, 5.2 and 5.3. Fifteen other results are conditional and four are partial. The geometric cone quotient, the construction of the sequence and tower, and Wilson’s theorem for finitely generated groups (`WilsonFG`) remain open in Lean. The formalization therefore gives conditional reductions for Theorem 1.1 and Corollaries 1.2 and 11.2. [The proof guide](OBSTRUCTION.md) explains where the missing geometric arguments enter.

## Reproducibility

Run the following commands in this directory. The first checks the five listed files against the supplied SHA-256 manifest. The second requires Python 3.8 or newer and uses only the standard library. The checks also run with Python optimization enabled.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B -W error verify.py
```

The script checks free words, four position classes, finite conjugation maps, overlap patterns and tree examples. It verifies polynomial identities for the Heisenberg calculation, 26 affine implications from the stated geometric bounds and 42 scale inequalities. The geometric hypotheses, induction on the quotients and direct-limit proof require mathematical arguments in the paper.

With the TeX resources already cached, rebuild the paper with

```sh
SOURCE_DATE_EPOCH=0 tectonic --only-cached -Z deterministic-mode main.tex
```

The bibliography is included in the source. Check the distributed PDF before rebuilding. A different engine or resource bundle can change the checksum.

## Citation

[CITATION.cff](CITATION.cff) gives the software metadata and the preferred citation for the preprint. Correspondence may be addressed to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

## Author contributions and AI disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
