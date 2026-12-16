# Unified paper build · 16 December 2026

**The Markov degree of multiway tables with fixed line sums and fixed alphabet size**

Anders Houlberg · Ainders Math Lab · ORCID 0009-0001-5943-3957 · anders@ainders.dk

## Deliverables

- [Manuscript](main.pdf) and [LaTeX source](main.tex) with five main sections and two appendices
- [Rebuildable source archive](paper_sources.zip), [bibliography](references.bib) and [portable instructions](README.md)
- [Construction schematic](architecture_unified.pdf) and [bounds plot](bounds_unified.pdf), both vector PDFs with embedded fonts
- [Numeric checker](check_unified_paper.py), [joint archive check output](checks.log) and [formal verification record](verification_record.json)
- [Build program](build_paper.py), [build transcript](build.log), [TeX log](main.log), [BibTeX log](main.blg) and [Tectonic transcript](tectonic.log)

## Final build results

The PDF has 25 pages, two vector figures, three tables and 27 cited works. Both clean Tectonic builds passed with zero errors, zero TeX or BibTeX warnings, zero overfull or underfull boxes, and zero unresolved citations or references. The extracted archive reproduced the PDF, both figures, the bibliography output and the source ZIP byte for byte. All 16 archive members matched the corresponding files in this directory.

The pdfLaTeX fallback also produced 25 pages with TeX Live 2026. A full BibTeX build and a four-file build using the supplied bibliography both passed with clean final logs. The bibliography files from TeX Live and Tectonic differed only in whitespace. The reproducibility comparison above uses Tectonic for both builds.

[SHA-256 manifest](SHA256SUMS.txt)

```text
055ff7de99682932c35c0c1cc975da8d6e8aeb8568e1b09a56dbe5853f6ae29c  main.pdf
552c87544160b3c49e6aeb1697155d3f430e6bad65ee09f113b960e24d4c0d1a  paper_sources.zip
c6bc45c93185c45421d73d9456f872e5ad2fb9fd8e3dcf8598e4c13010447044  ../markov_degree_multiway_verification.zip
```

## Mathematics and evidence

Theorem 1 treats the binary checkerboard separately. For fixed $q\ge3$ and $b=q-1$, the bounds at $k\ge33$ are

$$
\frac{1}{425b^{11}}\le R_q(k)\le\frac12\log_2 b+\frac{\log_2 b+\log_2 q}{b^k}.
$$

The upper estimate follows by taking logarithms of the formal degree and determinant bounds. The formal logarithmic bound in `QUpper.lean` is $2\log_2 b+\log_2 q$. The general recurrence uses the additional width-13 starter when $b=2$ and $128\le k<1024$.

Theorem 2 gives the pointwise ternary bound $1/322$, a protected limit at least $1/99$ and a degree liminf at least $1/198$. The paper distinguishes the protected limit from the maximal diverging sublinear limit and leaves their equality open. Theorem 3 includes dimension zero and uses the two-cycle consequence of the scaling theorem. The general-alphabet simplex constant and extensions of the matrix and convergence results are outside this paper.

The checker reads both data tables and the printed rows. It reconstructs the six small ternary circuits, the gain-eight relabeling and the two seven-bit determinants. It checks the 94 compressed comparisons and all 1,568 finite pointwise dimensions, the propagation constants and all four crossing pairs. It also checks the historical schedule and the 992 general starting dimensions at each of four free alphabet sizes. The numeric-token fingerprint covers all 1,680 numeric tokens in the TeX source. It supplements the arithmetic checks. The analytic proofs and the formal replay establish the universal statements.

Table 1 starts with the known exact value $D_3(3)=6$. Its last three rows illustrate the dense construction. The checker verifies the comparison with the much larger iterated-squaring bounds at 13 and 20 axes by integer arithmetic.

| Computation | Result |
|---|---|
| Ternary determinant exhaustion | Three-axis histogram and all five four-axis orbit splits matched, with maximum 8 at four axes |
| Ternary assembly | 524,288 unit pivots and gain $5^{2688}$ at 19 axes |
| Four-level six-pair construction | 531,441 variables, 105,992 supported cells and norm 2,998,124,568 |
| Separate four-level formal result | `GammaQ.four_thirteen` in `QExample.lean` gives $8^{18}$ by another construction |
| Five route tests | Minimum width in each test, composite $b=4,6$, shared slots at $b=2,n=3$ and guarded bridges at $b=3,4$ with $n=2$ |
| [Composite bridge](check_bridge.cpp) | At $b=4,j=8,r=d=1,n=2$, the checker traversed 1,179,648 pairs, 11,796,474 occupied cells and 10,616,825 wires. It excluded all 21,233,650 alternative positions and found exactly two face hits. |

## Formal replay boundary

The [paper record](verification_record.json) identifies the [unified Lean receipt](../results/lean_verification.json), [fresh replay transcript](../results/fresh_replays.txt) and [Lean4Lean receipt](../results/external_check.json) by SHA-256. It lists the source hashes, dependency revisions and results for each module. The verifier checked all nine revisions in the prebuilt dependency cache.

| Reference group | Modules | Mathematical constants |
|---|---:|---:|
| Ternary | 50 | 1,429 |
| General alphabet | 27 | 743 |
| Compatibility, binary and seven-bit results | 8 | 224 |
| Diagnostics | 5 | Excluded |
| Total | 90 | 2,396 |

Lean 4.34.1 compiled all 90 modules with warnings as errors. All 90 passed individual `leanchecker -v` replay. All five `leanchecker --fresh` targets passed with their imports. They were `GammaUnified`, `SevenResults`, `QMain`, `GammaCorollaries` and `GammaSchedules`. The census allowed only `propext`, `Classical.choice` and `Quot.sound`. Lean and `leanchecker` share a kernel.

Lean4Lean is a Lean reimplementation modeled on the C++ kernel design. The shipped supplemental kernel replay receipt for `lean4lean -v` records 85 mathematical modules, 2,366 declaration additions and all 92 headline theorems. The standard verification run regenerated five byte-identical receipts and preserved the supplemental receipt. All 90 source hashes matched before and after the run.

Section 5 identifies the vendored and adapted FiberCert modules and distinguishes the formal results, paper proofs and computations. The [verification archive](../markov_degree_multiway_verification.zip) contains 125 files including the [Lean summary](../LEAN_UNIFIED_SUMMARY.md), the source manifest, the full receipts and both license notices. Both archives include the [MIT License](LICENSE) for code and the Lean formalization. The manuscript and figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The two isolated builds in [build.log](build.log) report `[SKIP]` for the external receipts because they use only the paper sources. The separate [joint check](checks.log) ran on both extracted archives together and verified the receipt hashes, source records and headline coverage. All finite checks passed in each run.

## Reproduction

Run in the paper directory with Tectonic on the executable search path. Omit `--only-cached` to populate an empty TeX cache.

```sh
python3 -B build_paper.py --only-cached --tectonic tectonic
```

The build used Tectonic 0.17.0, Python 3.13.18, NumPy 2.5.5, Matplotlib 3.11.2 and Apple Clang 21 for both C++17 checks. Both builds regenerate the figures and bibliography and run all finite checks. The second uses an extraction of the first archive. The fixed epoch is 1797379200. Byte identity is tested in this environment.

## Deposit status

The repository URL (`https://github.com/joangorting/ainders-markov-degree-multiway-tables`) and reserved Zenodo DOI (`10.5281/zenodo.25303631`) are inserted. Numeric-token diff verification confirmed only the four expected DOI tokens (`10.5281`, `25303631`, href + display) were added; all finite checks and deterministic builds re-ran cleanly. Both the Zenodo draft and GitHub repository remain unpublished pending final author release. Internal AI reviews are identified as internal checks. No external peer-review or priority claim is made.
