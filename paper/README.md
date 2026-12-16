# The Markov degree of multiway tables with fixed line sums and fixed alphabet size

Anders Houlberg · Ainders Math Lab · ORCID 0009-0001-5943-3957

## Licenses

The manuscript and figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code and Lean formalization are licensed under the [MIT License](LICENSE). The verification package also includes the original FiberCert notice in `FIBERCERT_LICENSE`.

## Rebuilding the paper

The source archive includes the bibliography database, the generated bibliography and both vector figures. With Tectonic installed, run the following command in the extracted directory for a typeset copy.

```sh
tectonic main.tex
```

For the full check and two independent builds use Python 3.11 or later, NumPy, Matplotlib, a C++17 compiler and Tectonic. The reference environment used Python 3.13.18, NumPy 2.5.5, Matplotlib 3.11.2, Apple Clang 21 and Tectonic 0.17.0.

```sh
python3 -B build_paper.py --tectonic tectonic
```

Use the executable path in place of the second `tectonic` if needed. Add `--only-cached` for an already populated local TeX cache. The build recreates both figures and the BibTeX output, checks the engine and bibliography logs, then repeats the procedure from the newly extracted ZIP. It requires identical bytes for both figures, the bibliography output, the paper PDF and the archive. This tests repeatability within one environment. The build fixes the PDF date and archive timestamps to 16 December 2026 UTC.

For pdfLaTeX, run the following in a clean extraction with a standard TeX Live installation. The pdfLaTeX branch uses Latin Modern with T1 encoding when available.

```sh
pdflatex -halt-on-error main.tex
bibtex main
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

## Finite certificates

```sh
python3 -B check_unified_paper.py
python3 -B plot_unified.py
```

Run with assertions enabled. The checker reads the TeX witness lists and tables, computes exact signed minors, verifies the seven-bit seed, checks the crossing inequalities, the finite recurrence ranges and the numerical inequalities used in propagation. It checks the complete numeric token sequence for transcription drift as a supplement to arithmetic checks. If numerical content changes, review the new claims and update the token fingerprint in the checker. The checker also runs the following programs.

- `exhaustive4.cpp` enumerates the determinant cases through four ternary axes. Set `CXX` to choose another C++17 compiler.
- `check_nineteen.py` reconstructs and solves the full 524,288-variable sparse system using the gain-five rows from Appendix A.
- `check_four.py` reconstructs the six-pair four-level example, tests its pivots and checks the lift and every margin. The formalized 18-pair construction is a separate example. Iterated squaring gives much larger bounds in this dimension.
- `check_routes.py` tests the zero-prefix chain including minimum-width, composite-alphabet and shared-slot cases. Run `python3 -B check_routes.py 4 8 1 1 2` to test the guarded bridge with a composite alphabet. For this case the script uses a C++17 compiler to build `check_bridge.cpp` in a temporary directory. It checks all 11,796,474 occupied cells and 21,233,650 alternative positions. Other tests accept five integer arguments in order b, j, r, d, n. The routine enumerates the chain explicitly, so its storage cost grows with the multiplication count.

## Verification scope

`verification_record.json` identifies the sources and unified receipts by SHA-256. It records the toolchain, dependency revisions, five fresh replays and supplemental kernel replay by Lean4Lean (`lean4lean -v`) of all 85 mathematical modules, with 2,366 declaration additions including 92 headline theorems. Lean4Lean reimplements the C++ kernel design in Lean.

The checker validates the embedded record in each isolated build and prints `[SKIP]` when the external receipts are absent. For the full comparison, extract the paper sources into a `paper/` subdirectory of the verification package, next to `results/`, and run `python3 -B check_unified_paper.py` from that subdirectory. The checker verifies the receipt hashes, source records and headline coverage. Kernel replay requires the separate formal verification package. The paper archive contains no Lean build objects. Section 5 distinguishes the formal results, paper proofs and exact computations. The repository and Zenodo fields are reserved for deposit.
