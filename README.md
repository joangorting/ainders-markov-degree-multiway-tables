# The Markov degree of multiway tables with fixed line sums and fixed alphabet size

**Author:** Anders Houlberg (Ainders Math Lab · [ORCID 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957) · `anders@ainders.dk`)  
**Zenodo archive:** [10.5281/zenodo.25303631](https://doi.org/10.5281/zenodo.25303631)  
**Licenses:** Manuscript and figures under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); Lean 4 formalization and code under the [MIT License](LICENSE) (including MIT-licensed FiberCert modules under [FIBERCERT_LICENSE](FIBERCERT_LICENSE)).

## Main Results

For every fixed integer $q \ge 2$, let $D_q(k)$ be the least degree cap of a finite Markov basis for nonnegative integer tables on $[q]^k$ with all line sums fixed (the no-highest-order interaction model). We prove:

1. **All fixed alphabets ($q \ge 2$):** $\log_2 D_q(k) = \Theta_q(k(q-1)^k)$ as $k \to \infty$, with $D_2(k) = 2^{k-1}$ for all $k \ge 1$ and $D_q(k) = \nu^{\Theta_q(\nu)}$ ($\nu = (q-1)^k$) for every fixed $q \ge 3$ (explicit lower bound $1/(425(q-1)^{11})$ for $k \ge 33$).
2. **Sharp ternary bounds & protected-seed convergence ($q = 3$):** For every $k \ge 33$, $1/322 \le \log_2 D_3(k)/(k 2^k) \le \frac{1}{4}\log_2(4/3) + (\log_2 6)/2^k$; the optimal normalized log-gain of protected seeds converges to $c_{\mathrm{prot}} \ge 1/99$, diverging sublinear face schedules share a maximal limit $c_{\mathrm{sub}} \ge c_{\mathrm{prot}}$, and $\liminf_{k \to \infty} \log_2 D_3(k)/(k 2^k) \ge 1/198$.
3. **Subcube anti-Hadamard matrices & LP circuit imbalance ($q = 3$):** $\chi_{\mathrm{cube}}(k) = \kappa_{W_k} = \kappa_{W_k}^*$ for all $k \ge 0$, with $\liminf_{k \to \infty} \log_2 \chi_{\mathrm{cube}}(k)/(k 2^k) = \liminf_{k \to \infty} \log_2 \kappa_{W_k}^*(k)/(k 2^k) \ge 1/99$.

## Repository Contents

- `paper/main.pdf` — compiled 25-page manuscript
- `paper/paper_sources.zip` — rebuildable LaTeX, BibTeX, vector figures, finite checkers, and deterministic build script (`paper/PAPER_BUILD_SUMMARY.md`, `paper/SHA256SUMS.txt`)
- `lean/` (85 mathematical modules) and `audit/` (5 diagnostic modules) — complete Lean 4.34.1 formalization (see `LEAN_UNIFIED_SUMMARY.md`)
- `verify_all.sh`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — reproducible verification harness (`90/90` `leanchecker -v`, `5/5` `leanchecker --fresh`, `85/85` supplemental `lean4lean -v`)
- `results/` — deterministic machine-readable verification receipts (`lean_verification.json`, `fresh_replays.txt`, `headlines.txt`, `computational_checks.txt`, `sources_90.sha256`, `external_check.json`)

## Reproduction

See [`LEAN_UNIFIED_SUMMARY.md`](LEAN_UNIFIED_SUMMARY.md) for Lean 4.34.1 verification and [`paper/README.md`](paper/README.md) for rebuilding the manuscript and finite checkers.
