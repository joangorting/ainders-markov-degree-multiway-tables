# The Markov degree of multiway tables with fixed line sums and fixed alphabet size

**Lean 4.34.1 verification summary**  
Sole human author — Anders Houlberg · [ORCID 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957) · [anders@ainders.dk](mailto:anders@ainders.dk)

[`GammaCompatibility.fixed_alphabets`](lean/GammaUnified.lean) proves $\log_2 D_q(m)=\Theta_q(m(q-1)^m)$ for every fixed $q\ge2$. [SevenResults](lean/SevenResults.lean) strengthens the ternary bounds using a separate seven-bit certificate. The exact Lean signatures and axiom dependencies are in [headlines.txt](results/headlines.txt).

**Two clean runs passed on Apple silicon with Lean 4.34.1.** Each compiled and replayed all 90 modules, passed five fresh replays and three exact computations, and verified the source hashes before and after the run. All five standard receipts matched byte for byte on this host. The SHA-256 of [lean_verification.json](results/lean_verification.json) is `0ca3f116c4c09495f4b5ccc811ec0995a2d1260ffa9221b9ab8426c669c143ad`. That receipt includes the digests of the other four files, including the [verified source manifest](results/sources_90.sha256).

## Theorems and conventions

Write $D_q(m)$ for `GammaQ.minDegCap q m`, the least degree cap of a finite Markov basis on $m$ axes of size $q$. Degree is the positive mass of a move. A basis connects every nonnegative integer fiber by signed moves, with all intermediate tables nonnegative. Put $b=q-1$ and define

$$
R_q(m)=\frac{\log_2 D_q(m)}{m b^m},\qquad
U=\frac{\log_2(4/3)}4,\qquad
T_X(k)=\frac{\log_2 X(k)}{k2^k}.
$$

All limits below are at infinity. Constants in asymptotic statements may depend on the fixed alphabet size.

### Unified statement and seven-bit improvement

The namespace in [GammaUnified.lean](lean/GammaUnified.lean) and [SevenResults.lean](lean/SevenResults.lean) is `GammaCompatibility`. The first four rows are the four conjuncts of one theorem. The binary formula in that theorem starts at two axes.

| Module | Lean declaration | Statement |
|---|---|---|
| GammaUnified | `fixed_alphabets` | For every $q\ge2$, $\log_2D_q(m)=\Theta_q(m b^m)$. |
| GammaUnified | `fixed_alphabets` | $D_2(n+1)=2^n$ for $n>0$. |
| GammaUnified | `fixed_alphabets` | $3/10600\le R_3(m)\le U+(\log_2 6)/2^m$ for $m\ge33$. |
| GammaUnified | `fixed_alphabets` | $\liminf R_3\ge1/1758$. |
| SevenResults | `certificate_seven` | The protected constant $c_{\rm prot}$ is at least $1/99$. |
| SevenResults | `pointwise_seven` | $R_3(m)\ge1/322$ for every $m\ge33$. |
| SevenResults | `liminf_seven` | $\liminf R_3\ge1/198$. |
| SevenResults | `matrix_seven` | $\liminf T_{\chi_{\rm cube}}\ge1/99$ and $\liminf T_{\kappa_W^*}\ge1/99$. |

[GammaCompatibility.degree_ternary](lean/GammaCompatibility.lean) proves `GammaQ.minDegCap 3 m = Fiber75.minDegCap m` for **every $m>0$**. Its lemmas `basis_ternary` and `caps_ternary` identify the two basis predicates and degree caps in dimension $n+1$. The proof uses `GammaQ.reference` and `Bridge79.reference`. The seven-bit argument uses this same equality.

[SeedSeven](lean/SeedSeven.lean) proves `Gamma.Dense.Seven.witness`, a seed with seven bits, five protected coordinates and gain $4{,}251{,}286$. [SevenBounds](lean/SevenBounds.lean) passes through dimensions 17 and 363 to bound the adjusted rate. [SevenPointwise](lean/SevenPointwise.lean) proves the finite ranges and the infinite tail separately.

### General alphabets, independent definition and finite example

| Module | Lean declaration | Statement |
|---|---|---|
| [QMain](lean/QMain.lean) | `GammaQ.degree_growth` | For $q\ge3$ and $m\ge33$, some natural $e$ satisfies $2^e\le D_q(m)$ and $mb^m\le425 b^{11}e$. |
| QMain | `GammaQ.minDegCap_q_lower_all` | $R_q(m)\ge1/(425 b^{11})$ for $q\ge3$, $m\ge33$. `minDegCap_q_lower` restricts this to $q\ge4$. |
| QMain | `GammaQ.direct_basis_q` | Under the same $q\ge3$, $m\ge33$ hypotheses, every finite basis contains a nonzero kernel move $z$ with $\log_2(\deg z)/(m b^m)\ge1/(425 b^{11})$. |
| QMain | `GammaQ.minDegCap_q_upper`, `GammaQ.minDegCap_q_theta` | For each $q\ge3$, $\log_2D_q(m)$ is $O_q(m b^m)$ and $\Theta_q(m b^m)$, respectively. |
| [QUpper](lean/QUpper.lean) | `GammaQ.degree_bound`, `GammaQ.hadamard_sq` | For $b\ge1$, $m\ge1$ and $s=b^m$, $D_{b+1}(m)\le\lfloor s(b+1)^m\Delta_b(m)/2\rfloor$ and $\Delta_b(m)^2\le s^s$. Here $\Delta_b$ is the maximum absolute full minor defined in [QSpec](lean/QSpec.lean). |
| [Blind](lean/Blind.lean) | `Blind.D_eq`, `Blind.theta` | For $q\ne0$, the independently defined `Blind.D q n` equals $D_q(n+1)$. For $q\ge3$ its logarithm has order $(n+1)b^{n+1}$. |
| Blind | `Blind.binary`, `Blind.ternary_cube` | $D_2(n+1)=2^n$ for $n>0$, and $D_3(3)\ge6$. |
| [Two](lean/Two.lean) | `Blind.theta_two`, `Blind.theta_ge_two` | $\log_2D_2(m)=\Theta(m)$, and $\log_2D_q(m)=\Theta_q(m b^m)$ for every fixed $q\ge2$. |
| [QExample](lean/QExample.lean) | `GammaQ.six_pairs`, `GammaQ.four_thirteen`, `GammaQ.review_bound` | The six-pair construction proves `Seed 3 12 7 (-262144)`. A separate 18-pair construction gives $D_4(13)\ge8^{18}$, implying $D_4(13)\ge2{,}998{,}124{,}568$. |

The upper estimate in Theorem 1 follows from the two inequalities in [QUpper](lean/QUpper.lean) by taking logarithms. For $q\ge3$ this gives $R_q(m)\le\frac12\log_2 b+(\log_2 b+\log_2 q)/b^m$. The formal statement of `GammaQ.log_upper` uses the further bound $2\log_2 b+\log_2 q$.

The two four-level examples illustrate the dense construction. At 13 axes, embedding the ternary fiber already gives $D_4(13)\ge117{,}751^{64}$ by iterated squaring of the Lean-verified pair. The exact value $D_3(3)=6$ quoted in the manuscript uses the known minimal basis for the upper bound.

### Matrices and protected rates

Let $\chi_{\rm cube}(k)$ be the largest absolute inverse entry among invertible Boolean subcube incidence matrices of order $2^k$. For the ternary zero-line-sum space, $\kappa_W$ is the largest circuit ratio and $\kappa_W^*$ its infimum under positive diagonal rescaling. Write $L_s(k)$ for `Gamma.Dense.rateAt k (s k)`, the supremum of normalized log gains for protected face size $s(k)$, and $f(k)=\lfloor k/4\rfloor+3$.

| Module and namespace | Lean declaration | Statement |
|---|---|---|
| [GammaCorollaries](lean/GammaCorollaries.lean) | `chi_attained`, `chi_attained_rat`, `kappaW_eq_chi_cube`, `kappaW_star_eq_kappaW` | For every $k\ge0$, real and rational matrices attain the same maximum, and $\chi_{\rm cube}(k)=\kappa_W(k)=\kappa_W^*(k)$. |
| GammaCorollaries | `chi_cube_log_bounds`, `kappaW_star_log_bounds`, `chi_cube_theta`, `kappaW_star_theta` | For $X=\chi_{\rm cube},\kappa_W^*$ and $k\ge32$, $3(1+10/k)/5300\le T_X(k)\le U$. Both logarithms have order $k2^k$. |
| [GammaLimit](lean/GammaLimit.lean) · `Gamma.Dense` | `protected_limit_exists`, `protectedRate_tendsto`, `protectedConstant_lower`, `protectedConstant_upper` | The existence theorem locates the limit in $[3/5300,U]$. More precisely $L_f(k)\to c_{\rm prot}=\sup_{j\ge32} jL_f(j)/(j+10)$, with $1/879\le c_{\rm prot}\le U$ before applying `certificate_seven`. |
| GammaLimit · `Gamma.Dense` | `rate_liminfs` | If $L_s\to c$, both matrix liminfs are at least $c$, and $\liminf R_3\ge c/2$ via `degree_ternary`. |
| [GammaSchedules](lean/GammaSchedules.lean) · `Gamma.Dense` | `schedule_comparison`, `protectedConstant_le_sublinear` | If $s(k)\to\infty$ and $t(k)/k\to0$, then $\limsup L_s\le\liminf L_t$. In particular $c_{\rm prot}\le\liminf L_t$. |
| GammaSchedules · `Gamma.Dense` | `sublinear_tendsto`, `sublinear_same_limit`, `sqrt_schedule_optimal` | Every diverging sublinear schedule has the same limit as $\lfloor\sqrt{k}\rfloor$. That limit is at least $c_{\rm prot}$ and bounds the limsup for every diverging schedule. |
| GammaSchedules · `Gamma.Dense` | `full_rate_zero`, `linear_lower_counterexample` | Full protection has rate zero. Some schedule with $k\le4s(k)$ and $s(k)\le k$ has no limiting rate. |

The schedule results leave open equality of the two protected limits and convergence of the unrestricted degree and matrix rates.

## Source provenance

All [85 mathematical modules](lean/) and [five audits](audit/) match the frozen verified snapshot byte for byte. The [SHA-256 manifest](scripts/sources_90.sha256) covers all 90 sources. Layers 1–5 match the 50-module ternary package. Layer 6 matches the 27-module general-alphabet package. The [Lake roots](lakefile.toml) list all 85 mathematical modules. The verifier builds the audits separately.

| Layer | Origin and contents | Modules | Constants |
|---|---|---:|---:|
| 1 | Ternary model, FiberCert specification and bridge, upper bounds | 14 | 421 |
| 2 | Original dense construction and transfer | 27 | 572 |
| 3 | Adapted gain-eight sharpening and explicit interval | 6 | 140 |
| 4 | Subcube inverses and circuit imbalance | 1 | 131 |
| 5 | Protected limit and schedules | 2 | 165 |
| 6 | General alphabet construction, transfer and bounds | 27 | 743 |
| 7 | Independent definition, binary branch, compatibility and seven-bit results | 8 | 224 |
| **Mathematical total** | **$14+27+6+1+2+27+8=85$** | **85** | **2,396** |
| Audits | `Ax`, `Rec`, `CensusT`, `CensusG`, `CensusAdd` | 5 | Excluded |
| **Build and replay total** | | **90** | |

<details>
<summary>Module names by layer</summary>

1. `Bridge79`, `CircuitTransfer`, `Coprime`, `Forced202`, `Goal75`, `Growth`, `IntegralSmith`, `Proof75`, `Seed117751`, `Seed176`, `Seed75`, `SmithMarkovBounds`, `Spec79`, `UpperBound75`
2. `GammaBulk`, `GammaCore`, `GammaDenseChain`, `GammaDenseCofactors`, `GammaDenseFour`, `GammaDenseFrame`, `GammaDenseInterp`, `GammaDenseLabels`, `GammaDenseLinks`, `GammaDensePaint`, `GammaDensePath`, `GammaDensePrefix`, `GammaDenseSeed`, `GammaDenseStep`, `GammaDenseWire`, `GammaGrowth`, `GammaIntegral`, `GammaMoment`, `GammaOrder`, `GammaPack`, `GammaPath`, `GammaRecurrence`, `GammaSeed`, `GammaSerialize`, `GammaTensor`, `GammaTheta`, `GammaWord`
3. `ReviewGamma`, `GammaImproved`, `GammaSharper`, `GammaEight`, `GammaEightBound`, `SharpStatement`
4. `GammaCorollaries`
5. `GammaLimit`, `GammaSchedules`
6. `QAxis`, `QBinary`, `QBoard`, `QBridge`, `QBulk`, `QCertificate`, `QCircuit`, `QExample`, `QFrame`, `QLift`, `QLinks`, `QLocal`, `QMain`, `QPaint`, `QPath`, `QRate`, `QRouting`, `QRun`, `QSeed`, `QSlot`, `QSpec`, `QStep`, `QTables`, `QTensor`, `QTransfer`, `QUpper`, `QWire`
7. `Blind`, `Two`, `GammaCompatibility`, `GammaUnified`, `SeedSeven`, `SevenBounds`, `SevenPointwise`, `SevenResults`

</details>

**FiberCert** is the author's MIT-licensed Lean 4 library of multiway Markov-fiber specifications and bounds. Its original [MIT license](FIBERCERT_LICENSE) retains the copyright notice for Anders Houlberg and Ainders Math Lab, Ainders (2026).

* The vendored modules are [Spec79](lean/Spec79.lean), [Bridge79](lean/Bridge79.lean), [Goal75](lean/Goal75.lean), [Seed75](lean/Seed75.lean) and [UpperBound75](lean/UpperBound75.lean).
* The adapted modules are [Proof75](lean/Proof75.lean), [Forced202](lean/Forced202.lean), [CircuitTransfer](lean/CircuitTransfer.lean), [QCircuit](lean/QCircuit.lean), [QTables](lean/QTables.lean) and [QLift](lean/QLift.lean). [QSpec](lean/QSpec.lean) also adapts the path argument from [Bridge79](lean/Bridge79.lean).

The names “Paper 6”, “Paper 11” and “Rocket Gamma” remain in historical comments to preserve the audited bytes.

The manuscript and figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code and Lean formalization are licensed under the [MIT License](LICENSE).

[Growth](lean/Growth.lean) declares `SmithMarkov.normalized_upper` as a **private** lemma. The public results are `SmithMarkov.degree_bound` in [SmithMarkovBounds](lean/SmithMarkovBounds.lean) and `SmithMarkov.upper_rate` in `Growth`. [SharpStatement](lean/SharpStatement.lean) exposes the pointwise upper bound through `ExternalEight.interval`.

Layer 7 combines the `Blind` and `Two` checks, the `GammaCompatibility` and `GammaUnified` modules, and `SeedSeven`, `SevenBounds`, `SevenPointwise` and `SevenResults`. [lean_verification.json](results/lean_verification.json) records the source path, layer, digest and constant count for each mathematical module and lists the audit modules separately by path.

## What the verifier checks

* It compares all 90 SHA-256 digests before and after the run. The source scan found **zero forbidden tokens** across 90 files. It checks `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` and `csimp`. Comments, quoted diagnostic text and references to the `DefnSafety` constructors in `Rec` are excluded. `#print axioms` is permitted.
* It compiles each file with `lean -j2 -DwarningAsError=true` into an empty temporary directory and runs `leanchecker -v` separately on all 90 modules. The [five `leanchecker --fresh` replays](results/fresh_replays.txt) check `GammaUnified`, `SevenResults`, `QMain`, `GammaCorollaries` and `GammaSchedules` with their imports. Their combined local import closure contains 81 mathematical modules. `GammaDenseCofactors`, `GammaImproved`, `GammaIntegral` and `ReviewGamma` receive individual replays and full census coverage.
* It validates **425** in-source `#print axioms` reports and separately requests `#check` and `#print axioms` for **92** headline declarations. Each of the 92 reports lists exactly `[propext, Classical.choice, Quot.sound]`. The censuses call `collectAxioms` on every local mathematical constant, including private and generated declarations. Each dependency set must be a subset of those three axioms. The counts are **1,429** in [CensusT](audit/CensusT.lean), **743** in [CensusG](audit/CensusG.lean) and **224** in [CensusAdd](audit/CensusAdd.lean). No mathematical module imports an audit.
* [Ax](audit/Ax.lean) flags `ReviewQ.exponent._unsafe_rec` because its diagnostic includes partial definitions. [Rec](audit/Rec.lean) establishes that it is partial, has `isUnsafe = false` and refers only to itself within the general-alphabet check. An additional audit sent to Lean on standard input checks **both** this helper and `Gamma.Dense.exponent._unsafe_rec` across all 2,396 constants. They are compiler-generated partial definitions, each referenced only by itself. No proof uses either helper. The audit rejects local axioms, unsafe declarations, other partial definitions, `implemented_by` and external implementations.

### Supplemental check

Lean and `leanchecker` share a kernel. [Lean4Lean](https://github.com/digama0/lean4lean) is a Lean reimplementation modeled on the C++ kernel design. Its [supplemental kernel replay](results/external_check.json) with `lean4lean -v` passed all 85 mathematical modules against their imports. Its verbose output included all 92 headline theorem names. The executable came from the checkout at `0985461090fdbfc0d69aaf3454bbf9fc25679431`. The receipt identifies the binary by SHA-256.

Lean4Lean counted **2,366 declaration additions**. The difference from the 2,396 imported constants reconciles module by module. Lean4Lean checks 18 constructors and 10 recursors against their regenerated counterparts without counting separate additions. It skips the two partial helpers discussed above.

## Computations

The standard run uses unmodified, assertion-enabled Python scripts. The [transcript](results/computational_checks.txt) includes the exact rational certificate. No Python or C++ result is a premise of the Lean proofs.

| Script | Checked output |
|---|---|
| [check_seed7.py](scripts/check_seed7.py) | 127 rows, determinants $+1$ and $-4{,}251{,}286$, gain $4{,}251{,}286$, protected dimension 148 at dimension 363 and adjusted rate strictly above $1/99$. |
| [pointwise.py](scripts/pointwise.py) | 94 compressed comparisons, 1,568 dimensions, the tail input and both finite crossings. Lean handles the infinite tail. |
| [small.py](scripts/small.py) | 531,441 variables, six determinants of $-1$, exit $-262{,}144$, lifted support 105,992, one-norm 2,998,124,568 and zero sums along all 12 axes. |

The auxiliary search, assembly, dense-array and wiring scripts are included for separate experiments. The verifier pins [verify_search.py](scripts/verify_search.py) and its helper [smith_ternary_fibers.py](scripts/smith_ternary_fibers.py) along with the search data. Run `python3 -B verify_search.py` inside a scratch copy of `scripts/` because it rewrites `certificates.json`. These optional scripts use `python-flint==0.8.0` for the ternary search and assemblies, NumPy for `dense.py` and a C++17 compiler for the compiled checks. In a separate scratch run the regenerated certificates and four-axis exhaustion log matched the supplied bytes. The local ternary tests, six assemblies, dense lift and wiring checks passed.

## Reproduction

Use a POSIX shell, Python 3.10 or later, Git, and the Lean 4.34.1 distribution with `lean`, `leanchecker` and Lake on `PATH`. The three standard computations need only the Python standard library. The required Lean commit is `5045d0056413266e57c625dcd7c365b10e377c52`. Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`.

From the package root, choose one of the following setups.

1. For a trusted, populated Lake cache, set `MATHLIB_PACKAGES_DIR` to its `.lake/packages` directory, the parent of `mathlib` and its siblings. The verifier can run offline.

   ```sh
   export MATHLIB_PACKAGES_DIR="/path/to/.lake/packages"
   ./verify_all.sh
   ```

2. To use the package's own `.lake/packages`, leave the variable unset. For an empty cache, fetch the locked dependencies with Lake first. This step requires network access. Skip the Lake command if the cache is ready.

   ```sh
   unset MATHLIB_PACKAGES_DIR
   lake exe cache get
   ./verify_all.sh
   ```

The verifier checks all nine Git revisions in [lake-manifest.json](lake-manifest.json). Use a clean, trusted dependency build. A Git revision check alone cannot authenticate cached objects. The recorded runs used an existing cache. The project object directory starts empty on each run and is removed afterwards. Set `JOBS=2` to reduce concurrency or `PYTHON` to select the interpreter.

To compare two runs, use the same dependency setup for each. The commands below exit at the first discrepancy.

```sh
set -eu
saved=$(mktemp -d)
./verify_all.sh
for f in lean_verification.json fresh_replays.txt headlines.txt computational_checks.txt sources_90.sha256
do
    cp "results/$f" "$saved/$f"
done
./verify_all.sh
for f in "$saved"/*
do
    cmp "$f" "results/$(basename "$f")"
done
cmp scripts/sources_90.sha256 results/sources_90.sha256
```

For the optional supplemental replay, put `lean4lean` on `PATH` or set `LEAN4LEAN` to its executable. Run `./verify_all.sh --lean4lean` with the same dependencies. This performs the standard verification and adds [external_check.json](results/external_check.json), linked by SHA-256 to the standard JSON. Ordinary runs leave this optional file alone.
