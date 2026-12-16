"""Rebuild the frozen project, check it, and publish deterministic receipts."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
MANIFEST = ROOT / "scripts/sources_90.sha256"
SOURCE_PIN = "80f562a84daf304eb7e25bdc6cd633dc8b663e0405d568ac35686819c2e45363"
INPUT_PIN = "050fc16a08330c38ae5a49991c423b2bde33a5c15136f6ef281f3ebbc2114ec8"
LEAN_COMMIT = "5045d0056413266e57c625dcd7c365b10e377c52"
CHECKS = ("check_seed7.py", "pointwise.py", "small.py")
ARCHIVE = """assembled.py certificates.json dense.py dense_test.py exhaustive4.cpp
             exhaustive4.log rare_test.py search.cpp search4.txt search5.txt search6.txt
             smith_ternary_fibers.py tabu5.txt tabu6.txt test_word.py verify_search.py
             wiring.cpp""".split()
FRESH = ("GammaUnified", "SevenResults", "QMain", "GammaCorollaries", "GammaSchedules")
ALLOWED = ("propext", "Classical.choice", "Quot.sound")
FORBIDDEN = ("sorry", "sorryAx", "admit", "axiom", "native_decide", "unsafe",
             "implemented_by", "extern", "partial", "csimp")
HELPERS = ("Gamma.Dense.exponent._unsafe_rec", "ReviewQ.exponent._unsafe_rec")
CENSUSES = {"CensusT": (50, 1429), "CensusG": (27, 743), "CensusAdd": (8, 224)}
LAYERS = (
    "Bridge79 CircuitTransfer Coprime Forced202 Goal75 Growth IntegralSmith Proof75 "
    "Seed117751 Seed176 Seed75 SmithMarkovBounds Spec79 UpperBound75",
    "GammaBulk GammaCore GammaDenseChain GammaDenseCofactors GammaDenseFour GammaDenseFrame "
    "GammaDenseInterp GammaDenseLabels GammaDenseLinks GammaDensePaint GammaDensePath "
    "GammaDensePrefix GammaDenseSeed GammaDenseStep GammaDenseWire GammaGrowth GammaIntegral "
    "GammaMoment GammaOrder GammaPack GammaPath GammaRecurrence GammaSeed GammaSerialize "
    "GammaTensor GammaTheta GammaWord",
    "ReviewGamma GammaImproved GammaSharper GammaEight GammaEightBound SharpStatement",
    "GammaCorollaries",
    "GammaLimit GammaSchedules",
    "QAxis QBinary QBoard QBridge QBulk QCertificate QCircuit QExample QFrame QLift QLinks "
    "QLocal QMain QPaint QPath QRate QRouting QRun QSeed QSlot QSpec QStep QTables QTensor "
    "QTransfer QUpper QWire",
    "Blind Two GammaCompatibility GammaUnified SeedSeven SevenBounds SevenPointwise SevenResults",
)
LAYER = {m: i for i, group in enumerate(LAYERS, 1) for m in group.split()}
FILES = {m: Path("lean", m + ".lean") for m in LAYER}
FILES.update({m: Path("audit", m + ".lean") for m in ("Ax", "Rec", *CENSUSES)})
IMPORT = re.compile(r"^import ([\w.]+)", re.M)
AXIOMS = re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)
LEAN = ("lean", "-j2", "-DwarningAsError=true")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*cmd, **kwargs):
    proc = subprocess.run(cmd, cwd=ROOT, encoding="utf-8", stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, **kwargs)
    require(proc.returncode == 0, f"{' '.join(map(str, cmd))} exited {proc.returncode}\n{proc.stdout}")
    return proc.stdout


def inventory():
    require(digest(MANIFEST) == SOURCE_PIN, "Changed scripts/sources_90.sha256")
    entries = [line.split("  ") for line in MANIFEST.read_text().splitlines()]
    expected = {name: h for h, name in entries}
    paths = {p.relative_to(ROOT) for d in ("lean", "audit") for p in (ROOT / d).rglob("*.lean")}
    require(len(entries) == len(expected) == len(FILES) == 90 and len(LAYER) == 85 and
            paths == set(FILES.values()) == set(map(Path, expected)), "Lean inventory mismatch")
    actual = {p.as_posix(): digest(ROOT / p) for p in sorted(paths)}
    errors = [name for name in actual if actual[name] != expected[name]]
    require(not errors, f"Source SHA-256 mismatch: {errors}")
    inputs = ["FIBERCERT_LICENSE", "lake-manifest.json", "lakefile.toml", "lean-toolchain"]
    inputs.extend(f"scripts/{f}" for f in (*CHECKS, *ARCHIVE))
    lines = "".join(f"{digest(ROOT / p)}  {p}\n" for p in sorted(inputs))
    require(sha256(lines.encode()).hexdigest() == INPUT_PIN,
            "Changed Lake configuration, toolchain, license or computational inputs")
    return actual


def code_only(source):
    """Mask line comments, nested Lean block comments and quoted text, preserving lines."""
    # Keep expressions inside the single-line m!"...{expr}..." messages in this corpus.
    # Rec inspects the DefnSafety constructors .unsafe and .partial inside one of them.
    def interpolation(match):
        body = " ".join(re.findall(r"\{([^{}]*)\}", match[0]))
        return " " + re.sub(r"\.safety\s*==\s*\.(unsafe|partial)\b", " ", body) + " "

    source = re.sub(r'm!"[^\n]*"', interpolation, source)
    mask = list(source)
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            end = i + 2
            depth += 1
        elif depth:
            if source.startswith("-/", i):
                end = i + 2
                depth -= 1
            else:
                end = i + 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            if end < 0:
                end = len(source)
        elif source[i] == '"':
            end = i + 1
            while end < len(source) and source[end] != '"':
                end += 2 if source[end] == "\\" else 1
            require(end < len(source), "Unclosed quoted string")
            end += 1
        else:
            i += 1
            continue
        for j in range(i, end):
            if mask[j] != "\n":
                mask[j] = " "
        i = end
    require(depth == 0, "Unclosed block comment")
    return "".join(mask)


def scan(sources):
    # 'axioms' in '#print axioms' is a different token from the declaration 'axiom'.
    pattern = re.compile(r"\b(" + "|".join(FORBIDDEN) + r")\b")
    hits = [f"{FILES[m]}:{i}: {token}" for m, source in sources.items()
            for i, line in enumerate(code_only(source).splitlines(), 1)
            for token in pattern.findall(line)]
    require(not hits, "Forbidden tokens:\n" + "\n".join(hits))
    print("Forbidden tokens: 90 files, 0 violations", flush=True)


def dependencies(packages, sources):
    version = run("lean", "--version")
    require("version 4.34.1," in version and LEAN_COMMIT in version and
            (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1",
            f"Expected the pinned Lean 4.34.1 toolchain, found {version}")
    manifest = ROOT / "lake-manifest.json"
    pins = {p["name"]: p["rev"] for p in json.loads(manifest.read_bytes())["packages"]}
    libs = []
    for name, rev in pins.items():
        repo = packages / name
        require((repo / ".git").exists() and
                run("git", "-C", repo, "rev-parse", "HEAD").strip() == rev,
                f"Expected {name} at {rev} in {packages}")
        lib = repo / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    mathlib = packages / "mathlib/.lake/build/lib/lean"
    imports = {m for s in sources.values() for m in IMPORT.findall(s) if m.startswith("Mathlib.")}
    missing = sorted(m for m in imports if not (mathlib / (m.replace(".", "/") + ".olean")).is_file())
    require(not missing, f"Missing Mathlib objects for {missing}. Supply a built packages directory.")
    print(f"Lean 4.34.1 and {len(pins)} pinned Git revisions verified", flush=True)
    return libs, pins


def reports(log, count, label):
    rows = AXIOMS.findall(log)
    require(len(rows) == count and "sorryAx" not in log,
            f"{label}: expected {count} axiom reports, found {len(rows)}\n{log}")
    result = {}
    for name, text in rows:
        deps = set(text.replace(",", " ").split())
        require(deps.issubset(ALLOWED), f"{name}: unexpected axioms {deps}")
        result[name] = [a for a in ALLOWED if a in deps]
    return result


def build(sources, dest, env, jobs):
    deps = {m: set(IMPORT.findall(s)) & FILES.keys() for m, s in sources.items()}
    require(all(deps[m] <= LAYER.keys() for m in LAYER), "A mathematical module imports an audit")
    graph = TopologicalSorter(deps)
    graph.prepare()

    def compile_one(m):
        p = FILES[m]
        log = run(*LEAN, "-R", p.parent, "-o", dest / (m + ".olean"), p, env=env)
        reports(log, sources[m].count("#print axioms "), m)
        return m, log

    logs, pending = {}, set()
    with ThreadPoolExecutor(jobs) as pool:
        while graph.is_active():
            pending.update(pool.submit(compile_one, m) for m in graph.get_ready())
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for task in done:
                m, logs[m] = task.result()
                graph.done(m)
                print(f"Compiled {len(logs):2}/90 {m}", flush=True)
    return logs


def census(logs):
    sizes = {}
    groups = {}
    partial = []
    for audit, (modules, constants) in CENSUSES.items():
        log = logs[audit]
        rows = re.findall(r"^MODULE (\w+) (\d+)$", log, re.M)
        counts = {m: int(n) for m, n in rows}
        layers = {"CensusT": range(1, 6), "CensusG": [6], "CensusAdd": [7]}[audit]
        expected = {m for m in LAYER if LAYER[m] in layers}
        require(len(rows) == modules and counts.keys() == expected and
                sum(counts.values()) == constants and
                f"CENSUS {modules} modules, {constants} constants" in log.splitlines(),
                f"Incorrect {audit} output:\n{log}")
        sizes.update(counts)
        groups[audit] = dict(modules=modules, constants=constants)
        partial.extend(re.findall(r"^partial helper (.+)$", log, re.M))
    require(sorted(partial) == list(HELPERS), f"Unexpected partial helpers: {partial}")
    # Ax flags every partial definition. Rec isolates the general-q compiler helper.
    require(f"constants 743, bad [{HELPERS[1]}]" in logs["Ax"].splitlines(), logs["Ax"])
    require(logs["Rec"].splitlines() == ["isUnsafe false isPartial true kind defn/partial",
                                         f"users [{HELPERS[1]}]"], logs["Rec"])
    return sizes, groups


# Check the *two* generated recursors together over the union of the three censuses.
# The additional commands are read from stdin. No project module is added or edited.
HELPER_AUDIT = """
open Lean
set_option maxHeartbeats 130000000 in
run_cmd do
  let env ← getEnv
  let wanted : List String := MODULE_NAMES
  let helpers := #[`Gamma.Dense.exponent._unsafe_rec, `ReviewQ.exponent._unsafe_rec]
  let mut seen : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if wanted.contains mod.toString then
      for c in data.constNames do
        let some info := env.find? c | throwError "missing {c}"
        if info.isUnsafe || info.isAxiom || info.isPartial != helpers.contains c then
          throwError "invalid declaration {c}"
        if (Lean.Compiler.getImplementedBy? env c).isSome || isExtern env c then
          throwError "alternate implementation {c}"
        let used := info.getUsedConstantsAsSet
        for h in helpers do
          if used.contains h then logInfo m!"USE {h} {c}"
        seen := seen + 1
  logInfo m!"VISITED {seen}"
"""

HEADLINES = {
    "GammaCompatibility": """fixed_alphabets degree_ternary basis_ternary caps_ternary
         certificate_seven pointwise_seven liminf_seven matrix_seven""",
    "Gamma.Dense.Seven": "witness",
    "Gamma.Dense.SevenBounds": "middle rate363 lower pointwise asymptotic",
    "GammaQ": """minDegCap_q_lower_all direct_basis_q minDegCap_q_upper minDegCap_q_theta
         degree_growth minDegCap_q_lower log_lower_of_cap reference basis_iff exists_deg_cap
         six_pairs four_thirteen review_bound degree_bound hadamard_sq hadamard log_upper
         upper_order exact_chain box_transfer dense uniform_witness""",
    "Blind": "D_eq theta binary ternary_cube theta_two theta_ge_two",
    "GammaCorollaries": """seed_inverse chi_attained chi_attained_rat kappaW_eq_chi_cube
         kappaW_star_eq_kappaW kappaW_star_eq_chi_cube chi_cube_log_bounds chi_cube_interval
         chi_cube_theta kappaW_star_log_bounds kappaW_star_interval kappaW_star_theta""",
    "Gamma.Dense": """step Seed.force finite_bound protectedRate_positive_gains protected_lift adjustedRate_lift
         adjustedRate_tendsto protectedRate_tendsto protectedConstant_lower protectedConstant_upper
         protected_limit_exists protected_chi_cube protected_kappaW_star protected_minDegCap
         rate_liminfs sublinear_lift schedule_comparison sublinear_tendsto sublinear_same_limit
         protectedConstant_le_sublinear sqrt_schedule_optimal full_seed full_zero_seed
         Seed.full_gain full_rate_zero linear_lower_counterexample""",
    "Bridge79": "reference",
    "SmithMarkov": "degree_bound upper_rate",
    "Gamma": "minDegCap_theta theta_order",
    "Gamma.Integral": "integral_inverse end_mark",
    "Gamma.Dense.FourCheck": "unit_det signed_minors",
    "ExternalEight": "eight_seed interval direct_basis",
}


def audit(env):
    imports = "".join(f"import {m}\n" for m in sorted(LAYER))
    helpers = HELPER_AUDIT.replace("MODULE_NAMES", json.dumps(sorted(LAYER)))
    log = run(*LEAN, "--stdin", input=imports + helpers, env=env)
    expected = [f"USE {h} {h}" for h in HELPERS] + ["VISITED 2396"]
    require(sorted(log.splitlines()) == sorted(expected), f"Unexpected helper usage:\n{log}")
    names = [f"{ns}.{n}" for ns, group in HEADLINES.items() for n in group.split()]
    query = "".join(f"#check {n}\n#print axioms {n}\n" for n in names)
    log = run(*LEAN, "--stdin", input=imports + query, env=env)
    heads = reports(log, len(names), "headlines")
    require(heads.keys() == set(names), f"Missing or unexpected reports: {heads.keys() ^ set(names)}")
    print(f"Audited {len(heads)} headlines and 2,396 constants, both helpers self-only", flush=True)
    return log, heads


def computational_checks():
    outputs = {}
    for name in CHECKS:
        # Isolated Python ignores PYTHONOPTIMIZE. Each original script also checks __debug__.
        out = run(sys.executable, "-I", "-B", ROOT / "scripts" / name)
        require(out.startswith("PASS"), f"{name}: {out}")
        outputs[name] = out
        print(f"{name} PASS", flush=True)
    return "".join(f"[{name}]\n{out}\n" for name, out in outputs.items())


def replay(env, jobs):
    def one(m):
        out = run("leanchecker", "-v", m, env=env)
        require(out.strip() == f"replaying {m}", f"Wrong replay for {m}: {out}")

    def fresh(m):
        out = run("leanchecker", "--fresh", m, env=env)
        require(not out.strip(), f"Unexpected fresh replay output for {m}: {out}")
        print(f"leanchecker --fresh {m} PASS", flush=True)
        return f"leanchecker --fresh {m}\tPASS\texit=0\n"

    with ThreadPoolExecutor(jobs) as pool:
        for i, _ in enumerate(pool.map(one, sorted(FILES)), 1):
            if i % 10 == 0:
                print(f"leanchecker -v: {i}/90 passed", flush=True)
        print("Starting five fresh replays including imports", flush=True)
        return "".join(pool.map(fresh, FRESH))


def supplemental(executable, env, jobs, heads):
    def check(m):
        out = run(executable, "-v", m, env=env)
        count = re.search(r"^checked (\d+) declarations\s*\Z", out, re.M)
        require(count and f"replaying {m}" in out.splitlines(), f"Lean4Lean {m}: {out}")
        theorems = set(re.findall(r"^adding thmDecl (\S+)$", out, re.M))
        return int(count[1]), theorems

    counts, seen = {}, set()
    with ThreadPoolExecutor(jobs) as pool:
        modules = sorted(LAYER)
        for m, (n, proofs) in zip(modules, pool.map(check, modules)):
            counts[m] = n
            seen.update(proofs)
            if len(counts) % 10 == 0:
                print(f"Lean4Lean: {len(counts)}/85 passed", flush=True)
    require(heads.keys() <= seen, f"Lean4Lean missed {heads.keys() - seen}")
    return dict(checker="lean4lean -v", status="PASS", modules=counts,
                per_module_declarations_total=sum(counts.values()), headlines=sorted(heads),
                executable_sha256=digest(Path(executable)))


def json_text(data):
    return json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n"


def publish(files):
    RESULTS.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=RESULTS) as tmp:
        for name, content in files.items():
            (Path(tmp) / name).write_bytes(content.encode("utf-8"))
        for name in files:
            (Path(tmp) / name).replace(RESULTS / name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean4lean", action="store_true",
                        help="also replay the 85 mathematical modules with LEAN4LEAN or lean4lean on PATH")
    args = parser.parse_args()
    packages = os.environ.get("MATHLIB_PACKAGES_DIR")
    packages = Path(packages).expanduser().resolve() if packages else ROOT / ".lake/packages"
    if not packages.is_dir():
        parser.error("No Lake packages directory. Use MATHLIB_PACKAGES_DIR=/path/to/.lake/packages "
                     "./verify_all.sh or populate ./.lake/packages with 'lake exe cache get'.")
    jobs = int(os.environ.get("JOBS", min(5, max(1, (os.cpu_count() or 2) // 2))))
    require(jobs > 0, "JOBS must be positive")
    external = None
    if args.lean4lean:
        path = shutil.which(os.environ.get("LEAN4LEAN", "lean4lean"))
        require(path, "Set LEAN4LEAN to the optional executable or put lean4lean on PATH")
        external = Path(path).resolve()

    before = inventory()
    print("Source SHA-256 before: 90/90 match", flush=True)
    sources = {m: (ROOT / p).read_text(encoding="utf-8") for m, p in FILES.items()}
    scan(sources)
    libs, pins = dependencies(packages, sources)
    checks = computational_checks()
    with tempfile.TemporaryDirectory(prefix="unified-lean-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *libs])), LEAN_NUM_THREADS="2")
        logs = build(sources, Path(tmp), env, jobs)
        sizes, groups = census(logs)
        head_log, heads = audit(env)
        fresh_log = replay(env, jobs)
        if external:
            supplement = supplemental(external, env, jobs, heads)
    after = inventory()
    require(before == after, "Sources changed while verifying")
    print("Source SHA-256 after: 90/90 match", flush=True)

    files = {"sources_90.sha256": MANIFEST.read_text(encoding="utf-8"),
             "computational_checks.txt": checks, "fresh_replays.txt": fresh_log,
             "headlines.txt": head_log}
    modules = {}
    for m, p in FILES.items():
        modules[m] = dict(source=p.as_posix(), sha256=before[p.as_posix()],
                          compile="PASS", replay="PASS", axiom_reports=len(AXIOMS.findall(logs[m])))
        if m in LAYER:
            modules[m].update(layer=LAYER[m], constants=sizes[m])
    receipt = dict(
        status="PASS", lean="4.34.1", lean_commit=LEAN_COMMIT, dependencies=pins,
        source_hashes=dict(before=90, after=90, manifest_sha256=SOURCE_PIN),
        other_inputs_sha256=INPUT_PIN,
        forbidden_tokens=dict(files=90, tokens=FORBIDDEN, violations=0),
        compiler=" ".join(LEAN), compiled=len(logs), replayed=len(modules),
        replay="leanchecker -v", fresh_replays={m: "PASS" for m in FRESH},
        allowed_axioms=ALLOWED, headline_axioms=heads, census=groups, constants=sum(sizes.values()),
        in_source_axiom_reports=sum(m["axiom_reports"] for m in modules.values()),
        partial_helpers={h: dict(is_unsafe=False, users=[h]) for h in HELPERS}, modules=modules,
        computational_checks={n: dict(status="PASS", sha256=digest(ROOT / "scripts" / n)) for n in CHECKS},
        receipt_sha256={k: sha256(v.encode()).hexdigest() for k, v in files.items()})
    files["lean_verification.json"] = json_text(receipt)
    if external:
        supplement["base_receipt_sha256"] = sha256(files["lean_verification.json"].encode()).hexdigest()
        files["external_check.json"] = json_text(supplement)
    publish(files)
    print(f"PASS: 90 builds, 90 replays, 5 fresh replays, 3 computations, {len(files)} receipts")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(f"Verification failed: {error}")
