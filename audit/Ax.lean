import QMain
open Lean
#print axioms GammaQ.minDegCap_q_theta
#print axioms GammaQ.direct_basis_q
#print axioms GammaQ.minDegCap_q_lower_all
#print axioms GammaQ.minDegCap_q_lower
#print axioms GammaQ.minDegCap_q_upper
#print axioms GammaQ.reference
#print axioms GammaQ.basis_iff
#print axioms GammaQ.exists_deg_cap
#print axioms GammaQ.four_thirteen
#print axioms GammaQ.review_bound
set_option pp.notation false in
set_option pp.fullNames true in
#check @GammaQ.minDegCap_q_theta
-- own census: every constant from a non-library module
run_cmd do
  let env ← getEnv
  let mut cnt : Nat := 0; let mut bad : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (mod.toString.startsWith "Q") && !(mod.toString.contains '.') && mod != `Qq then
      for c in data.constNames do
        cnt := cnt+1
        let some i := env.find? c | throwError "missing"
        if i.isUnsafe || i.isAxiom || i.isPartial then bad := bad.push c
        if (Lean.Compiler.getImplementedBy? env c).isSome || isExtern env c then bad := bad.push c
        for a in ← collectAxioms c do
          unless #[``propext,``Classical.choice,``Quot.sound].contains a do bad := bad.push c
  logInfo m!"constants {cnt}, bad {bad}"
