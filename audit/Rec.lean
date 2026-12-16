import QMain
open Lean
run_cmd do
  let env ← getEnv
  let some i := env.find? `ReviewQ.exponent._unsafe_rec | throwError "x"
  logInfo m!"isUnsafe {i.isUnsafe} isPartial {i.isPartial} kind {match i with | .defnInfo d => (if d.safety == .partial then "defn/partial" else if d.safety == .unsafe then "defn/unsafe" else "defn/safe") | .opaqueInfo _ => "opaque" | _ => "other"}"
  let mut users : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Q" && mod != `Qq then
      for c in data.constNames do
        let some j := env.find? c | throwError "y"
        if j.getUsedConstantsAsSet.contains `ReviewQ.exponent._unsafe_rec then users := users.push c
  logInfo m!"users {users}"
