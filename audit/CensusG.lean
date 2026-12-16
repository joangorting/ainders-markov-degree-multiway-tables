import QAxis
import QBinary
import QBoard
import QBridge
import QBulk
import QCertificate
import QCircuit
import QExample
import QFrame
import QLift
import QLinks
import QLocal
import QMain
import QPaint
import QPath
import QRate
import QRouting
import QRun
import QSeed
import QSlot
import QSpec
import QStep
import QTables
import QTensor
import QTransfer
import QUpper
import QWire

open Lean
set_option maxHeartbeats 130000000 in
run_cmd do
  let env ← getEnv
  let wanted : List String := ["QAxis", "QBinary", "QBoard", "QBridge", "QBulk", "QCertificate", "QCircuit", "QExample", "QFrame", "QLift", "QLinks", "QLocal", "QMain", "QPaint", "QPath", "QRate", "QRouting", "QRun", "QSeed", "QSlot", "QSpec", "QStep", "QTables", "QTensor", "QTransfer", "QUpper", "QWire"]
  let mut seen : Nat := 0
  let mut num : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if wanted.contains mod.toString then
      logInfo m!"MODULE {mod} {data.constNames.size}"
      seen := seen + 1
      for c in data.constNames do
        let some i := env.find? c | throwError "missing"
        if i.isUnsafe || i.isAxiom then throwError "unsafe or axiom {c}"
        if i.isPartial then logInfo m!"partial helper {c}"
        for a in ← collectAxioms c do
          unless #[``propext,``Classical.choice,``Quot.sound].contains a do
            throwError "unexpected {a} in {c}"
        num := num + 1
  unless seen == wanted.length do throwError "missing modules"
  logInfo m!"CENSUS {seen} modules, {num} constants"
