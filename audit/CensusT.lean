import Bridge79
import CircuitTransfer
import Coprime
import Forced202
import GammaBulk
import GammaCore
import GammaCorollaries
import GammaDenseChain
import GammaDenseCofactors
import GammaDenseFour
import GammaDenseFrame
import GammaDenseInterp
import GammaDenseLabels
import GammaDenseLinks
import GammaDensePaint
import GammaDensePath
import GammaDensePrefix
import GammaDenseSeed
import GammaDenseStep
import GammaDenseWire
import GammaEight
import GammaEightBound
import GammaGrowth
import GammaImproved
import GammaIntegral
import GammaLimit
import GammaMoment
import GammaOrder
import GammaPack
import GammaPath
import GammaRecurrence
import GammaSchedules
import GammaSeed
import GammaSerialize
import GammaSharper
import GammaTensor
import GammaTheta
import GammaWord
import Goal75
import Growth
import IntegralSmith
import Proof75
import ReviewGamma
import Seed117751
import Seed176
import Seed75
import SharpStatement
import SmithMarkovBounds
import Spec79
import UpperBound75

open Lean
set_option maxHeartbeats 130000000 in
run_cmd do
  let env ← getEnv
  let wanted : List String := ["Bridge79", "CircuitTransfer", "Coprime", "Forced202", "GammaBulk", "GammaCore", "GammaCorollaries", "GammaDenseChain", "GammaDenseCofactors", "GammaDenseFour", "GammaDenseFrame", "GammaDenseInterp", "GammaDenseLabels", "GammaDenseLinks", "GammaDensePaint", "GammaDensePath", "GammaDensePrefix", "GammaDenseSeed", "GammaDenseStep", "GammaDenseWire", "GammaEight", "GammaEightBound", "GammaGrowth", "GammaImproved", "GammaIntegral", "GammaLimit", "GammaMoment", "GammaOrder", "GammaPack", "GammaPath", "GammaRecurrence", "GammaSchedules", "GammaSeed", "GammaSerialize", "GammaSharper", "GammaTensor", "GammaTheta", "GammaWord", "Goal75", "Growth", "IntegralSmith", "Proof75", "ReviewGamma", "Seed117751", "Seed176", "Seed75", "SharpStatement", "SmithMarkovBounds", "Spec79", "UpperBound75"]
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
