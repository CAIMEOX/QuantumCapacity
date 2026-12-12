import QuantumCapacity.Checks
import QCAudit
import QuantumCapacity.Blocks.Obstruction
import QuantumCapacity.Oracle
import MIPStarRE.LDT.Test.MainTheorem.MainFormal
import QuantumCapacity.Coding.Theorem
import QuantumCapacity.Design
import QuantumCapacity.Compiler.Fixed
import QuantumCapacity.Signal.Coordinates
import Quantum.QuantumEntropy.VonNeumann.Basic
import Lean.Util.CollectAxioms

/-! Fail the build if an imported project theorem or a listed external result
uses axioms other than the usual three. Explicit hypotheses remain in theorem types. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut targets := #[
    ``MIPStarRE.LDT.Test.mainFormal,
    ``TailoredGameValue.tailored_halting_reduction,
    ``SubgroupTestValue.not_sofValueApproximable,
    ``MIPRE.Tailored.Sofic.mainTheoremII,
    ``MIPRE.Tailored.Sofic.exists_value_one_of_hasPerfectZPC,
    ``MIPRE.Tailored.Sofic.not_sofValueApproximable,
    ``QIT.MatrixMap.isCompletelyPositive_iff_mapsPositiveUnderAncilla,
    ``QIT.MatrixMap.isTracePreserving_iff_partialTraceB_choi,
    ``QIT.Channel.krausStinespring_outputChannel,
    ``QIT.State.relativeEntropy_dataProcessing_channel_ge,
    ``QIT.State.condMutualInfo_nonneg,
    ``QIT.State.alickiFannesWinter_conditionalEntropy,
    ``QIT.Channel.quantumCapacity,
    ``QIT.Channel.regularizedCoherentInformation,
    ``VonNeumann.vonNeumannEntropy_def]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "QGap" || mod.toString.startsWith "QC" ||
        mod.getRoot == `QuantumCapacity then
      for c in data.constants do
        if c.isTheorem || c.isAxiom then
          targets := targets.push c.name
  for n in targets do
    let bad := (← collectAxioms n).filter fun a =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    unless bad.isEmpty do
      throwError "Unexpected axioms in {n}: {bad}"
  logInfo m!"Checked axiom dependencies for {targets.size} declarations."
