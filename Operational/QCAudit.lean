import QCStrict
import QGapOperationalTest
import Lean.Util.CollectAxioms

/-!
# Axiom audit for the operational gap and the strict lower cut

Check the actual exported statements used in the comparison. The goal
is to reject a hidden axiom anywhere in their proof dependencies. The
standalone replay step can additionally recheck the kernel declarations.
-/
open Lean

run_cmd do
  let targets := #[
    ``QuantumCapacity.ordinary_capacity_result,
    ``QuantumCapacity.positive_rational_reduction,
    ``QuantumCapacity.haltingReduction,
    ``QuantumCapacity.Coding.capacity_eq_regularized,
    ``QuantumCapacity.ScalarCode.real_sign,
    ``QuantumCapacity.Grid.fixed_iff_uniform,
    ``QuantumCapacity.QCut.literal_re,
    ``QGap.conversion_operational,
    ``QGap.hash_found,
    ``QGap.equation35]
  for name in targets do
    let xs ← collectAxioms name
    let extra := xs.filter fun a => !([`propext, `Classical.choice, `Quot.sound].contains a)
    unless extra.isEmpty do
      throwError "Unexpected axioms in {name}: {extra}"
    logInfo m!"{name} uses {xs}"

#print axioms QuantumCapacity.ordinary_capacity_result
#print axioms QuantumCapacity.positive_rational_reduction
#print axioms QGap.conversion_operational

