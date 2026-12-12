import QuantumCapacity.Hardness
import QuantumCapacity.Reduction

/-! The last logical implication for ordinary capacity. The compiler is
constructed in Computability.Program and applied in Noncomputability. -/
namespace QuantumCapacity

theorem not_uniform_of_compiler (compiler : GapCompiler) : ¬ UniformApproximation :=
  no_approximation_of_gap finiteActionGap compiler

#print axioms not_uniform_of_compiler

end QuantumCapacity
