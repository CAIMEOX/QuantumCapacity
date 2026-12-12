import QuantumCapacity.Sofic
import MIPRE.TailoredMIP

/-! Q2 with the upstream proof of the tailored halting reduction supplied. -/
namespace QuantumCapacity

/-- The computably gapped finite-action problem used as input to EST-Q. -/
theorem finiteActionGap : FiniteActionGap :=
  finiteActionGapOf TailoredGameValue.tailored_halting_reduction

#print axioms finiteActionGap

end QuantumCapacity
