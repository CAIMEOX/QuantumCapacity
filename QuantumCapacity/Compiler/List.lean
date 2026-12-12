import QuantumCapacity.Listing
import QuantumCapacity.Compiler.Fixed
import QGapCompilerChoi

/-! Explicit basis order for algebraic purification and Choi flattening.
The construction below works with every supplied permutation of the
basis, including the list order used by a finite program. -/
noncomputable section
namespace QuantumCapacity

namespace Compiler
open QIT QGapCompiler
open scoped Matrix ComplexOrder
variable {X B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem gram_list (l : Listing B) (M : CMatrix B) (h : M.PosSemidef) :
    factor l.items M * (factor l.items M)ᴴ = M :=
  factor_gram _ l.nodup M h (fun _ j hj => False.elim (hj (l.full j)))

def fromMatrices (l : Listing B) (r : Listing E)
    (ξ : X → CMatrix B) (ζ : X → CMatrix E) (hξ : States ξ) (hζ : States ζ) : Signals X B E where
  U x := factor l.items (ξ x)
  V x := factor r.items (ζ x)
  hu x := by rw [gram_list l _ (hξ x).1, (hξ x).2.1]
  hv x := by rw [gram_list r _ (hζ x).1, (hζ x).2.1]

theorem fromMatrices_value [Fintype X] (l : Listing B) (r : Listing E)
    (ξ : X → CMatrix B) (ζ : X → CMatrix E) (hξ : States ξ) (hζ : States ζ)
    {n : ℕ} (p : (Fin n → X) → ℝ) :
    (fromMatrices l r ξ ζ hξ hζ).value p = bits (ideal p ξ ζ) := by
  simp only [Signals.value,fromMatrices,fun x => gram_list l _ (hξ x).1,
    fun x => gram_list r _ (hζ x).1]

end Compiler
end QuantumCapacity
end
