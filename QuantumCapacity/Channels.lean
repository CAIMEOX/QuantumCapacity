import QIT.Core.Map.ChoiCharacterization
import QIT.Channels.Stinespring
import QIT.Coding.Quantum.Basic
import QIT.Information.Entropy.StrongSubadditivity
import QIT.Information.AlickiFannesWinter

/-! Project interface for the finite-dimensional, unassisted model.
QIT uses bits, squared fidelity, and normalized trace distance. -/
namespace QuantumCapacity

open QIT

universe u v
variable {A : Type u} {B : Type v}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Winter continuity for the signed entropy used in coherent information.
The logarithmic dimension factor involves only the first register. -/
theorem coherentInformation_continuity (ρ σ : State (A × B)) (ε : ℝ)
    (h : ρ.normalizedTraceDistance σ ≤ ε) :
    |ρ.coherentInformation - σ.coherentInformation| ≤ afwContinuityModulus (Fintype.card A) ε := by
  rw [State.coherentInformation, State.coherentInformation, neg_sub_neg, abs_sub_comm]
  exact State.alickiFannesWinter_conditionalEntropy ρ σ ε h

/-- The universal block criterion for the supremum. The corresponding
operational version is proved in `QuantumCapacity.Coding.Theorem`. -/
theorem regularized_le_iff_blocks (N : Channel A B) [Nonempty A] (q : ℝ) :
    N.regularizedCoherentInformation ≤ q ↔
      ∀ n : ℕ, 0 < n → (N.tensorPower n).coherentInformation / (n : ℝ) ≤ q := by
  constructor
  · exact fun h n hn => (N.blockCoherentInformationRate_le_regularized n hn).trans h
  · intro h
    apply csSup_le N.regularizedCoherentInformationValues_nonempty
    rintro _ ⟨n, hn, rfl⟩
    exact h n hn

end QuantumCapacity
