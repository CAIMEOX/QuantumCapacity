import QGapDesignPhysical
import QIT.Channels.Stinespring

/-! Use the Q15/Q16 dilation in the same channel model as the coding interface. -/
noncomputable section
namespace QuantumCapacity

open QIT QGapDesign

variable {O C Y : Type*} [Fintype O] [DecidableEq O] [Fintype C] [DecidableEq C]
  [Fintype Y] [DecidableEq Y] {w : O → ℝ} {W : O → Y → C → ℂ} {L : ℝ}

/-- Bob receives the pair (label, quantum output). The second copy of the
label is the environment register. -/
def designIsometry (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : QGapProjection.First w W L) :
    ReferenceIsometry C ((O × Y) × O) where
  matrix := Matrix.of fun p x => dilation w W L p.1.1 p.1.2 p.2 x
  isometry := by
    ext x x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    exact QGapDesign.isometry hw hL hf x x'

/-- Both marginals come from the same matrix; no access to the other
receiver's register is included in either channel. -/
theorem design_marginals (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : QGapProjection.First w W L)
    (ρ : State C) :
    let V := designIsometry hw hL hf
    let joint := (Channel.ofReferenceIsometry V).applyState ρ
    V.outputChannel.applyState ρ = joint.marginalA ∧
    V.complementaryChannel.applyState ρ = joint.marginalB :=
  ⟨ReferenceIsometry.outputChannel_applyState _ _,
   ReferenceIsometry.complementaryChannel_applyState _ _⟩

end QuantumCapacity
end
