import QuantumCapacity.Channels

/-! The coherent-information optimization with an arbitrary reference and a
specified physical Stinespring dilation. All statements are one-block, so
they also apply to an arbitrary joint input on a tensor power. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped ComplexOrder MatrixOrder Matrix

variable {A B E R T : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

theorem coherent_decode_le (ρ : State (R × B)) (D : Channel B T) :
    (((Channel.idChannel R).prod D).applyState ρ).coherentInformation ≤
      ρ.coherentInformation := by
  have h := mutualInformation_dataProcessing_local_channels_ge ρ (Channel.idChannel R) D
  unfold mutualInformation at h
  rw [State.marginalA_applyState_id_prod] at h
  rw [State.coherentInformation_eq, State.coherentInformation_eq]
  linarith

/-- Pure input/reference after the isometry, grouped as (reference, Bob), Eve. -/
def dilated (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    PureVector ((R × B) × E) :=
  (V.applyPureVectorRight ψ).reindex (Equiv.prodAssoc R B E).symm

theorem dilated_reference (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    (dilated V ψ).state.marginalA =
      ((Channel.idChannel R).prod V.outputChannel).applyState ψ.state := by
  apply State.ext
  ext p q
  rw [dilated, PureVector.reindex_state]
  change (∑ z : E, (V.applyPureVectorRight ψ).state.matrix (p.1, (p.2, z)) (q.1, (q.2, z))) =
    MatrixMap.kron (Channel.idChannel R).map V.outputChannel.map ψ.state.matrix p q
  rw [V.rankOne_applyPureVectorRight, MatrixMap.kron_idChannel_left_apply_slice]
  exact congrFun (congrFun (V.outputChannel_map
    (ReferenceIsometry.rightBlock ψ.state.matrix p.1 q.1)).symm p.2) q.2

theorem dilated_environment (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    (dilated V ψ).state.marginalB =
      V.complementaryChannel.applyState ψ.state.marginalB := by
  have h : (dilated V ψ).state.marginalB =
      (V.applyPureVectorRight ψ).state.marginalB.marginalB := by
    apply State.ext
    ext i j
    simp only [dilated, PureVector.reindex_state, State.marginalB_matrix, partialTraceA,
      State.reindex_matrix, Matrix.submatrix_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [h]
  apply State.ext
  rw [State.marginalB_matrix, State.marginalB_matrix, V.rankOne_applyPureVectorRight,
    V.partialTraceA_applyMatrixRight]
  exact (V.complementaryChannel_map ψ.state.marginalB.matrix).symm

/-- Q1 in QIT's convention. No rank restriction on the input or change of
the physical environment is used. -/
theorem coherent_dilation (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    V.outputChannel.coherentInformationFor ψ =
      (V.outputChannel.applyState ψ.state.marginalB).vonNeumann -
      (V.complementaryChannel.applyState ψ.state.marginalB).vonNeumann := by
  have h := State.pureVector_marginalA_vonNeumann_eq_marginalB (dilated V ψ)
  rw [dilated_reference, dilated_environment] at h
  rw [Channel.coherentInformationFor, State.coherentInformation_eq,
    State.marginalB_applyState_prod, h]

theorem canonical_marginal (ρ : State A) :
    ρ.canonicalPurification.state.marginalB = ρ :=
  State.ext ((PureVector.purifies_iff _ _).mp ρ.canonicalPurification_purifies)

theorem coherent_rate_le (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    (V.outputChannel.applyState ρ).vonNeumann -
      (V.complementaryChannel.applyState ρ).vonNeumann ≤ V.outputChannel.coherentInformation := by
  have h := V.outputChannel.coherentInformationFor_le ρ.canonicalPurification
  rwa [coherent_dilation, canonical_marginal] at h

theorem coherent_le_iff (V : ReferenceIsometry A (B × E)) [Nonempty A] (c : ℝ) :
    V.outputChannel.coherentInformation ≤ c ↔
    ∀ ρ : State A, (V.outputChannel.applyState ρ).vonNeumann -
      (V.complementaryChannel.applyState ρ).vonNeumann ≤ c := by
  refine ⟨fun h ρ => (coherent_rate_le V ρ).trans h, fun h => ?_⟩
  apply csSup_le V.outputChannel.coherentInformationValues_nonempty
  rintro _ ⟨ψ, rfl⟩
  change V.outputChannel.coherentInformationFor ψ ≤ c
  rw [coherent_dilation]
  exact h _

/-- The input-sized reference optimization bounds every pure candidate,
even if its reference was much larger than the channel input. -/
theorem coherent_pure_le (N : Channel A B) (ψ : PureVector (R × A)) :
    N.coherentInformationFor ψ ≤ N.coherentInformation := by
  have h := coherent_rate_le N.krausStinespring ψ.state.marginalB
  rw [← coherent_dilation, Channel.krausStinespring_outputChannel] at h
  exact h

end QuantumCapacity.Coding
end
