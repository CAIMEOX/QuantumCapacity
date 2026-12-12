import QuantumCapacity.Coding.Recovery

/-! From reference-environment decoupling to a legal unassisted transmission
code. The decoupled input need not have an exactly flat reference; Uhlmann
recovery is used once at the sender and once at the receiver. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped Matrix

variable {A B E R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]

def groupEnvironment (R B E : Type*) : R × (B × E) ≃ (R × E) × B where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun p := (p.1.1, p.2, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def environmentVector (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :=
  (V.applyPureVectorRight ψ).reindex (groupEnvironment R B E)

theorem environment_marginal (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    (environmentVector V ψ).state.marginalA = right V.complementaryChannel ψ.state := by
  apply State.ext
  ext p q
  rw [environmentVector, PureVector.reindex_state, right_matrix]
  change (∑ b : B, (V.applyPureVectorRight ψ).state.matrix (p.1, b, p.2) (q.1, b, q.2)) = _
  rw [V.rankOne_applyPureVectorRight]
  exact congrFun (congrFun (V.complementaryChannel_map
    (ReferenceIsometry.rightBlock ψ.state.matrix p.1 q.1)).symm p.2) q.2

theorem environment_receiver (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    (environmentVector V ψ).state.marginalB = V.outputChannel.applyState ψ.state.marginalB := by
  have h : (environmentVector V ψ).state.marginalB =
      (right V.outputChannel ψ.state).marginalB := by
    change _ = (((Channel.idChannel R).prod V.outputChannel).applyState ψ.state).marginalB
    rw [← dilated_reference, environmentVector, dilated, PureVector.reindex_state,
      PureVector.reindex_state]
    apply State.ext
    ext i j
    simp only [State.marginalB_matrix, State.marginalA_matrix, partialTraceA, partialTraceB,
      Fintype.sum_prod_type]
    rfl
  rw [h, right, State.marginalB_applyState_prod]

theorem discard_environment (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    left (Channel.traceOutRight R E) (environmentVector V ψ).state =
      right V.outputChannel ψ.state := by
  change _ = ((Channel.idChannel R).prod V.outputChannel).applyState ψ.state
  rw [← dilated_reference, environmentVector, dilated, PureVector.reindex_state,
    PureVector.reindex_state]
  apply State.ext
  ext i j
  rw [left_matrix]
  rfl

/-- Attach an independent environment, leaving the system to decode last. -/
def insertEnv (ρ : State (R × B)) (σ : State E) : State ((R × E) × B) :=
  (ρ.prod σ).reindex ((Equiv.prodAssoc R B E).trans (groupEnvironment R B E))

theorem insert_marginal (ρ : State (R × B)) (σ : State E) :
    (insertEnv ρ σ).marginalA = ρ.marginalA.prod σ := by
  apply State.ext
  ext p q
  change ∑ b, ρ.matrix (p.1, b) (q.1, b) * σ.matrix p.2 q.2 =
    (∑ b, ρ.matrix (p.1, b) (q.1, b)) * σ.matrix p.2 q.2
  rw [Finset.sum_mul]

theorem discard_insert (ρ : State (R × B)) (σ : State E) :
    left (Channel.traceOutRight R E) (insertEnv ρ σ) = ρ := by
  apply State.ext
  ext p q
  rw [left_matrix]
  change (∑ e, ρ.matrix (p.1, p.2) (q.1, q.2) * σ.matrix e e) = ρ.matrix p q
  rw [← Finset.mul_sum]
  change ρ.matrix p q * σ.matrix.trace = _
  rw [σ.trace_eq_one, mul_one]

theorem environment_entropy (V : ReferenceIsometry A (B × E)) (ψ : PureVector (R × A)) :
    (right V.complementaryChannel ψ.state).vonNeumann =
      (V.outputChannel.applyState ψ.state.marginalB).vonNeumann := by
  have h := State.pureVector_marginalA_vonNeumann_eq_marginalB (environmentVector V ψ)
  rwa [environment_marginal, environment_receiver] at h

variable [Nonempty R]

theorem decoder_of_decoupling (V : ReferenceIsometry A (B × E))
    (ψ : PureVector (R × A)) (σ : State E) {δ : ℝ}
    (h : dist (right V.complementaryChannel ψ.state) ((State.maximallyMixed R).prod σ) ≤ δ) :
    ∃ D : Channel B R, dist (right D (right V.outputChannel ψ.state))
      (State.maximallyEntangled (Equiv.refl R)) ≤ √(2 * δ) := by
  let ω := State.maximallyEntangled (Equiv.refl R)
  obtain ⟨D, hD⟩ := recover_right (environmentVector V ψ) (insertEnv ω σ)
  have hω : ω.marginalA = State.maximallyMixed R :=
    PureVector.maximallyEntangled_marginalA _
  rw [environment_marginal, insert_marginal, hω] at hD
  have hd := (dist_left (Channel.traceOutRight R E) _ _).trans hD
  rw [left_right, discard_environment, discard_insert] at hd
  exact ⟨D, hd.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by norm_num)))⟩

theorem encoder_of_decoupling (V : ReferenceIsometry A (B × E))
    (ψ : PureVector (R × A)) (σ : State E) {δ : ℝ}
    (h : dist (right V.complementaryChannel ψ.state) ((State.maximallyMixed R).prod σ) ≤ δ) :
    ∃ C : Channel R A,
      dist (right C (State.maximallyEntangled (Equiv.refl R))) ψ.state ≤ √(2 * δ) := by
  obtain ⟨C, hC⟩ := recover_right (PureVector.maximallyEntangled (Equiv.refl R)) ψ.state
  have hd := (dist_marginalA _ _).trans h
  have hp : ((State.maximallyMixed R).prod σ).marginalA = State.maximallyMixed R :=
    State.ext (State.partialTraceB_prod _ _)
  rw [right, State.marginalA_applyState_id_prod, hp] at hd
  unfold dist at hC
  rw [PureVector.maximallyEntangled_marginalA,
    State.normalizedTraceDistance_comm (State.maximallyMixed R)] at hC
  exact ⟨C, hC.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by norm_num)))⟩

theorem transmission_of_decoupling (V : ReferenceIsometry A (B × E))
    (ψ : PureVector (R × A)) (σ : State E) {δ : ℝ}
    (h : dist (right V.complementaryChannel ψ.state) ((State.maximallyMixed R).prod σ) ≤ δ) :
    ∃ code : EntanglementTransmissionCode V.outputChannel R R R,
      code.error ≤ 4 * √(2 * δ) := by
  obtain ⟨C, hC⟩ := encoder_of_decoupling V ψ σ h
  obtain ⟨D, hD⟩ := decoder_of_decoupling V ψ σ h
  let code : EntanglementTransmissionCode V.outputChannel R R R :=
    ⟨C, D, Equiv.refl _, Equiv.refl _⟩
  let G := EntanglementGenerationCode.ofTransmission code
  have h₁ : dist G.outputState (right D (right V.outputChannel ψ.state)) ≤ √(2 * δ) :=
    (dist_right D _ _).trans ((dist_right V.outputChannel _ _).trans hC)
  have h₂ : dist G.outputState G.targetState ≤ √(2 * δ) + √(2 * δ) :=
    (State.normalizedTraceDistance_triangle _ _ _).trans (add_le_add h₁ hD)
  refine ⟨code, ?_⟩
  change 1 - G.outputState.squaredFidelity G.targetState ≤ _
  exact (State.one_sub_squaredFidelity_le_two_mul_normalizedTraceDistance _ _).trans
    ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith))

end QuantumCapacity.Coding
end
