import QuantumCapacity.Coding.Local

/-! Uhlmann recovery by a local channel, with no restriction on the
purifying dimension. Only private ancillas are used. -/
noncomputable section
namespace QuantumCapacity.Coding

open QIT
variable {A B R S : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

theorem recover_pure (ψ : PureVector (R × A)) (θ : PureVector (S × A))
    (hA : Fintype.card A ≤ Fintype.card S) (hR : Fintype.card R ≤ Fintype.card S) :
    ∃ D : Channel R S, dist (left D ψ.state) θ.state ≤
      √(2 * dist ψ.state.marginalB θ.state.marginalB) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hR
  let W := ReferenceIsometry.ofInjective f f.injective
  have hψ : (W.applyPureVector ψ).Purifies ψ.state.marginalB :=
    W.applyPureVector_purifies (Ψ := ψ) rfl
  have hθ : θ.Purifies θ.state.marginalB := rfl
  obtain ⟨V, hV⟩ :=
    PureVector.exists_referenceIsometry_applyPureVector_normalizedTraceDistance_le_sqrt_two_mul_normalizedTraceDistance
      hψ hθ hA le_rfl
  refine ⟨(Channel.ofReferenceIsometry V).comp (Channel.ofReferenceIsometry W), ?_⟩
  rw [left_comp, left_isometry, left_isometry]
  exact hV

/-- Arbitrary target extension. Tensoring the purifying space by an
unused copy of R makes it big enough for both embeddings. -/
theorem recover_left (ψ : PureVector (R × A)) (σ : State (B × A)) :
    ∃ D : Channel R B, dist (left D ψ.state) σ ≤
      √(2 * dist ψ.state.marginalB σ.marginalB) := by
  obtain ⟨r, a⟩ := ψ.state.nonempty
  obtain ⟨b, _⟩ := σ.nonempty
  let G := R × (B × A)
  let pad : ReferenceIsometry (B × A) G :=
    ReferenceIsometry.ofInjective (fun x => (r, x)) (fun _ _ h => congrArg Prod.snd h)
  let ϕ := pad.applyPureVector σ.canonicalPurification
  have hϕ : ϕ.state.marginalB = σ :=
    State.ext (pad.applyPureVector_purifies σ.canonicalPurification_purifies)
  let θ := ϕ.reindex (Equiv.prodAssoc G B A).symm
  have htr : left (Channel.traceOutLeft G B) θ.state = σ := by
    rw [show θ = ϕ.reindex (Equiv.prodAssoc G B A).symm from rfl, PureVector.reindex_state,
      left_discard, hϕ]
  have hm : θ.state.marginalB = σ.marginalB := by
    conv_rhs => rw [← htr]
    rw [left, State.marginalB_applyState_prod, State.applyState_idChannel]
  have hA : Fintype.card A ≤ Fintype.card (G × B) :=
    Fintype.card_le_of_injective (fun i => ((r, b, i), b))
      (fun _ _ h => congrArg (fun t => t.1.2.2) h)
  have hR : Fintype.card R ≤ Fintype.card (G × B) :=
    Fintype.card_le_of_injective (fun i => ((i, b, a), b))
      (fun _ _ h => congrArg (fun t => t.1.1) h)
  obtain ⟨D, hD⟩ := recover_pure ψ θ hA hR
  rw [hm] at hD
  refine ⟨(Channel.traceOutLeft G B).comp D, ?_⟩
  have h := (dist_left (Channel.traceOutLeft G B) _ _).trans hD
  rw [left_comp]
  rwa [htr] at h

theorem recover_right (ψ : PureVector (A × R)) (σ : State (A × B)) :
    ∃ D : Channel R B, dist (right D ψ.state) σ ≤
      √(2 * dist ψ.state.marginalA σ.marginalA) := by
  obtain ⟨D, h⟩ := recover_left (ψ.reindex (Equiv.prodComm A R)) (swap σ)
  rw [PureVector.reindex_state] at h
  change dist (left D (swap ψ.state)) (swap σ) ≤
    √(2 * dist (swap ψ.state).marginalB (swap σ).marginalB) at h
  rw [swap_marginal, swap_marginal] at h
  have hs := dist_reindex (Equiv.prodComm B A) (left D (swap ψ.state)) (swap σ)
  change dist (swap (left D (swap ψ.state))) (swap (swap σ)) = _ at hs
  rw [swap_left, swap_swap, swap_swap] at hs
  exact ⟨D, hs.le.trans h⟩

end QuantumCapacity.Coding
end
