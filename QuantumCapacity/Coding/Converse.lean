import QuantumCapacity.Coding.Mixed
import QIT.Information.Entropy.MaximallyMixed

/-! Weak converse for the unassisted capacity in `QIT.Coding.Quantum.Basic`.
No hypotheses on the encoder, decoder, reference size or convergence rate
are needed. In particular, there is no appeal to a strong converse. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT Filter
open scoped Topology

universe u v w t
variable {A : Type u} {B : Type v} {R : Type w} {T : Type t}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Nonempty R] [Fintype T] [DecidableEq T]

theorem target_information {N : Channel A B} (C : EntanglementGenerationCode N R T) :
    C.targetState.coherentInformation = C.logDimension := by
  let : Nonempty T := Nonempty.map C.pairing inferInstance
  rw [State.coherentInformation_eq, EntanglementGenerationCode.targetState,
    State.maximallyEntangled, PureVector.maximallyEntangled_marginalB,
    State.vonNeumann_maximallyMixed, State.pureVector_vonNeumann_eq_zero,
    sub_zero, EntanglementGenerationCode.logDimension, C.dimension_eq_target_card]

theorem code_information {N : Channel A B} (C : EntanglementGenerationCode N R T)
    {ε : ℝ} (hε : 0 ≤ ε) (he : C.error ≤ ε ^ 2) :
    (1 - 2 * ε) * C.logDimension - afwContinuityModulus 1 ε ≤ N.coherentInformation := by
  have hd : C.outputState.normalizedTraceDistance C.targetState ≤ ε :=
    (State.fuchs_van_de_graaf_upper _ _).trans (Real.sqrt_le_iff.mpr ⟨hε, he⟩)
  have hi := (coherent_decode_le C.channelOutput C.decoder).trans
    (coherent_mixed_le N C.encodedState)
  change C.outputState.coherentInformation ≤ N.coherentInformation at hi
  have hl := (abs_le.mp (coherentInformation_continuity _ _ ε hd)).1
  rw [target_information] at hl
  have hmod : afwContinuityModulus (Fintype.card R) ε =
      2 * ε * C.logDimension + afwContinuityModulus 1 ε := by
    simp [afwContinuityModulus, EntanglementGenerationCode.logDimension,
      EntanglementGenerationCode.dimension, log2]
  rw [hmod] at hl
  linarith

theorem code_rate (N : Channel A B) [Nonempty A] {n : ℕ} (hn : 0 < n)
    (C : EntanglementTransmissionCode (N.tensorPower n) R R R)
    {ε : ℝ} (hε : 0 ≤ ε) (he : C.error ≤ ε ^ 2) :
    (1 - 2 * ε) * C.rate n - afwContinuityModulus 1 ε ≤ N.regularizedCoherentInformation := by
  let G := EntanglementGenerationCode.ofTransmission C
  have h := code_information G hε he
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul := le_mul_of_one_le_right (afwContinuityModulus_nonneg (d := 1) hε) hnR
  refine le_trans ?_ (N.blockCoherentInformationRate_le_regularized n hn)
  change (1 - 2 * ε) * (G.logDimension / n) - _ ≤ _
  rw [← mul_div_assoc, div_sub' (by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

theorem achievable_le_regularized (N : Channel A B) [Nonempty A] {r : ℝ}
    (hr : N.IsAchievableQuantumRate r) : r ≤ N.regularizedCoherentInformation := by
  suffices ∀ δ : ℝ, 0 < δ → r - δ ≤ N.regularizedCoherentInformation by
    by_contra! h
    have := this ((r - N.regularizedCoherentInformation) / 2) (by linarith)
    linarith
  intro δ hδ
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun ε : ℝ => (1 - 2 * ε) * (r - δ) - afwContinuityModulus 1 ε)
      (𝓝[>] 0) (𝓝 (r - δ)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (he.const_mul 2)).mul_const
      (r - δ)).sub (tendsto_afwContinuityModulus_nhdsWithin_zero_right 1)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, he.eventually (eventually_lt_nhds (show (0 : ℝ) < 1/2 by norm_num))]
    with ε hpos hsmall
  change 0 < ε at hpos
  change ε < 1 / 2 at hsmall
  obtain ⟨n₀, h⟩ := hr δ hδ (ε ^ 2) (by positivity)
  obtain ⟨M, iF, iD, iN, C, hrate, herr⟩ := h (n₀ + 1) (by omega) (by omega)
  refine le_trans ?_ (code_rate N (Nat.succ_pos _) C hpos.le herr)
  exact sub_le_sub (mul_le_mul_of_nonneg_left hrate (by linarith)) le_rfl

theorem zero_achievable (N : Channel A B) [Nonempty A] : N.IsAchievableQuantumRate 0 := by
  intro δ hδ ε hε
  refine ⟨1, fun n _ _ => ?_⟩
  let : Nonempty (TensorPower A n) := tensorPower_nonempty_of_nonempty n
  let M := PUnit.{u+1}
  let C : EntanglementTransmissionCode (N.tensorPower n) M M M :=
    ⟨Channel.prepare (fun _ => State.maximallyMixed _),
     Channel.prepare (fun _ => State.maximallyMixed _), Equiv.refl _, Equiv.refl _⟩
  refine ⟨M, inferInstance, inferInstance, inferInstance, C, ?_, ?_⟩
  · simp [EntanglementTransmissionCode.rate, EntanglementGenerationCode.rate,
      EntanglementGenerationCode.logDimension, EntanglementGenerationCode.dimension, M,
      log2, hδ.le]
  · let G := EntanglementGenerationCode.ofTransmission C
    have hsing (ρ : State (M × M)) (i j : M × M) : ρ.matrix i j = 1 := by
      let : Unique (M × M) := ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun _ => Subsingleton.elim _ _⟩
      have h := ρ.trace_eq_one
      rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply] at h
      rwa [Subsingleton.elim i default, Subsingleton.elim j default]
    have hsame : G.outputState = G.targetState := by
      apply State.ext
      ext i j
      rw [hsing, hsing]
    have he := State.one_sub_squaredFidelity_le_two_mul_normalizedTraceDistance
      G.outputState G.targetState
    rw [hsame, State.normalizedTraceDistance_self, mul_zero] at he
    change 1 - G.outputState.squaredFidelity G.targetState ≤ ε
    rw [hsame]
    exact he.trans hε.le

theorem weak_converse (N : Channel A B) [Nonempty A] :
    N.quantumCapacity ≤ N.regularizedCoherentInformation :=
  N.quantumCapacity_le ⟨0, zero_achievable N⟩ fun _ hr => achievable_le_regularized N hr

theorem achievable_le_capacity (N : Channel A B) [Nonempty A] {r : ℝ}
    (hr : N.IsAchievableQuantumRate r) : r ≤ N.quantumCapacity :=
  N.le_quantumCapacity ⟨N.regularizedCoherentInformation, fun _ h => achievable_le_regularized N h⟩ hr

/-- An upper estimate for the output-minus-environment entropy of every
joint block input suffices for the operational upper bound. The choice
of dilation can depend on n but must realize the very same tensor power. -/
theorem capacity_upper (N : Channel A B) [Nonempty A] (q : ℝ)
    (upper : ∀ n : ℕ, 0 < n → ∃ (E : Type (max u v)) (_ : Fintype E) (_ : DecidableEq E)
        (V : ReferenceIsometry (TensorPower A n) (TensorPower B n × E)),
      V.outputChannel = N.tensorPower n ∧
      ∀ ρ : State (TensorPower A n), (V.outputChannel.applyState ρ).vonNeumann -
        (V.complementaryChannel.applyState ρ).vonNeumann ≤ q * n) :
    N.quantumCapacity ≤ q := by
  refine (weak_converse N).trans (csSup_le N.regularizedCoherentInformationValues_nonempty ?_)
  rintro _ ⟨n, hn, rfl⟩
  let : Nonempty (TensorPower A n) := tensorPower_nonempty_of_nonempty n
  obtain ⟨E, iF, iD, V, hV, h⟩ := upper n hn
  rw [← hV, div_le_iff₀ (by positivity)]
  exact (coherent_le_iff V _).mpr h

#print axioms weak_converse
#print axioms capacity_upper

end QuantumCapacity.Coding
end
