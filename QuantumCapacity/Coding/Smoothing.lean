import QuantumCapacity.Coding.Normalize
import QIT.OneShot.GentleMeasurement
import QIT.Asymptotic.Typicality

/-! Two successive typical projections. No commutation between the joint
spectral projector and the environment projector is assumed. -/
noncomputable section
namespace QuantumCapacity.Coding

open QIT
open scoped MatrixOrder ComplexOrder Matrix

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] in
theorem psd_smul_mono {X Y : CMatrix A} (h : X ≤ Y) {c : ℝ} (hc : 0 ≤ c) :
    (c : ℂ) • X ≤ (c : ℂ) • Y := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul (show (0:ℂ) ≤ (c : ℂ) by exact_mod_cast hc)

theorem state_cap_reindex (ρ : State A) (e : A ≃ B) {c : ℝ}
    (h : ρ.matrix ≤ (c : ℂ) • 1) : (ρ.reindex e).matrix ≤ (c : ℂ) • 1 := by
  rw [Matrix.le_iff, State.reindex_matrix]
  have h' := (Matrix.le_iff.mp h).submatrix e.symm
  simpa only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_smul, Pi.smul_apply,
    Matrix.submatrix_one_equiv] using h'

theorem project_cap (P : CMatrix A) (hp : P.PosSemidef) (hi : P * P = P)
    (ρ : State A) {c : ℝ} (h : ρ.matrix ≤ (c : ℂ) • 1) :
    P * ρ.matrix * P ≤ (c : ℂ) • P := by
  have h' := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same P
  rwa [hp.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hi, ← Matrix.le_iff] at h'

theorem effect_distance (ρ σ : State A) (P : CMatrix A) (hp : P.PosSemidef) (hi : P * P = P) :
    (P * ρ.matrix).trace.re - (P * σ.matrix).trace.re ≤ dist ρ σ := by
  have he := hermitian_trace_mul_effect_le_posPart_trace (ρ.matrix - σ.matrix) P
    (ρ.pos.isHermitian.sub σ.pos.isHermitian) hp (Matrix.le_iff.mpr (projector_one_sub_posSemidef P hp hi))
  rwa [Matrix.trace_mul_comm, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    State.posPart_trace_eq_normalizedTraceDistance, Complex.ofReal_re] at he

theorem cut_state (P : CMatrix A) (hp : P.PosSemidef) (hi : P * P = P)
    (ρ : State A) {η c : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ 1 / 2)
    (ha : 1 - η ≤ (P * ρ.matrix).trace.re) (hc : 0 ≤ c)
    (hcap : P * ρ.matrix * P ≤ (c : ℂ) • P) :
    ∃ σ : State A, P * σ.matrix = σ.matrix ∧
      dist ρ σ ≤ √η + η ∧ σ.matrix ≤ ((2 * c : ℝ) : ℂ) • 1 := by
  let Y := P * ρ.matrix * P
  have hy : (1 : ℝ)/2 ≤ Y.trace.re := by
    unfold Y
    rw [projector_sandwich_trace_re_eq_acceptance _ hi]
    linarith
  have ht : 0 < Y.trace.re := by linarith
  let σ := State.normalizePSD Y (projector_sandwich_posSemidef P hp ρ) ht.ne'
  have hs : σ.matrix = ((Y.trace.re⁻¹ : ℝ) : ℂ) • Y := by
    unfold σ
    rw [State.normalizePSD_matrix]
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [hs, Matrix.mul_smul]
    have : P * Y = Y := by
      unfold Y
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hi]
    rw [this]
  · rw [dist, State.normalizedTraceDistance_comm]
    exact normalizedTraceDistance_normalize_projector_sandwich_le P hp hi ρ hη (by linarith) ha
  · have hP : P ≤ 1 := Matrix.le_iff.mpr (projector_one_sub_posSemidef P hp hi)
    have hb : Y ≤ (c : ℂ) • 1 := hcap.trans (psd_smul_mono hP hc)
    rw [hs]
    refine (psd_smul_mono hb (inv_nonneg.mpr ht.le)).trans ?_
    rw [smul_smul, ← Complex.ofReal_mul, Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
    have hle : Y.trace.re⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ht).mpr (by linarith)
    have hh := sub_nonneg.mpr (mul_le_mul_of_nonneg_right hle hc)
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hh)

theorem env_accept (ρ : State (A × B)) (P : CMatrix B) :
    (onEnv A P * ρ.matrix).trace = (P * ρ.marginalB.matrix).trace := by
  rw [← partialTraceA_trace (onEnv A P * ρ.matrix), partial_onEnv, State.marginalB_matrix]


/-- Account for the disturbance from the first cut in the second error. -/
private theorem two_tolerances {δ : ℝ} (hδ : 0 < δ) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ≤ 1/2 ∧ β ≤ 1/2 ∧
      α + (√α + α) ≤ β ∧ (√α + α) + (√β + β) ≤ δ := by
  let g : ℝ → ℝ := fun x => √x + x
  let b : ℝ → ℝ := fun x => x + g x
  have hg : Continuous g := by unfold g; fun_prop
  have hb : Continuous b := continuous_id.add hg
  have hf : Continuous (fun x => g x + g (b x)) := hg.add (hg.comp hb)
  have hlim : Filter.Tendsto (fun x => g x + g (b x)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [b, g] using (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hlim' : Filter.Tendsto b (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [b, g] using (hb.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have he := (hlim.eventually (eventually_lt_nhds hδ)).and
    ((hlim'.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))).and
      (show ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x from self_mem_nhdsWithin))
  obtain ⟨x, hx, hbx, hpos⟩ := he.exists
  have hxb : x ≤ b x := le_add_of_nonneg_right (by unfold g; positivity)
  exact ⟨x, b x, hpos, hpos.trans_le hxb, hxb.trans hbx.le, hbx.le, le_rfl, hx.le⟩

theorem flatten (ρ : State A) (n : ℕ) (a : ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : η ≤ 1/2) (hw : 1 - η ≤ ρ.typicalSubspaceSpectralWeight n a) :
    ∃ σ : State (TensorPower A n), dist (ρ.tensorPower n) σ ≤ √η + η ∧
      σ.matrix ≤ ((2 * (2 : ℝ) ^ (-((n:ℝ) * ρ.vonNeumann - (n:ℝ) * a)) : ℝ) : ℂ) • 1 := by
  have hacc : 1 - η ≤ (ρ.typicalSubspaceProjector n a * (ρ.tensorPower n).matrix).trace.re := by
    rw [Matrix.trace_mul_comm, State.typicalSubspaceProjector_trace_mul_re]
    exact hw
  obtain ⟨σ, _, hd, hc⟩ := cut_state _ (ρ.typicalSubspaceProjector_posSemidef n a)
    (ρ.typicalSubspaceProjector_idempotent n a) (ρ.tensorPower n) hη hsmall hacc
    (by positivity) (ρ.typicalSubspaceProjector_tensorPower_compress_le n a)
  exact ⟨σ, hd, hc⟩

/-- The smoothed joint state has both a small purity and a small
supporting projector on the second factor. -/
theorem smooth_iid (ρ : State (A × B)) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (σ : State (TensorPower A n × TensorPower B n)) (P : CMatrix (TensorPower B n)),
        P.PosSemidef ∧ P * P = P ∧ onEnv (TensorPower A n) P * σ.matrix = σ.matrix ∧
        dist (ρ.tensorPowerBipartite n) σ ≤ δ ∧
        P.trace.re ≤ 2 ^ ((n:ℝ) * (ρ.marginalB.vonNeumann + a)) ∧
        hilbertSchmidtSq σ.matrix ≤ 4 * (2:ℝ) ^ (-((n:ℝ) * ρ.vonNeumann - (n:ℝ) * a)) := by
  obtain ⟨α, β, hα, hβ, hα', hβ', hab, hcost⟩ := two_tolerances hδ
  have hα1 : (1:ℝ) - α < 1 := by linarith
  filter_upwards [(ρ.tendsto_typicalSubspaceSpectralWeight ha).eventually (eventually_gt_nhds hα1),
    (ρ.marginalB.tendsto_typicalSubspaceSpectralWeight ha).eventually (eventually_gt_nhds hα1)]
    with n h₁ h₂
  obtain ⟨τ, hd, hc⟩ := flatten ρ n a hα.le hα' h₁.le
  let e := tensorPowerProdEquiv A B n
  let τ' := τ.reindex e
  let P := ρ.marginalB.typicalSubspaceProjector n a
  let Q := onEnv (TensorPower A n) P
  have hp := ρ.marginalB.typicalSubspaceProjector_posSemidef n a
  have hi := ρ.marginalB.typicalSubspaceProjector_idempotent n a
  have hQ : Q.PosSemidef := onEnv_pos _ hp
  have hI : Q * Q = Q := onEnv_idem _ hi
  have hd' : dist (ρ.tensorPowerBipartite n) τ' ≤ √α + α :=
    (dist_reindex e _ _).le.trans hd
  have hacc : 1 - β ≤ (Q * τ'.matrix).trace.re := by
    have h := (effect_distance _ _ Q hQ hI).trans hd'
    unfold Q at h
    rw [env_accept, State.tensorPowerBipartite_marginalB, Matrix.trace_mul_comm P,
      State.typicalSubspaceProjector_trace_mul_re] at h
    unfold Q
    linarith
  obtain ⟨σ, hs, hdσ, hcσ⟩ := cut_state Q hQ hI τ' hβ.le hβ' hacc (by positivity)
    (project_cap Q hQ hI τ' (state_cap_reindex _ e hc))
  refine ⟨σ, P, hp, hi, hs,
    (State.normalizedTraceDistance_triangle _ _ _).trans ((add_le_add hd' hdσ).trans hcost), ?_, ?_⟩
  · unfold P
    rw [State.typicalSubspaceProjector_trace_re]
    exact ρ.marginalB.typicalSubspaceDimension_le_two_pow n a
  · refine (σ.hilbertSchmidtSq_matrix_le_of_le_smul_one (by positivity) hcσ).trans_eq ?_
    ring

end QuantumCapacity.Coding
end
