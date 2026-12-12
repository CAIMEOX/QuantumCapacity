import QuantumCapacity.Coding.Selection
import QuantumCapacity.Coding.Transmission

/-! A small unnormalized trace-norm discrepancy produces a genuine pure
input. Its normalization is chosen in the existence proof, never conditioned
on a channel outcome. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate

variable {M R A E : Type*} [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
  [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

theorem trace_error (X : CMatrix E) (σ : State E) (m : ℝ) :
    |X.trace.re - m| ≤ traceNorm (X - (m : ℂ) • σ.matrix) := by
  have h := (Complex.abs_re_le_norm _).trans (trace_abs_le_traceNorm (X - (m : ℂ) • σ.matrix))
  simpa [Matrix.trace_sub, Matrix.trace_smul, σ.trace_eq_one] using h

theorem rescale_close (ρ σ : State E) (t m ε : ℝ) (hm : 0 < m)
    (hc : traceNorm ((t : ℂ) • ρ.matrix - (m : ℂ) • σ.matrix) ≤ m * ε) :
    dist ρ σ ≤ ε := by
  have ht : |t - m| ≤ m * ε := by
    have h := (trace_error ((t : ℂ) • ρ.matrix) σ m).trans hc
    simpa [Matrix.trace_smul, ρ.trace_eq_one] using h
  have h₁ : traceNorm ((m : ℂ) • ρ.matrix - (t : ℂ) • ρ.matrix) ≤ m * ε := by
    rw [← sub_smul]
    refine (MatrixMap.traceNorm_complex_smul_le _ _).trans ?_
    rw [traceNorm_posSemidef_eq_trace_re _ ρ.pos, ρ.trace_re_eq_one, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact ht
  have h₂ := (traceNorm_triangle _ _ _).trans (add_le_add h₁ hc)
  rw [← smul_sub, traceNorm_real_smul_eq hm.le] at h₂
  apply le_of_mul_le_mul_left _ hm
  unfold dist State.normalizedTraceDistance normalizedTraceDistance traceNormDistance
  linarith

omit [DecidableEq M] [Fintype M] in
theorem project_pure (F : Matrix M R ℂ) (ψ : PureVector (R × A)) :
    project F ψ.state.matrix = rankOneMatrix ((F ⊗ₖ (1 : CMatrix A)) *ᵥ ψ.amp) := by
  rw [project, PureVector.state_matrix]
  change (F ⊗ₖ (1 : CMatrix A)) * Matrix.vecMulVec ψ.amp (star ψ.amp) *
    (F ⊗ₖ (1 : CMatrix A))ᴴ = Matrix.vecMulVec _ (star (_ *ᵥ ψ.amp))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem project_channel (F : Matrix M R ℂ) (N : Channel A E) (ρ : State (R × A)) :
    ((Channel.idChannel M).prod N).map (project F ρ.matrix) =
      project F (right N ρ).matrix := by
  ext p q
  change MatrixMap.kron (Channel.idChannel M).map N.map _ p q = _
  rw [MatrixMap.kron_idChannel_left_apply_slice, project_entry]
  have h : (fun k l => project F ρ.matrix (p.1,k) (q.1,l)) =
      ∑ i, ∑ j, (F p.1 i * conj (F q.1 j)) •
        (ReferenceIsometry.rightBlock ρ.matrix i j) := by
    funext k l
    rw [project_entry]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ReferenceIsometry.rightBlock]
  rw [h]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, right_matrix]
  rfl

theorem center_eq_smul (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M] (σ : State (R × E)) :
    center M σ.matrix =
      (Fintype.card M : ℂ) • ((State.maximallyMixed M).prod σ.marginalB).matrix := by
  ext i j
  have hn : (Fintype.card M : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [center, State.prod, State.maximallyMixed, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    State.marginalB_matrix]
  field_simp

theorem normalize_projection (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M]
    (N : Channel A E) (ψ : PureVector (R × A)) (τ : State (M × E))
    (F : Matrix M R ℂ) {ε : ℝ} (he : ε < 1)
    (h : traceNorm (project F (right N ψ.state).matrix -
      (Fintype.card M : ℂ) • τ.matrix) ≤ (Fintype.card M : ℝ) * ε) :
    ∃ ϕ : PureVector (M × A), dist (right N ϕ.state) τ ≤ ε := by
  let v := (F ⊗ₖ (1 : CMatrix A)) *ᵥ ψ.amp
  let t := (rankOneMatrix v).trace.re
  let m := (Fintype.card M : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos (α := M)
  have htr : (project F (right N ψ.state).matrix).trace.re = t := by
    rw [← project_channel, ((Channel.idChannel M).prod N).tracePreserving, project_pure]
  have hc : traceNorm (project F (right N ψ.state).matrix - (m : ℂ) • τ.matrix) ≤ m * ε := by
    simpa only [m, Complex.ofReal_natCast] using h
  have ht : 0 < t := by
    have hh := (trace_error _ _ _).trans hc
    rw [htr] at hh
    linarith [(abs_le.mp hh).1, mul_lt_mul_of_pos_left he hm]
  let ϕ := PureVector.normalize v ht
  have hp : (t : ℂ) • (right N ϕ.state).matrix = project F (right N ψ.state).matrix := by
    rw [← project_channel, project_pure]
    change (t : ℂ) • ((Channel.idChannel M).prod N).map ϕ.state.matrix =
      ((Channel.idChannel M).prod N).map (rankOneMatrix v)
    rw [← map_smul, PureVector.normalize_state_matrix, smul_smul]
    change ((Channel.idChannel M).prod N).map (((t : ℂ) * ((t⁻¹ : ℝ) : ℂ)) • rankOneMatrix v) = _
    rw [Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast ht.ne'), one_smul]
  refine ⟨ϕ, rescale_close _ _ t m _ hm ?_⟩
  rwa [hp]

/-- A one-shot coding theorem. The auxiliary state σ is used in the
analysis only. The projected vector is normalized before transmission. -/
theorem coding_of_smoothing (M : Type*) [Fintype M] [DecidableEq M] [Nonempty M]
    (V : ReferenceIsometry A (E × R)) {X : Type*} [Fintype X] [DecidableEq X]
    (ψ : PureVector (X × A)) (σ : State (X × R)) (P : CMatrix R)
    (hp : P.PosSemidef) (hi : P * P = P) (hx : onEnv X P * σ.matrix = σ.matrix)
    {ε δ : ℝ} (he : 0 ≤ ε) (hd : δ < 1)
    (hs : 2 * dist (right V.complementaryChannel ψ.state) σ + ε ≤ δ)
    (hm : (Fintype.card M : ℝ) * P.trace.re * hilbertSchmidtSq σ.matrix ≤ ε ^ 2) :
    ∃ code : EntanglementTransmissionCode V.outputChannel M M M, code.error ≤ 4 * √(2 * δ) := by
  obtain ⟨F, hF⟩ := select_matrix M (right V.complementaryChannel ψ.state) σ P hp hi hx he hm
  rw [center_eq_smul] at hF
  obtain ⟨ϕ, hϕ⟩ := normalize_projection M V.complementaryChannel ψ _ F hd
    (hF.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)))
  exact transmission_of_decoupling V ϕ σ.marginalB hϕ

#print axioms coding_of_smoothing

end QuantumCapacity.Coding
end
