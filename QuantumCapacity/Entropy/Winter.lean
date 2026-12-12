import QuantumCapacity.Entropy.Labels

/-! Match the real-matrix hash certificate to the normalized trace
distance of actual complex classical-quantum states. -/
noncomputable section
namespace QuantumCapacity.Entropy

open QIT QGap.Activity QGapCompiler
open scoped Matrix MatrixOrder ComplexOrder

theorem real_traceNorm_le {A : Type} [Fintype A] [DecidableEq A] {M : Matrix A A ℝ}
    (h : M.IsHermitian) : QIT.traceNorm (asComplex M) ≤ QGapHash.traceNorm h := by
  let U : Matrix A A ℝ := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hv (j : A) : ∑ i, U i j ^ 2 = 1 := by
    have hh := congrArg (fun W : Matrix A A ℝ => W j j) hu
    simpa [Matrix.mul_apply, sq] using hh
  let v (i : A) := realVector (fun j => U j i) (hv i)
  have hdecomp : asComplex M =
      ∑ i : A, ((h.eigenvalues i : ℝ) : ℂ) • (v i).state.matrix := by
    have he : M = U * Matrix.diagonal h.eigenvalues * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
        Matrix.star_eq_conjTranspose] using h.spectral_theorem
    ext i j
    rw [asComplex_apply, Matrix.sum_apply]
    conv_lhs => rw [he, Matrix.mul_apply]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial,
      Matrix.smul_apply, smul_eq_mul, v, PureVector.state_matrix_apply, realVector,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hdecomp, QGapHash.traceNorm]
  refine (QIT.traceNorm_sum_le_sum_traceNorm _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (MatrixMap.traceNorm_complex_smul_le _ _).trans_eq ?_
  rw [traceNorm_posSemidef_eq_trace_re _ (v i).state.pos, (v i).state.trace_re_eq_one,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem bitH_eq (v : ℝ) : QIT.binaryEntropy v = QGapSignals.bitH v := by
  rw [QIT.binaryEntropy, xlog_eq, xlog_eq, QGapSignals.bitH,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  ring

/-- Winter's bound with a small classical register. The index size of the
quantum side information is unrestricted, and empty fibres are allowed. -/
theorem winter : QGap.Perfect.Winter perfectEntropy := by
  intro I X Y Z iF iD xF yF zF zD P Q g h M N hM hN D hD hdiff v _ _ hcost
  choose ρ hρ using fun x => physical_state (hM x)
  choose σ hσ using fun y => physical_state (hN y)
  have hmat : (grouped P g ρ).cqState.matrix - (grouped Q h σ).cqState.matrix =
      QIT.Classical.blockDiagonal (fun z => asComplex (D z)) := by
    rw [cq_blocks P g ρ hρ, cq_blocks Q h σ hσ, ← QIT.Classical.blockDiagonal_sub]
    refine congrArg QIT.Classical.blockDiagonal (funext fun z => ?_)
    ext i j
    rw [Matrix.sub_apply, asComplex_apply, asComplex_apply, asComplex_apply, hdiff,
      Complex.ofReal_sub]
    rfl
  have hdist : (grouped P g ρ).cqState.normalizedTraceDistance (grouped Q h σ).cqState ≤ v := by
    unfold QIT.State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance
    rw [hmat, QIT.Classical.traceNorm_blockDiagonal]
    have hu := (Finset.sum_le_sum (s := Finset.univ) fun z _ => real_traceNorm_le (hD z)).trans hcost
    linarith
  have hwin := QIT.State.alickiFannesWinter_conditionalEntropy _ _ _ hdist
  rw [afwContinuityModulus, log2, bitH_eq] at hwin
  rw [cq_eq P g ρ hρ, cq_eq Q h σ hσ]
  exact hwin

theorem agrees (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    QGap.Perfect.Agrees perfectEntropy (matrixEntropy I).principles :=
  perfect_agrees _ (fun _ => rfl)

#print axioms winter
end QuantumCapacity.Entropy
end
