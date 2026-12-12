import QGapCompilerBob
import QGapFlagBridgeSSA
import QuantumCapacity.Coding.Mixed

/-! A common entropy convention for the finite weak signals, the physical
compiler (whose spectral functions use nats), and the operational channel. -/
noncomputable section
namespace QuantumCapacity.Entropy
open QIT QGapCompiler QGap.Activity
open scoped ComplexOrder MatrixOrder Matrix NNReal

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def S (X : CMatrix A) : ℝ := bits (vn X)

lemma xlog_eq (x : ℝ) : QIT.xlog2 x = x * Real.log x / Real.log 2 := by
  by_cases h : x = 0 <;> simp [h, QIT.xlog2, QIT.log2, mul_div_assoc]

theorem S_state (ρ : QIT.State A) : S ρ.matrix = ρ.vonNeumann := by
  rw [S, vn_eq ρ.pos.isHermitian, bits, QGapProjection.entropy, State.vonNeumann]
  simp only [xlog_eq, neg_div, Finset.sum_div]

theorem isometry_entropy (V : ReferenceIsometry A B) (ρ : QIT.State A) :
    ((Channel.ofReferenceIsometry V).applyState ρ).vonNeumann = ρ.vonNeumann := by
  let ψ := ρ.canonicalPurification
  have h := State.pureVector_marginalA_vonNeumann_eq_marginalB (V.applyPureVectorRight ψ)
  rw [V.marginalA_applyPureVectorRight, State.pureVector_marginalA_vonNeumann_eq_marginalB ψ] at h
  have hm : (V.applyPureVectorRight ψ).state.marginalB =
      (Channel.ofReferenceIsometry V).applyState ψ.state.marginalB := by
    apply State.ext
    rw [State.marginalB_matrix, V.rankOne_applyPureVectorRight, V.partialTraceA_applyMatrixRight]
    exact (MatrixMap.ofReferenceIsometry_apply V ψ.state.marginalB.matrix).symm
  rw [hm, Coding.canonical_marginal ρ] at h
  exact h.symm

theorem S_reindex (ρ : QIT.State A) (e : B ≃ A) :
    S (ρ.matrix.submatrix e e) = ρ.vonNeumann :=
  (S_state (ρ.reindex e.symm)).trans (ρ.vonNeumann_reindex e.symm)

theorem S_isometric (V : ReferenceIsometry A B) (X : CMatrix A)
    (ρ : QIT.State B) (he : ρ.matrix = V.matrix * X * V.matrixᴴ) :
    S ρ.matrix = S X := by
  have hx : V.matrixᴴ * ρ.matrix * V.matrix = X := by
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, V.isometry,
      Matrix.one_mul, Matrix.mul_assoc, V.isometry, Matrix.mul_one]
  have hp := ρ.pos.conjTranspose_mul_mul_same V.matrix
  rw [hx] at hp
  have ht : X.trace = 1 := by
    have h := ρ.trace_eq_one
    rwa [he, Matrix.trace_mul_cycle, V.isometry, Matrix.one_mul] at h
  let σ : QIT.State A := ⟨X, hp, ht⟩
  have hρ : ρ = (Channel.ofReferenceIsometry V).applyState σ :=
    State.ext (he.trans (MatrixMap.ofReferenceIsometry_apply V X).symm)
  change S ρ.matrix = S σ.matrix
  rw [S_state, S_state, hρ, isometry_entropy]

variable {W I : Type} [Fintype W] [Fintype I] [DecidableEq I]

def lawEnsemble (P : QGapNoise.Law W) (ρ : W → QIT.State A) : Ensemble W A where
  probs w := ⟨P.p w, P.nn w⟩
  weights_sum := by
    apply NNReal.eq
    exact (NNReal.coe_sum _ _).trans P.total
  states := ρ

theorem law_average (P : QGapNoise.Law W) (ρ : W → QIT.State A) (r c : A) :
    (lawEnsemble P ρ).averageState.matrix r c =
    ∑ w, (P.p w : ℂ) * (ρ w).matrix r c := by
  rw [Ensemble.averageState_matrix, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Coding.nnreal_smul, Matrix.smul_apply, smul_eq_mul]
    rfl

def realVector (v : A → ℝ) (hv : ∑ i, v i ^ 2 = 1) : PureVector A where
  amp i := (v i : ℂ)
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace, dotProduct]
    simp only [Complex.star_def, Complex.conj_ofReal, ← pow_two,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

theorem physical_state {M : QGap.Activity.State I} (h : Physical M) :
    ∃ ρ : QIT.State (Basis I), ρ.matrix = complexify M := by
  obtain ⟨U, iF, P, v, hv, he⟩ := h
  refine ⟨(lawEnsemble P (fun u => (realVector (v u) (hv u)).state)).averageState, ?_⟩
  ext r c
  rw [law_average]
  change _ = ((M r c : ℝ) : ℂ)
  simp only [he, QGapNoise.Law.E, QGapNoise.Law.raw, Complex.ofReal_sum, Complex.ofReal_mul,
    PureVector.state_matrix_apply, realVector, Complex.star_def, Complex.conj_ofReal]

end QuantumCapacity.Entropy
end
