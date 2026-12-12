import QCCutAnalysisDefs
import QGapLetterRatEntropy

/-! Trace polynomials approximate entropy even at zero eigenvalues. -/
noncomputable section
open Matrix Finset QGapCompiler
open scoped ComplexConjugate ComplexOrder
namespace QuantumCapacity.QCut

private lemma scalar_error (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let a := - (p * Real.log p) - p * ∑ i ∈ range m, (1-p)^(i+1) / ((i:ℝ)+1)
    0 ≤ a ∧ a ≤ 1 / ((m:ℝ)+1) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
    positivity
  have ht := QGap.Letter.tail_bound (sub_nonneg.mpr hp') (by linarith : 1-p < 1) m
  dsimp only at ht ⊢
  rw [sub_sub_cancel] at ht
  have hlo := mul_nonneg h.le ht.1
  have hhi := mul_le_mul_of_nonneg_left ht.2 h.le
  rw [← mul_div_assoc, mul_inv_cancel₀ h.ne'] at hhi
  constructor <;> linarith only [hlo,hhi]

lemma ln2_error (m : ℕ) :
    0 ≤ Real.log 2 - ln2 m ∧ Real.log 2 - ln2 m ≤ 2 / ((m:ℝ)+1) := by
  have ht := QGap.Letter.tail_bound (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) m
  dsimp only at ht
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg, inv_inv] at ht
  exact ht

section MatrixError
variable {I : Type} [Fintype I] [DecidableEq I] {M : Square I}

private lemma trace_powers (h : M.IsHermitian) (k : ℕ) :
    (M * (1 - M)^k).trace.re =
      ∑ i, h.eigenvalues i * (1 - h.eigenvalues i)^k := by
  let φ := Unitary.conjStarAlgAut ℂ (Square I) h.eigenvectorUnitary
  let D : Square I := diagonal (fun i => (h.eigenvalues i : ℂ))
  have hd : M = φ D := h.spectral_theorem
  have htr (P : Square I) : (φ P).trace = P.trace := by
    unfold φ
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have he : M * (1 - M)^k = φ (D * (1 - D)^k) := by
    rw [map_mul, map_pow, map_sub, map_one, ← hd]
  rw [he, htr]
  have hs : 1 - D = diagonal (fun i => (1:ℂ) - h.eigenvalues i) := by
    unfold D
    rw [← diagonal_one, diagonal_sub]
  rw [hs]
  unfold D
  rw [diagonal_pow, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.pow_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma entropy_spectral (h : M.IsHermitian) (m : ℕ) :
    entropy m M = ∑ j, h.eigenvalues j *
      ∑ i ∈ range m, (1 - h.eigenvalues j)^(i+1)/((i:ℝ)+1) := by
  simp only [entropy, trace_powers h, Finset.sum_div]
  rw [sum_comm]
  simp only [Finset.mul_sum, mul_div_assoc]

/-- The natural entropy is bounded from below by the trace polynomial.
The error scales with the output dimension and needs no spectral gap. -/
theorem entropy_error (h : Density M) (m : ℕ) :
    0 ≤ vn M - entropy m M ∧
      vn M - entropy m M ≤ (Fintype.card I:ℝ) / ((m:ℝ)+1) := by
  let p := h.positive.isHermitian.eigenvalues
  have hp : ∑ i, p i = 1 := (total_eigs _).trans (by rw [h.total, Complex.one_re])
  have hi (i : I) : p i ≤ 1 :=
    (single_le_sum (f := p) (fun j _ => h.positive.eigenvalues_nonneg j)
      (mem_univ i)).trans_eq hp
  have he (i : I) := scalar_error m (h.positive.eigenvalues_nonneg i) (hi i)
  rw [vn_eq h.positive.isHermitian, QGapProjection.entropy, entropy_spectral h.positive.isHermitian,
    ← sum_neg_distrib, ← sum_sub_distrib]
  refine ⟨sum_nonneg (fun i _ => (he i).1), ?_⟩
  refine (sum_le_sum (fun i _ => (he i).2)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]

end MatrixError

#print axioms entropy_error
end QuantumCapacity.QCut
end
