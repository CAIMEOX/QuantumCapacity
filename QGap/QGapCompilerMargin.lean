import QGapCompilerRound

/-! Spectral error control and strict positivity for the corrected
rational Choi matrix. No eigenvalue gap of the original is required. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler.Rational

section Norms
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {M : Square Z}

lemma hs_spectral (h : M.IsHermitian) :
    hs M = ∑ i, (h.eigenvalues i)^2 := by
  let U : Square Z := h.eigenvectorUnitary
  have hp : Uᴴ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hs : M = U * ref h.eigenvalues * Uᴴ := h.spectral_theorem
  have ht : M * M = U * (ref h.eigenvalues * ref h.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hp, Matrix.one_mul]
  rw [← hs_trace_re, h.eq, ht, trace_mul_cycle, hp, Matrix.one_mul, ref,
    diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, sq]

omit [DecidableEq Z] in
lemma hs_bound {t : ℝ} (_ht : 0 ≤ t) (h : ∀ i j, ‖M i j‖ ≤ t) :
    hs M ≤ ((Fintype.card Z:ℝ)*t)^2 := by
  have hh : hs M ≤ ∑ _ : Z, ∑ _ : Z, t^2 := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) _
  refine hh.trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

lemma eigen_bound (h : M.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ i j, ‖M i j‖ ≤ t) (i : Z) :
    |h.eigenvalues i| ≤ (Fintype.card Z:ℝ) * t := by
  have hi : h.eigenvalues i ^ 2 ≤ hs M := by
    rw [hs_spectral h]
    exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
  have hh := hi.trans (hs_bound ht he)
  exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (by positivity))

lemma trace_bound (h : M.IsHermitian) {t : ℝ} (ht : 0 ≤ t)
    (he : ∀ i j, ‖M i j‖ ≤ t) :
    ∑ i, |h.eigenvalues i| ≤ (Fintype.card Z:ℝ)^2 * t := by
  refine (sum_le_sum (fun i _ => eigen_bound h ht he i)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

lemma margin (h : M.IsHermitian) {t z : ℝ} (ht : 0 ≤ t)
    (he : ∀ i j, ‖M i j‖ ≤ t) (hz : (Fintype.card Z:ℝ) * t < z) :
    (M + (z:ℂ) • (1:Square Z)).PosDef := by
  let U : Square Z := h.eigenvectorUnitary
  have hp : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hu : IsUnit U := Unitary.isUnit_coe (U := h.eigenvectorUnitary)
  have hs : M = U * ref h.eigenvalues * Uᴴ := h.spectral_theorem
  have heq : M + (z:ℂ) • (1:Square Z) =
      U * ref (fun i => h.eigenvalues i + z) * Uᴴ := by
    have hd : ref (fun i => h.eigenvalues i + z) = ref h.eigenvalues + (z:ℂ) • (1:Square Z) := by
      ext i j
      by_cases hij : i = j <;> simp [ref, hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hp, ← hs]
  rw [heq]
  apply hu.posDef_star_right_conjugate_iff.mpr
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  refine Complex.pos_iff.mpr ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  linarith only [(abs_le.mp (eigen_bound h ht he i)).1,hz]

lemma entry_bound (hm : M.PosSemidef) (i j : Z) : ‖M i j‖ ≤ M.trace.re := by
  obtain ⟨G,hg⟩ := QGapFee.factor M hm
  rw [hg, hs_trace_re, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  let s := fun i => ∑ k, ‖G i k‖^2
  have h (t : Z) : s t ≤ hs G :=
    single_le_sum (f := s) (fun t _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ _)
  have hh : ∑ k, ‖G i k * Gᴴ k j‖ ≤ (s i + s j)/2 := by
    unfold s
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
    nlinarith [sq_nonneg (‖G i k‖ - ‖G j k‖)]
  exact hh.trans (by linarith only [h i,h j])

end Norms
#print axioms margin
#print axioms trace_bound
end QGapCompiler.Rational
