import QGapCompilerBob
import QGapFeeSpectral
import QGapPerfectTensor

/-! The real symmetric signal matrices and the complex compiler use one
entropy. The algebraic extension of -x log |x| is used on arbitrary
Hermitian trace-one matrices in the tensor rule. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Spectral
variable {Z T : Type*} [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

lemma vn_reindex (M : Matrix Z Z ℂ) (N : Matrix T T ℂ)
    (hm : M.IsHermitian) (hn : N.IsHermitian) (e : T ≃ Z)
    (he : ∀ i j, M (e i) (e j) = N i j) : vn M = vn N := by
  have h : reindex e.symm e.symm M = N := by ext i j; exact he i j
  have hc := Matrix.charpoly_reindex e.symm M
  rw [h] at hc
  rw [QGapFee.vn_roots _ hm, QGapFee.vn_roots _ hn, hc]

lemma vn_embed (V : Matrix T Z ℂ) (hv : Vᴴ * V = 1) (A : Matrix Z Z ℂ)
    (ha : A.IsHermitian) : vn (V * A * Vᴴ) = vn A := by
  have hh : (V * A * Vᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ha.eq,
      Matrix.mul_assoc]
  have he := QGapFee.vn_swap (V*A) Vᴴ hh
    (by rw [← Matrix.mul_assoc, hv, Matrix.one_mul]; exact ha)
  rwa [← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul] at he

lemma vn_diag (p : Z → ℝ) : vn (ref p) = ∑ i, Real.negMulLog (p i) := by
  have h : (ref p).IsHermitian := ref_adj _
  rw [QGapFee.vn_roots _ h, QGapFee.entropyRoots, ref, charpoly_diagonal,
    Polynomial.roots_prod]
  · simp [Real.negMulLog_def, ← sum_neg_distrib]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

lemma vn_rect (V : Matrix T Z ℂ) (hv : Vᴴ * V = 1) (p : Z → ℝ) :
    vn (V * ref p * Vᴴ) = ∑ i, Real.negMulLog (p i) := by
  rw [vn_embed V hv _ (ref_adj p), vn_diag]

def asComplex (M : Matrix Z Z ℝ) : Matrix Z Z ℂ := M.map Complex.ofRealHom

omit [DecidableEq Z] [Fintype Z] in
lemma asComplex_apply (M : Matrix Z Z ℝ) (i j : Z) :
    asComplex M i j = (M i j : ℂ) := rfl

omit [DecidableEq Z] [Fintype Z] in
lemma asComplex_hermitian {M : Matrix Z Z ℝ} (hm : ∀ i j, M j i = M i j) :
    (asComplex M).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, asComplex_apply, asComplex_apply, Complex.star_def,
    Complex.conj_ofReal, hm]

lemma characteristic_vn (M : Matrix Z Z ℝ) (hm : ∀ i j, M j i = M i j)
    (d : Z → ℝ)
    (hd : ∀ y : ℝ, (M - y • (1 : Matrix Z Z ℝ)).det = ∏ j, (d j - y)) :
    vn (asComplex M) = ∑ i, Real.negMulLog (d i) := by
  have h : M.charpoly = (diagonal d).charpoly := by
    apply Polynomial.funext
    intro y
    have hs : scalar Z y = y • (1 : Matrix Z Z ℝ) := by
      ext i j
      simp [scalar, diagonal_apply, Matrix.one_apply, mul_ite]
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, hs, ← neg_sub M,
      ← neg_sub (diagonal d), det_neg, det_neg, hd, ← diagonal_one,
      ← diagonal_smul, diagonal_sub, Matrix.det_diagonal]
    simp
  have hc : (asComplex M).charpoly = (ref d).charpoly := by
    rw [asComplex, Matrix.charpoly_map, h, ← Matrix.charpoly_map, Matrix.diagonal_map
      (map_zero Complex.ofRealHom)]
    rfl
  rw [← vn_diag, QGapFee.vn_roots _ (asComplex_hermitian hm),
    QGapFee.vn_roots _ (ref_adj d), hc]

end Spectral

section Qubit
open QGap.Activity QGapSignals

lemma single_vn {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    bits (vn (asComplex (singleDensity t x))) = singleH t x := by
  let z := (x * Real.sqrt (t*(1-t)))^2
  let p : Fin 2 → ℝ := fun i => if i = 0 then hi (1-t) t z else lo (1-t) t z
  have hs (i j : Fin 2) : singleDensity t x j i = singleDensity t x i j := by
    simp only [singleDensity, Matrix.of_apply]
    ring
  have hd (y : ℝ) : (singleDensity t x - y • (1 : Qubit)).det = ∏ i, (p i - y) := by
    rw [single_characteristic ht.1 ht.2, Fin.prod_univ_two]
    simp [p,z]
  rw [characteristic_vn _ hs p hd, Fin.sum_univ_two]
  simp [p,z,bits,singleH,blockH]

/-- The exact field needed for MatrixEntropy.qubit. The proof also
works on the whole real-symmetric extension. -/
theorem qubit {I : Type} [Fintype I] [DecidableEq I] (B : Frame I) (t x : ℝ)
    (hb : iso B) (ht : t ∈ Set.Icc (0:ℝ) 1) (_hx : |x| ≤ 1)
    (_hp : Physical (embed B (singleDensity t x))) :
    bits (vn (complexify (embed B (singleDensity t x)))) = singleH t x := by
  let V : Matrix (Basis I) (Fin 2) ℂ := Matrix.of fun i a => (B i a : ℂ)
  have hv : Vᴴ * V = 1 := by
    ext i j
    unfold iso at hb
    simp only [V, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hb, Matrix.one_apply]
    split <;> simp
  have he : complexify (embed B (singleDensity t x)) =
      V * asComplex (singleDensity t x) * Vᴴ := by
    ext i j
    simp only [complexify, embed, Matrix.map_apply, Matrix.of_apply, asComplex_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, V, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
    rw [sum_comm]
  have hs (i j : Fin 2) : singleDensity t x j i = singleDensity t x i j := by
    simp only [singleDensity, Matrix.of_apply]
    ring
  rw [he, vn_embed V hv _ (asComplex_hermitian hs), single_vn ht x]

#print axioms qubit
end Qubit
end QGapCompiler
