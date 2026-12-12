import QuantumCapacity.Entropy.Basic

/-! Transfer the determinant identities of the real signal calculations to
the eigenvalue multisets of the complex density operators, with multiplicity. -/
noncomputable section
namespace QuantumCapacity.Entropy
open QIT QGapCompiler QGapSignals QGap.Activity Matrix
open scoped ComplexOrder MatrixOrder

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem spectral_entropy (M : Matrix A A ℝ) (s : A → ℝ)
    (hh : (M.map Complex.ofReal).IsHermitian)
    (hd : ∀ y : ℝ, (M - y • (1 : Matrix A A ℝ)).det = ∏ i, (s i - y)) :
    S (M.map Complex.ofReal) = (∑ i, Real.negMulLog (s i)) / Real.log 2 := by
  have hchar : M.charpoly = (diagonal s).charpoly := by
    apply Polynomial.funext
    intro y
    rw [eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
    have hdet : (M - y • (1 : Matrix A A ℝ)).det =
        (diagonal s - y • (1 : Matrix A A ℝ)).det := by
      rw [hd, smul_one_eq_diagonal, diagonal_sub, det_diagonal]
    rw [← neg_sub (M), ← neg_sub (diagonal s), det_neg, det_neg, hdet]
  let D := diagonal (fun i => (s i : ℂ))
  have hD : D.IsHermitian := isHermitian_diagonal_iff.mpr fun i => by
    simp [IsSelfAdjoint]
  have he : (M.map Complex.ofReal).charpoly = D.charpoly := by
    have hmap : (diagonal s).map Complex.ofRealHom = D := by
      ext i j
      by_cases h : i = j <;> simp [D,h]
    change (M.map Complex.ofRealHom).charpoly = _
    rw [charpoly_map, hchar, ← charpoly_map, hmap]
  have hev := (hh.eigenvalues_eq_eigenvalues_iff hD).mpr he
  have hm : Finset.univ.val.map hh.eigenvalues = Finset.univ.val.map s := by
    rw [hev]
    exact eigenvalueMultiset_diagonal_ofReal s hD
  rw [S, vn_eq hh, bits, QGapProjection.entropy, ← Finset.sum_neg_distrib]
  unfold Real.negMulLog
  simp only [neg_mul]
  have hsum := congrArg (fun L : Multiset ℝ => (L.map (fun x => -(x * Real.log x))).sum) hm
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun x => x / Real.log 2) hsum

variable {I : Type} [Fintype I] [DecidableEq I]

def frameIso (B : Frame I) (h : iso B) : ReferenceIsometry (Fin 2) (Basis I) where
  matrix := Matrix.of fun r i => (B r i : ℂ)
  isometry := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.one_apply]
    rw [h i j]
    split <;> simp

theorem frame_embed (B : Frame I) (h : iso B) (X : Qubit) :
    complexify (embed B X) =
      (frameIso B h).matrix * X.map Complex.ofReal * (frameIso B h).matrixᴴ := by
  ext i j
  simp only [complexify, embed, frameIso, Matrix.of_apply, Matrix.map_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_ofReal, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem single_entropy (B : Frame I) (t x : ℝ) (hb : iso B) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : Physical (embed B (singleDensity t x))) :
    S (complexify (embed B (singleDensity t x))) = singleH t x := by
  let V := frameIso B hb
  let Y := (singleDensity t x).map Complex.ofReal
  obtain ⟨ρ,hρ⟩ := physical_state hp
  have he : ρ.matrix = V.matrix * Y * V.matrixᴴ := hρ.trans (frame_embed B hb _)
  have hh : Y.IsHermitian := by
    have hY : V.matrixᴴ * ρ.matrix * V.matrix = Y := by
      rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, V.isometry, Matrix.one_mul,
        Matrix.mul_assoc, V.isometry, Matrix.mul_one]
    rw [← hY]
    exact (ρ.pos.conjTranspose_mul_mul_same V.matrix).isHermitian
  let z := (x * √(t*(1-t)))^2
  let s : Fin 2 → ℝ := ![hi (1-t) t z, lo (1-t) t z]
  have hd (y : ℝ) : (singleDensity t x - y • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      ∏ i, (s i - y) := by
    rw [single_characteristic ht.1 ht.2, Fin.prod_univ_two]
    rfl
  rw [← hρ, S_isometric V Y ρ he, spectral_entropy _ s hh hd, Fin.sum_univ_two]
  rfl

theorem pair_entropy {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (γ : ℝ) (hh : ((pairDensity t u γ).map Complex.ofReal).IsHermitian) :
    S ((pairDensity t u γ).map Complex.ofReal) = pairH t u γ := by
  let r := coherence t u γ ^ 2
  let s : Fin 2 × Fin 2 → ℝ := fun p =>
    !![hi ((1-t)*(1-u)) (t*u) r, lo ((1-t)*(1-u)) (t*u) r;
       hi ((1-t)*u) (t*(1-u)) r, lo ((1-t)*u) (t*(1-u)) r] p.1 p.2
  have hd (y : ℝ) : (pairDensity t u γ - y • 1).det = ∏ i, (s i - y) := by
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two]
    exact pair_characteristic ht.1 ht.2 hu.1 hu.2 _ _
  rw [spectral_entropy _ s hh hd]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

end QuantumCapacity.Entropy
end
