import QGapCompilerEntropy

/-! An upper bound for measured conditional entropy and spectral lemmas.
No entropy inequalities are assumed. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Diagonal
variable {Z O : Type*} [Fintype Z] [DecidableEq Z]

lemma vn_form (U : Matrix Z Z ℂ) (s : Z → ℝ) (hu : Uᴴ * U = 1)
    (hs : ∀ i, 0 ≤ s i) : vn (U * ref s * Uᴴ) = entropy s := by
  have h : (ref s).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => Complex.nonneg_iff.mpr ⟨hs i,rfl⟩)
  have ht := (h.mul_mul_conjTranspose_same U).isHermitian
  have eq : (U * ref s * Uᴴ).charpoly.roots =
      Multiset.map (fun i => (s i : ℂ)) (univ : Finset Z).val := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, ref,
      Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [ht.roots_charpoly_eq_eigenvalues] at eq
  have e := congrArg (fun l : Multiset ℂ => (l.map (fun z => z.re * Real.log z.re)).sum) eq
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at e
  rw [vn_eq ht]
  exact congrArg Neg.neg e

variable {G : O → Z → Z → ℂ} {s : O → Z → ℝ} {U : O → Z → Z → ℂ}

lemma block_unitary (hb : Blocks G s U) (o : O) :
    (Matrix.of (U o))ᴴ * Matrix.of (U o) = 1 := by
  ext a b
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply] using hb.orth o a b

lemma block_vn (hb : Blocks G s U) (o : O) :
    vn (Matrix.of (G o)) = entropy (s o) := by
  have he : Matrix.of (G o) = Matrix.of (U o) * ref (s o) * (Matrix.of (U o))ᴴ := by
    ext i j
    rw [Matrix.of_apply, hb.decomp, Matrix.mul_apply]
    exact sum_congr rfl fun a _ => by
      rw [ref, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
        Matrix.of_apply, Matrix.of_apply, mul_comm (U o i a)]
  rw [he]
  exact vn_form _ _ (block_unitary hb o) (hb.nonneg o)

lemma block_row (hb : Blocks G s U) (o : O) (x : Z) :
    ∑ a, Complex.normSq (U o x a) = 1 := by
  have he := mul_eq_one_comm.mp (block_unitary hb o)
  have eq := congrArg (fun N : Matrix Z Z ℂ => N x x) he
  apply Complex.ofReal_inj.mp
  simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply, ite_true, Complex.ofReal_sum, Complex.ofReal_one, ← Complex.mul_conj] using eq
end Diagonal

section Upper
variable {O Z R : Type*} [Fintype O] [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
  {G : O → Z → Z → ℂ} {s : O → Z → ℝ} {U : O → Z → Z → ℂ}
  {w : O → ℝ} {π : Z → R} {p : R → ℝ}

/-- The retained dimension is the sum of the lifted reference weights.
This allows either projection to the measured system or no projection. -/
theorem conditional_upper (hb : Blocks G s U) (hm : Marginal w G π p)
    (hw : ∀ o, 0 ≤ w o) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    {D : ℝ} (hd : 0 < D) (hd' : ∑ x, p (π x) = D) :
    condEntropy w s ≤ entropy p + Real.log D := by
  let t := fun o => ∑ a, s o a
  let alt := fun q : O × Z × Z =>
    (w q.1 * t q.1 / D) * (p (π q.2.2) * Complex.normSq (U q.1 q.2.2 q.2.1))
  have hn (o : O) : 0 ≤ t o := sum_nonneg fun _ _ => hb.nonneg o _
  have hw' : ∑ o, w o * t o = 1 := by
    simpa only [t, mul_one, hb.total hm ht] using (hb.forget w (fun _ _ => 1)).symm
  have htot : ∑ q, alt q = 1 := by
    simp only [alt, Fintype.sum_prod_type]
    refine Eq.trans ?_ hw'
    refine sum_congr rfl fun o _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, block_row hb, mul_one, hd', div_mul_cancel₀ _ hd.ne']
  have point (q : O × Z × Z) :
      atom w s U q * (Real.log (p (π q.2.2)) - Real.log D -
        Real.log (s q.1 q.2.1 / t q.1)) ≤ alt q - atom w s U q := by
    by_cases hq : atom w s U q = 0
    · rw [hq, zero_mul, sub_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (hw _) (hn _)) hd.le)
        (mul_nonneg (hp _) (Complex.normSq_nonneg _))
    obtain ⟨ha,hb'⟩ := hb.support hm hw q hq
    have ht' : 0 < t q.1 := ha.trans_le (single_le_sum (f := s q.1)
      (fun _ _ => hb.nonneg _ _) (mem_univ _))
    have hu := Real.log_le_sub_one_of_pos (div_pos (div_pos hb' hd) (div_pos ha ht'))
    rw [Real.log_div (by positivity) (by positivity), Real.log_div hb'.ne' hd.ne'] at hu
    refine (mul_le_mul_of_nonneg_left hu (hb.atom_nonneg hw q)).trans_eq ?_
    rw [mul_sub, mul_one]
    congr 1
    unfold atom alt
    field_simp
  have hq := sum_le_sum (s := univ) fun q _ => point q
  have hpush := hb.push hm (fun i => Real.log (p i))
  have hforget := hb.forget w (fun o a => Real.log (s o a / t o))
  have he : ∑ q, atom w s U q * Real.log (s q.1 q.2.1 / t q.1) = -condEntropy w s := by
    rw [hforget, condEntropy, ← sum_neg_distrib]
    refine sum_congr rfl fun o _ => ?_
    by_cases ht' : t o = 0
    · simp [t] at ht'
      simp [ht', t]
    rw [entropy, mul_neg, neg_neg, mul_assoc]
    change _ = w o * (t o * ∑ a, s o a / t o * Real.log (s o a / t o))
    simp only [mul_sum, ← mul_assoc, mul_div_cancel₀ _ ht']
  simp only [mul_sub, sum_sub_distrib, htot, he, hpush, ← sum_mul, hb.total hm ht,
    one_mul] at hq
  unfold entropy
  linarith

/-- Concavity of von Neumann entropy for uniform finite ensembles. -/
theorem vn_uniform (A : O → Matrix Z Z ℂ) (ha : ∀ o, (A o).PosSemidef)
    (ht : ∀ o, (A o).trace = 1) (M : Matrix Z Z ℂ) (hm : M.PosSemidef)
    (hm' : M.trace = 1) (he : ∀ i j, cav (fun o => A o i j) = M i j) :
    avg (fun o => vn (A o)) ≤ vn M := by
  let h := hm.isHermitian
  let V : Matrix Z Z ℂ := h.eigenvectorUnitary
  have hb := rotated_blocks A ha V (Unitary.coe_mul_star_self _)
  have hr := rotated_marginal A uniform M (matrix_average A M he) h
  have hn : ∑ i, h.eigenvalues i = 1 := by rw [total_eigs, hm', Complex.one_re]
  have hu := conditional_upper hb hr uniform_nonneg hm.eigenvalues_nonneg hn zero_lt_one hn
  rw [cond_vn A ha ht, Real.log_one, add_zero] at hu
  rw [vn_eq h]
  exact hu

#print axioms block_vn
#print axioms conditional_upper
#print axioms vn_uniform
end Upper
section Mixed
variable {B Z : Type*} [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]

def whiteState (Z : Type*) [Fintype Z] [DecidableEq Z] : Matrix Z Z ℂ :=
  ref (fun _ => (Fintype.card Z : ℝ)⁻¹)

lemma white_apply (i j : Z) :
    whiteState Z i j = if i = j then (Fintype.card Z : ℂ)⁻¹ else 0 := by
  simp only [whiteState, ref, Matrix.diagonal_apply, Complex.ofReal_inv, Complex.ofReal_natCast]

lemma white_trace (Z : Type*) [Fintype Z] [DecidableEq Z] [Nonempty Z] :
    (whiteState Z).trace = 1 := by
  simp only [whiteState, ref, trace_diagonal, sum_const, card_univ, nsmul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')

lemma white_pos (Z : Type*) [Fintype Z] [DecidableEq Z] :
    (whiteState Z).PosSemidef :=
  posSemidef_diagonal_iff.mpr (fun _ => Complex.nonneg_iff.mpr ⟨by
    rw [Complex.ofReal_re]; positivity,rfl⟩)

lemma tensor_white [Nonempty Z] (A : Matrix B B ℂ)
    (ha : A.PosSemidef) (ht : A.trace = 1) :
    vn (A ⊗ₖ whiteState Z) = vn A + Real.log (Fintype.card Z) := by
  let p := ha.isHermitian.eigenvalues
  let U : Matrix B B ℂ := ha.isHermitian.eigenvectorUnitary
  let V := U ⊗ₖ (1 : Matrix Z Z ℂ)
  let D := (Fintype.card Z : ℝ)
  have hD : 0 < D := by unfold D; positivity
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hV : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one]
  have ht' : ∑ i, p i = 1 := by unfold p; rw [total_eigs, ht, Complex.one_re]
  have he : A ⊗ₖ whiteState Z =
      V * ref (fun i => p i.1 * D⁻¹) * Vᴴ := by
    have hd : ref (fun i : B × Z => p i.1 * D⁻¹) = ref p ⊗ₖ whiteState Z := by
      simp only [ref, whiteState, D, diagonal_kronecker_diagonal, Complex.ofReal_mul]
    rw [hd]
    unfold V
    rw [← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun M => M ⊗ₖ whiteState Z) ha.isHermitian.spectral_theorem
  rw [he, vn_form V _ hV (fun i => mul_nonneg (ha.eigenvalues_nonneg i.1) (by positivity)),
    vn_eq ha.isHermitian]
  have point (i : B) :
      ∑ _ : Z, (p i * D⁻¹) * Real.log (p i * D⁻¹) =
        p i * Real.log (p i) - p i * Real.log D := by
    by_cases h : p i = 0
    · simp [h]
    rw [sum_const, card_univ, nsmul_eq_mul, Real.log_mul h (by positivity), Real.log_inv]
    change D * _ = _
    field_simp
    ring
  rw [entropy, Fintype.sum_prod_type]
  change -(∑ i, ∑ _ : Z, p i * D⁻¹ * Real.log (p i * D⁻¹)) = entropy p + Real.log D
  simp only [point]
  rw [sum_sub_distrib, ← sum_mul, ht', one_mul, entropy]
  change -((∑ i, p i * Real.log (p i)) - Real.log D) = -(∑ i, p i * Real.log (p i)) + Real.log D
  ring

#print axioms tensor_white
end Mixed
end QGapCompiler
