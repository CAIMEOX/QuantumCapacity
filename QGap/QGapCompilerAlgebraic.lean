import QGapCompilerTensor

/-! An explicit square Gram factor over the algebraic numbers.
A zero pivot is handled by total inversion, and no rank assumption or
choice of an eigenbasis is needed. Any enumeration of the coordinates
can be used in the finite recursion. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Cholesky
variable {B : Type*} [Fintype B] [DecidableEq B]

def algebraic {S T : Type*} (M : Matrix S T ℂ) := ∀ i j, IsAlgebraic ℚ (M i j)

def residual (M : Matrix B B ℂ) (k : B) : Matrix B B ℂ :=
  Matrix.of fun i j => M i j - M i k * (M k k)⁻¹ * M k j

def pivot (M : Matrix B B ℂ) (k : B) (i : B) :=
  M i k * (Real.sqrt (M k k).re : ℂ)⁻¹

def factor : List B → Matrix B B ℂ → Matrix B B ℂ
  | [], _ => 0
  | k :: ks, M => Matrix.of fun i j =>
      if j = k then pivot M k i else factor ks (residual M k) i j

omit [Fintype B] [DecidableEq B] in
lemma root_diag {M : Matrix B B ℂ} (hm : M.PosSemidef) (k : B) :
    (Real.sqrt (M k k).re : ℂ)^2 = M k k := by
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (hm.diag_nonneg (i := k))
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr]
  exact Complex.ext rfl hi

omit [Fintype B] [DecidableEq B] in
lemma pivot_add {M : Matrix B B ℂ} (hm : M.PosSemidef) (k i j : B) :
    pivot M k i * star (pivot M k j) + residual M k i j = M i j := by
  have hs : star (Real.sqrt (M k k).re : ℂ) = (Real.sqrt (M k k).re : ℂ) :=
    Complex.conj_ofReal _
  rw [pivot, pivot, star_mul, star_inv₀, hs, hm.isHermitian.apply]
  have ht : M i k * (Real.sqrt (M k k).re : ℂ)⁻¹ *
      ((Real.sqrt (M k k).re : ℂ)⁻¹ * M k j) = M i k * (M k k)⁻¹ * M k j := by
    rw [← mul_assoc, mul_assoc (M i k), ← sq, inv_pow, root_diag hm]
  rw [ht, residual, Matrix.of_apply, add_sub_cancel]

lemma residual_zero {M : Matrix B B ℂ} (hm : M.PosSemidef) (k i : B) :
    residual M k i k = 0 := by
  by_cases h : M k k = 0
  · have hc : star (Pi.single k (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single k 1) = 0 := by
      rw [← Pi.single_star, star_one, single_dotProduct, mulVec_single_one, one_mul]
      exact h
    have hz := hm.dotProduct_mulVec_zero_iff.mp hc
    rw [mulVec_single_one] at hz
    have he : M i k = 0 := congrFun hz i
    simp [residual, he]
  · rw [residual, Matrix.of_apply, mul_assoc, inv_mul_cancel₀ h, mul_one, sub_self]

lemma residual_pos {M : Matrix B B ℂ} (hm : M.PosSemidef) (k : B) :
    (residual M k).PosSemidef := by
  let D : Matrix B B ℂ := Matrix.of fun i j => if j = k then M i k * (M k k)⁻¹ else 0
  have he : (1 - D) * M = residual M k := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    ext i j
    simp only [D, residual, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hz : residual M k * Dᴴ = 0 := by
    ext i j
    simp [D, Matrix.mul_apply, apply_ite star, mul_ite, residual_zero hm]
  have h := hm.mul_mul_conjTranspose_same (1 - D)
  rw [he, conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.mul_one,
    hz, sub_zero] at h
  exact h

omit [Fintype B] in
lemma factor_zero (ks : List B) (M : Matrix B B ℂ) (i j : B) (hj : j ∉ ks) :
    factor ks M i j = 0 := by
  induction ks generalizing M with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.mem_cons, not_or] at hj
    rw [factor, Matrix.of_apply, ite_eq_right hj.1, ih _ hj.2]

lemma factor_gram (ks : List B) (hk : ks.Nodup) (M : Matrix B B ℂ) (hm : M.PosSemidef)
    (hs : ∀ i j, j ∉ ks → M i j = 0) :
    factor ks M * (factor ks M)ᴴ = M := by
  induction ks generalizing M with
  | nil =>
    have he : M = 0 := by ext i j; exact hs i j (by simp)
    rw [he, factor, Matrix.zero_mul]
  | cons k ks ih =>
    obtain ⟨hn,hk⟩ := List.nodup_cons.mp hk
    have hres (i j : B) (hj : j ∉ ks) : residual M k i j = 0 := by
      by_cases h : j = k
      · subst j
        exact residual_zero hm _ _
      have hn' : j ∉ k :: ks := by simp [h,hj]
      rw [residual, Matrix.of_apply, hs i j hn', hs k j hn', mul_zero, sub_zero]
    let A := factor ks (residual M k)
    ext i j
    have ht (l : B) :
        factor (k :: ks) M i l * (factor (k :: ks) M)ᴴ l j =
          (if l = k then pivot M k i * star (pivot M k j) else 0) + A i l * Aᴴ l j := by
      by_cases h : l = k
      · subst l
        simp [A, factor, factor_zero _ _ _ _ hn]
      · simp [A, factor, h]
    rw [Matrix.mul_apply]
    simp only [ht, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [← Matrix.mul_apply]
    unfold A
    rw [ih hk _ (residual_pos hm k) hres, pivot_add hm]

lemma factor_algebraic (ks : List B) (M : Matrix B B ℂ) (hm : M.PosSemidef)
    (ha : algebraic M) : algebraic (factor ks M) := by
  induction ks generalizing M with
  | nil => exact fun _ _ => isAlgebraic_zero
  | cons k ks ih =>
    have hr : algebraic (residual M k) := fun i j =>
      (ha i j).sub (((ha i k).mul (ha k k).inv).mul (ha k j))
    intro i j
    rw [factor, Matrix.of_apply]
    split
    · refine (ha i k).mul (IsAlgebraic.inv ?_)
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [root_diag hm]
      exact ha k k
    · exact ih _ (residual_pos hm k) hr _ _

def rootFactor (M : Matrix B B ℂ) := factor univ.toList M

lemma rootFactor_gram {M : Matrix B B ℂ} (hm : M.PosSemidef) :
    rootFactor M * (rootFactor M)ᴴ = M :=
  factor_gram _ (Finset.nodup_toList _) M hm (by simp)

lemma rootFactor_alg {M : Matrix B B ℂ} (hm : M.PosSemidef) (ha : algebraic M) :
    algebraic (rootFactor M) :=
  factor_algebraic _ M hm ha

end Cholesky

section Entries
lemma alg_sum {T : Type*} [Fintype T] {f : T → ℂ} (h : ∀ i, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i, f i) :=
  isAlgebraic_iff_isIntegral.mpr (IsIntegral.sum f fun i _ =>
    isAlgebraic_iff_isIntegral.mp (h i))

lemma alg_conj {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (conj x) := by
  let g : ℂ →ₐ[ℚ] ℂ := { starRingEnd ℂ with commutes' := fun q => by simp }
  exact IsAlgebraic.algHom g hx

lemma alg_std {d : ℕ} [NeZero d] (x : ZMod d) : IsAlgebraic ℚ (ZMod.stdAddChar x) := by
  apply IsAlgebraic.of_pow (n := d) (NeZero.pos _)
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

lemma alg_invroot (m : ℕ) :
    IsAlgebraic ℚ (Real.sqrt (m : ℝ)⁻¹ : ℂ) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv, Complex.ofReal_natCast]
  exact (isAlgebraic_natCast _).inv

lemma alg_weyl {d : ℕ} [NeZero d] (a : Key d) (i j : ZMod d) :
    IsAlgebraic ℚ (weyl a i j) := by
  rw [weyl, Matrix.of_apply]
  split
  · exact alg_std _
  · exact isAlgebraic_zero

lemma alg_site {X B E A : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (c : X → A) {U : X → Matrix B B ℂ} {V : X → Matrix E E ℂ}
    (hu : ∀ x, algebraic (U x)) (hv : ∀ x, algebraic (V x)) (x : X) :
    algebraic (site c U V x) := by
  intro i t
  rw [site, Matrix.of_apply]
  refine ((hv _ _ _).mul (hu _ _ _)).mul ?_
  rw [bell, Matrix.of_apply]
  split
  · exact alg_invroot _
  · exact isAlgebraic_zero

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 2048

variable {X B E H K Y J : Type*} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    [DecidableEq Y] [Fintype J] [DecidableEq J] {d : ℕ} [NeZero d]

theorem alg_cell (f : H × K ≃ Y × J) {psi : X → Matrix E (B × H) ℂ}
    (hp : ∀ a, algebraic (psi a))
    (r : Table X d) (o : QGapDesign.Outcome (H × K) J)
    (e : E) (b : B) (z : ZMod d) (y : Y) (x : Letter X K d) :
    IsAlgebraic ℚ (cell QGapDesign.weight (QGapDesign.rows f)
      (Fintype.card J) psi r o e b z y x) := by
  unfold cell branch channelU
  refine IsAlgebraic.mul (alg_invroot _) (IsAlgebraic.mul ?_ ((alg_std _).mul (alg_weyl _ _ _)))
  unfold filtered
  exact alg_sum fun h => (QGapDesign.algebraic_dilation _ (QGapDesign.rows_algebraic f)
    _ _ _ _).mul (hp _ _ _)

end Entries

#print axioms alg_cell
#print axioms factor_algebraic
#print axioms factor_gram
end QGapCompiler
