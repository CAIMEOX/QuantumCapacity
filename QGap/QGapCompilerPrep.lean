import QGapCompilerHonest

/-! Preparation of two specified signal families. The purification
space and the two halves of the Bell label are fixed at one use. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Word
variable {N X S T : Type*} [Fintype N] [DecidableEq N] [Fintype S] [Fintype T]

def product (V : X → Matrix S T ℂ) (a : N → X) :
    Matrix (N → S) (N → T) ℂ := Matrix.of fun i j => ∏ n, V (a n) (i n) (j n)

omit [Fintype S] in
lemma product_gram (V : X → Matrix S T ℂ) (a b : N → X) (i j : N → S) :
    (product V a * (product V b)ᴴ) i j =
      ∏ n, (V (a n) * (V (b n))ᴴ) (i n) (j n) := by
  simp only [product, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_prod, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

omit [Fintype S] in
lemma product_diag (V : X → Matrix S T ℂ) (a : N → X) :
    product V a * (product V a)ᴴ = product (fun x => V x * (V x)ᴴ) a := by
  ext i j
  exact product_gram _ _ _ _ _

lemma product_trace (V : X → Matrix S T ℂ) (a b : N → X) :
    (product V a * (product V b)ᴴ).trace =
      ∏ n, (V (a n) * (V (b n))ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, product_gram]
  rw [Fintype.prod_sum]

def Normalized (V : X → Matrix S T ℂ) := ∀ x, (V x * (V x)ᴴ).trace = 1

lemma product_normalized {V : X → Matrix S T ℂ} (h : Normalized V) (a : N → X) :
    (product V a * (product V a)ᴴ).trace = 1 := by
  unfold Normalized at h
  simp only [product_trace, h, prod_const_one]

end Word

section Bells
variable {N X A : Type*} [Fintype N] [DecidableEq N] [DecidableEq X]
    [Fintype A] [DecidableEq A] [AddCommGroup A]

/-- Shift Bell label, with the same marginal on both sides. -/
def bell (c : X → A) (x : X) : Matrix A A ℂ :=
  Matrix.of fun i j => if i + j = c x then (Real.sqrt (Fintype.card A : ℝ)⁻¹ : ℂ) else 0

omit [DecidableEq X] in
lemma bell_symm (c : X → A) (x : X) (i j : A) : bell c x i j = bell c x j i := by
  simp [bell, add_comm]

omit [DecidableEq X] in
lemma bell_gram (c : X → A) (x : X) : bell c x * (bell c x)ᴴ = whiteState A := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (c x - i)]
  · rw [white_apply]
    by_cases h : i = j
    · subst j
      simp only [bell, Matrix.of_apply, Matrix.conjTranspose_apply, add_sub_cancel,
        ite_true, Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)), Complex.ofReal_inv,
        Complex.ofReal_natCast]
    · have hn : j + (c x - i) ≠ c x := by
        intro e
        exact h (add_right_cancel (show i + (c x - i) = j + (c x - i) by
          rw [e, add_sub_cancel]))
      simp [bell, hn, h]
  · intro j _ hj
    have he : i + j ≠ c x := by intro e; exact hj (eq_sub_of_add_eq' e)
    simp [bell, he]
  · simp

lemma bell_orth (c : X → A) (hc : Function.Injective c) (x y : X) :
    (bell c x * (bell c y)ᴴ).trace = if x = y then 1 else 0 := by
  by_cases he : x = y
  · subst y
    rw [bell_gram, white_trace, ite_eq_left rfl]
  rw [ite_eq_right he, Matrix.trace]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases h : i + j = c x
  · simp [bell, h, hc.ne he]
  · simp [bell, h]

lemma bells_orth (c : X → A) (hc : Function.Injective c) (a b : N → X) :
    (product (bell c) a * (product (bell c) b)ᴴ).trace =
      if a = b then 1 else 0 := by
  simp only [product_trace, bell_orth c hc, prod_ite_zero,
    mem_univ, forall_const, prod_const_one, ← funext_iff]

omit [DecidableEq X] in
lemma bells_gram (c : X → A) (a : N → X) :
    product (bell c) a * (product (bell c) a)ᴴ = whiteState (N → A) := by
  ext i j
  simp only [product_gram, bell_gram, white_apply, prod_ite_zero, mem_univ, forall_const,
    ← funext_iff, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]

omit [DecidableEq X] [DecidableEq N] in
lemma bells_symm (c : X → A) (a : N → X) (i j : N → A) :
    product (bell c) a i j = product (bell c) a j i := by
  exact prod_congr rfl fun _ _ => bell_symm _ _ _ _

end Bells

section Prepare
variable {N X A B E H : Type*} [Fintype N] [DecidableEq N] [DecidableEq X]
    [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [Fintype E] [Fintype H]

/-- The first factor is the system that will be retained. The other
signal and both purifying registers are grouped into the column. -/
def oriented (c : X → A) (V : X → Matrix E E ℂ) (W : X → Matrix B B ℂ)
    (f : (N → H) ≃ (N → E) × (N → B)) :
    Prep N X ((N → B) × (N → A)) ((N → E) × (N → A)) H :=
  fun a => Matrix.of fun i t => product V a i.1 (f t.2).1 *
    product W a t.1.1 (f t.2).2 * product (bell c) a i.2 t.1.2

omit [DecidableEq X] in
lemma oriented_gram (c : X → A) (V : X → Matrix E E ℂ) (W : X → Matrix B B ℂ)
    (f : (N → H) ≃ (N → E) × (N → B)) (a b : N → X) :
    oriented c V W f a * (oriented c V W f b)ᴴ =
      (product W a * (product W b)ᴴ).trace •
        ((product V a * (product V b)ᴴ) ⊗ₖ (product (bell c) a * (product (bell c) b)ᴴ)) := by
  ext ⟨i,z⟩ ⟨j,y⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.kronecker_apply, Matrix.conjTranspose_apply, oriented, Matrix.of_apply,
    Fintype.sum_prod_type, star_mul]
  conv_lhs =>
    enter [2,x,2,k]
    rw [← Equiv.sum_comp f.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  conv_lhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

abbrev SignalPrep (N X A B E : Type*) :=
  Prep N X ((N → B) × (N → A)) ((N → E) × (N → A)) (E × B)

def signals (N : Type*) [Fintype N] (c : X → A) (U : X → Matrix B B ℂ)
    (V : X → Matrix E E ℂ) : SignalPrep N X A B E :=
  oriented c V U (packHK N E B).symm

omit [Fintype B] [Fintype E] [DecidableEq X] [DecidableEq N] in
lemma signals_left (c : X → A) (U : X → Matrix B B ℂ) (V : X → Matrix E E ℂ) :
    left (signals N c U V) =
      oriented c U V ((packHK N E B).symm.trans (Equiv.prodComm _ _)) := by
  funext a
  ext i j
  simp only [left, signals, oriented, Matrix.of_apply, Equiv.trans_apply,
    Equiv.prodComm_apply]
  rw [bells_symm c a j.1.2 i.2, mul_comm (product V a _ _)]
  rfl

theorem signals_orth (c : X → A) (hc : Function.Injective c) {U : X → Matrix B B ℂ}
    {V : X → Matrix E E ℂ} (hu : Normalized U) (hv : Normalized V)
    (a b : N → X) :
    (signals N c U V a * (signals N c U V b)ᴴ).trace = if a = b then 1 else 0 := by
  rw [signals, oriented_gram, Matrix.trace_smul, trace_kronecker, bells_orth c hc, smul_eq_mul]
  by_cases h : a = b
  · subst b
    rw [product_normalized hu, product_normalized hv, ite_eq_left rfl, mul_one, mul_one]
  · rw [ite_eq_right h, mul_zero, mul_zero]

omit [DecidableEq X] in
lemma oriented_diag (c : X → A) (V : X → Matrix E E ℂ) {W : X → Matrix B B ℂ}
    (hw : Normalized W) (f : (N → H) ≃ (N → E) × (N → B)) (a : N → X) :
    oriented c V W f a * (oriented c V W f a)ᴴ =
      product (fun x => V x * (V x)ᴴ) a ⊗ₖ whiteState (N → A) := by
  rw [oriented_gram, product_normalized hw, one_smul, product_diag, bells_gram]

end Prepare

section Score
variable {N X A B E H : Type*} [Fintype N] [DecidableEq N] [Fintype X]
    [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype H]

/-- The mixture from equation (2), with no Bell register. -/
def mixture (p : (N → X) → ℝ) (xi : X → Matrix B B ℂ) :=
  ∑ a, (p a : ℂ) • product xi a

def ideal (p : (N → X) → ℝ) (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) :=
  vn (mixture p xi) - vn (mixture p zeta)

omit [DecidableEq B] in
lemma mixture_pos {p : (N → X) → ℝ} (hp : ∀ a, 0 ≤ p a)
    (U : X → Matrix B B ℂ) :
    (mixture p (fun x => U x * (U x)ᴴ)).PosSemidef := by
  unfold mixture
  simp_rw [← product_diag]
  exact posSemidef_sum _ fun a _ =>
    (posSemidef_self_mul_conjTranspose _).smul (Complex.nonneg_iff.mpr ⟨hp a,rfl⟩)

omit [DecidableEq B] in
lemma mixture_trace {p : (N → X) → ℝ} (hp : ∑ a, p a = 1)
    {U : X → Matrix B B ℂ} (hu : Normalized U) :
    (mixture p (fun x => U x * (U x)ᴴ)).trace = 1 := by
  simp only [mixture, ← product_diag, Matrix.trace_sum, Matrix.trace_smul,
    product_normalized hu, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hp, Complex.ofReal_one]

omit [DecidableEq E] in
lemma oriented_vn (c : X → A) {V : X → Matrix B B ℂ} {W : X → Matrix E E ℂ}
    (hv : Normalized V) (hw : Normalized W) (f : (N → H) ≃ (N → B) × (N → E))
    {p : (N → X) → ℝ} (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1) :
    vn (∑ a, (p a : ℂ) • (oriented c V W f a * (oriented c V W f a)ᴴ)) =
      vn (mixture p (fun x => V x * (V x)ᴴ)) + Real.log (Fintype.card (N → A)) := by
  rw [← tensor_white _ (mixture_pos hp V) (mixture_trace hp' hv)]
  congr 1
  ext ⟨i,z⟩ ⟨j,y⟩
  simp only [oriented_diag c V hw, mixture, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, smul_eq_mul, sum_mul, mul_assoc]

/-- The two label offsets cancel exactly even for correlated input
strings, in the same von Neumann entropy used by q39 and q40. -/
theorem score_signals (c : X → A) {U : X → Matrix B B ℂ} {V : X → Matrix E E ℂ}
    (hu : Normalized U) (hv : Normalized V)
    {p : (N → X) → ℝ} (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1) :
    score (signals N c U V) p = ideal p (fun x => U x * (U x)ᴴ) (fun x => V x * (V x)ᴴ) := by
  rw [score, signals_left, oriented_vn c hu hv _ hp hp', signals,
    oriented_vn c hv hu _ hp hp', ideal, add_sub_add_right_eq_sub]

#print axioms signals_orth
#print axioms score_signals
end Score
end QGapCompiler
