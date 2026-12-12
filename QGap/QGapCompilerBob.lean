import QGapCompilerUpper

/-! The same controlled tables and the same purified input on both sides.
E denotes the whole block environment, B the original Bob systems and
H the auxiliary purification. P also includes any unprocessed input K. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

section Twirl
variable {N X B T : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]
    [Fintype T] {d : ℕ} [NeZero d]

lemma applied_orth (a : N → X) (i j k l : N → ZMod d) :
    cav (fun r : N → X → Key d =>
      applied r a i j * star (applied r a k l)) =
      if i = k ∧ j = l then (Fintype.card (N → ZMod d) : ℂ)⁻¹ else 0 := by
  let L := fun r : N → X → Key d => fun x => r x (a x)
  have hL : Function.Surjective L := fun s => ⟨fun x _ => s x, rfl⟩
  let u := fun x (p : Key d) => weyl p (i x) (j x) * conj (weyl p (k x) (l x))
  have he : (fun r : N → X → Key d => applied r a i j * star (applied r a k l)) =
      fun r => ∏ x, u x (L r x) := by
    funext r
    simp [applied, QGapCollision.tensor, L, u, prod_mul_distrib]
  rw [he, cav_surj L (by intros; rfl) hL (fun r => ∏ x, u x (r x)), cav_prod u]
  simp only [u, weyl_orth, prod_ite_zero, mem_univ, forall_const, forall_and,
    ← funext_iff, prod_const, card_univ, Fintype.card_fun, ZMod.card, Nat.cast_pow, inv_pow]

lemma twirl (a : N → X) (A : Matrix (N → ZMod d) (N → ZMod d) ℂ)
    (i k : N → ZMod d) :
    cav (fun r : N → X → Key d => (applied r a * A * (applied r a)ᴴ) i k) =
      A.trace * whiteState _ i k := by
  have term (r : N → X → Key d) :
      (applied r a * A * (applied r a)ᴴ) i k =
        ∑ l, ∑ j, applied r a i j * star (applied r a k l) * A j l := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [term, cav_sum, cav_mul, applied_orth, white_apply]
  by_cases h : i = k
  · simp only [h, true_and, ite_true, ite_mul, zero_mul, sum_ite_eq', mem_univ, ← mul_sum,
      Matrix.trace, Matrix.diag_apply]
    rw [mul_comm]
  · simp [h]

def superpose (G : (N → X) → Matrix B T ℂ) (t : N × X → ZMod 4) :=
  ∑ a, ph t a • G a

omit [DecidableEq X] in
lemma sum_gram (G : (N → X) → Matrix B T ℂ) (t : N × X → ZMod 4) :
    superpose G t * (superpose G t)ᴴ =
      ∑ a, ∑ b, phaseWord t a b • (G a * (G b)ᴴ) := by
  have h (a b : N → X) : star (ph t b) * ph t a = phaseWord t a b := by
    rw [mul_comm]
    simp [ph, phaseWord, prod_mul_distrib]
  rw [superpose, conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]

lemma phase_gram (G : (N → X) → Matrix B T ℂ) (i j : B) :
    cav (fun t => (superpose G t * (superpose G t)ᴴ) i j) =
      ∑ a, (G a * (G a)ᴴ) i j := by
  simp only [sum_gram, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, cav_sum, cav_mul, phase_average, ite_mul, zero_mul, one_mul,
    sum_ite_eq, mem_univ, ite_true]

end Twirl

section Bob
variable {N X B E H P : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype P] [DecidableEq P] {d : ℕ} [NeZero d]

def left (psi : (N → X) → Matrix E (B × H) ℂ) (a : N → X) :
    Matrix B (E × H) ℂ := Matrix.of fun i j => psi a j.1 (i,j.2)

def bobAmp (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (r : Tables N X d) :=
  superpose (fun a => left psi a ⊗ₖ (applied r.1 a * F a)) r.2

def bob (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (r : Tables N X d) :=
  bobAmp psi F r * (bobAmp psi F r)ᴴ

def bRef (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) :=
  ∑ a, (hs (F a) : ℂ) • (left psi a * (left psi a)ᴴ)

omit [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] in
lemma amp_entry (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (r : Tables N X d)
    (a : N → X) (u : E) (z : N → ZMod d) (y : B × H) (p : P) :
    rotate (prepare psi F) r.1 a u (z,y,p) =
      psi a u y * (applied r.1 a * F a) z p := by
  rw [rotate, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.transpose_apply, prepare, Matrix.of_apply]
  simp only [mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, ite_true]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype E] [DecidableEq E] [DecidableEq X] in
/-- Equality of the amplitudes, including every reference and purification index. -/
lemma joint_amp (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (r : Tables N X d)
    (u : E) (b : B) (h : H) (z : N → ZMod d) (p : P) :
    bobAmp psi F r (b,z) ((u,h),p) =
      amplitude (prepare psi F) r.1 r.2 u (z,(b,h),p) := by
  simp only [bobAmp, superpose, amplitude, Matrix.sum_apply, Matrix.smul_apply, amp_entry,
    Matrix.kronecker_apply, left, Matrix.of_apply]

omit [DecidableEq E] [DecidableEq X] in
lemma same_trace (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (r : Tables N X d) :
    (bob psi F r).trace = (eve psi F r).trace := by
  simp only [bob, eve, environment, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, joint_amp]
  rw [sum_comm]
  conv_lhs => enter [2,z]; rw [sum_comm]
  rw [sum_comm]

omit [DecidableEq E] [DecidableEq H] [DecidableEq B] [DecidableEq P] [Fintype B] in
/-- Phase averaging is over the complete word table. The Weyl keys
depolarize every Z, even for cross-position entangled input. -/
theorem bob_mean (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ)
    (i j : B × (N → ZMod d)) :
    cav (fun r => bob psi F r i j) = (bRef psi F ⊗ₖ whiteState _) i j := by
  rcases i with ⟨b,z⟩
  rcases j with ⟨c,y⟩
  rw [cav_prod_type]
  simp only [bob, bobAmp, phase_gram, conjTranspose_kronecker,
    ← mul_kronecker_mul, Matrix.kronecker_apply, bRef, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, sum_mul, cav_sum, conjTranspose_mul]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [← Matrix.mul_assoc _ (F a)ᴴ, Matrix.mul_assoc _ (F a) (F a)ᴴ,
    mul_comm ((left psi a * (left psi a)ᴴ) b c)]
  rw [cav_mul, twirl, hs_trace]
  ring

omit [DecidableEq X] [DecidableEq E] [DecidableEq H] [DecidableEq B] [Fintype X] [DecidableEq N]
    [Fintype N] in
lemma left_orth (psi : (N → X) → Matrix E (B × H) ℂ) (a b : N → X) :
    (left psi a * (left psi b)ᴴ).trace = (psi a * (psi b)ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, left, Matrix.of_apply]
  rw [sum_comm]

omit [DecidableEq E] [DecidableEq B] [DecidableEq H] [DecidableEq P] [DecidableEq X] in
lemma bRef_pos (psi : (N → X) → Matrix E (B × H) ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) : (bRef psi F).PosSemidef :=
  posSemidef_sum _ fun a _ =>
    (posSemidef_self_mul_conjTranspose _).smul
      (Complex.nonneg_iff.mpr ⟨hs_nonneg (F a), rfl⟩)

omit [DecidableEq E] [DecidableEq B] [DecidableEq H] [DecidableEq P] in
lemma bRef_trace (psi : (N → X) → Matrix E (B × H) ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1) :
    (bRef psi F).trace = 1 := by
  simp [bRef, Matrix.trace_sum, Matrix.trace_smul, left_orth, hpsi, ← Complex.ofReal_sum, hf]

omit [DecidableEq E] in
/-- Equation (36), Bob side. -/
theorem q14_bob (psi : (N → X) → Matrix E (B × H) ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1) :
    avg (fun r => vn (bob psi F r)) ≤ vn (bRef psi F) + Fintype.card N * Real.log d := by
  have ha (r) : (bob psi F r).PosSemidef := posSemidef_self_mul_conjTranspose _
  have ht (r) : (bob psi F r).trace = 1 :=
    (same_trace psi F r).trans (prepared_trace psi hpsi F hf _ _)
  let M := bRef psi F ⊗ₖ whiteState (N → ZMod d)
  have hm : M.PosSemidef := by
    have eq : ∑ r, (uniform r : ℂ) • bob psi F r = M :=
      matrix_average _ _ (bob_mean psi F)
    rw [← eq]
    exact posSemidef_sum _ fun r _ =>
      (ha r).smul (Complex.nonneg_iff.mpr ⟨uniform_nonneg r, rfl⟩)
  have hbt := bRef_trace psi hpsi F hf
  have hm' : M.trace = 1 := by
    unfold M
    rw [trace_kronecker, hbt, white_trace, one_mul]
  refine (vn_uniform _ ha ht M hm hm' (bob_mean psi F)).trans_eq ?_
  unfold M
  rw [tensor_white _ (bRef_pos psi F) hbt, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

def bits (x : ℝ) := x / Real.log 2

lemma bits_mono : Monotone bits :=
  fun _ _ h => div_le_div_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

/-- Both inequalities of (36) in bits, using the same law hs (F a) and
the two marginals of joint_amp. No product form is imposed on F. -/
theorem q14_both [Nonempty E] (psi : (N → X) → Matrix E (B × H) ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1)
    (e : ℕ) (he : Fintype.card E = e ^ Fintype.card N) (he0 : 0 < (e : ℝ))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ a, 0 ≤ hs (F a)) ∧
    avg (fun r => bits (vn (bob psi F r))) ≤
      bits (vn (bRef psi F)) + Fintype.card N * bits (Real.log d) ∧
    bits (vn (∑ a, (hs (F a) : ℂ) • (psi a * (psi a)ᴴ))) -
       Fintype.card N * (s * bits (Real.log e) +
         bits (Real.log (1 + (Fintype.card X : ℝ)^2 * (d : ℝ)^(-s)))) ≤
       avg (fun r => bits (vn (eve psi F r))) := by
  have hB := bits_mono (q14_bob psi hpsi F hf)
  have hE := bits_mono (q14_eve psi hpsi F hf e he he0 s hs0 hs1)
  rw [prepared_marginal] at hE
  refine ⟨fun a => hs_nonneg _, ?_, ?_⟩
  · simp only [bits, avg, ← sum_div, div_div] at hB ⊢
    convert hB using 1 <;> ring
  · simp only [bits, avg, ← sum_div, div_div, penalty] at hE ⊢
    rw [sub_le_iff_le_add]
    apply sub_le_iff_le_add'.mp
    convert hE using 1 <;> ring

#print axioms joint_amp
#print axioms bob_mean
#print axioms q14_bob
#print axioms q14_both
end Bob
end QGapCompiler
