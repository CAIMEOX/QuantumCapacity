import QGapCompiler

/-! Explicit input for the lower bound. The letter distribution can have
any correlations or zero probabilities. The two extra ports Z and K are
independent, each maximally mixed. -/
noncomputable section
open Matrix Finset QGapProjection QGapCollision
open scoped ComplexConjugate ComplexOrder Kronecker
namespace QGapCompiler

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 512

section Purification
variable {X Z : Type*} [Fintype Z] [DecidableEq Z]

def maxAmp (Z : Type*) [Fintype Z] [DecidableEq Z] : Matrix Z Z ℂ :=
  ref (fun _ => Real.sqrt (Fintype.card Z : ℝ)⁻¹)

lemma maxAmp_gram : maxAmp Z * (maxAmp Z)ᴴ = whiteState Z := by
  unfold maxAmp
  rw [ref_adj, ref, whiteState, ref, diagonal_mul_diagonal]
  simp only [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]

lemma white_commute (V : Matrix Z Z ℂ) (hv : Vᴴ * V = 1) :
    V * whiteState Z * Vᴴ = whiteState Z := by
  have he : whiteState Z = ((Fintype.card Z : ℂ)⁻¹) • (1 : Matrix Z Z ℂ) := by
    ext i j
    rw [white_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.mp hv]

variable [Fintype X] [DecidableEq X]

def classicalInput (Z : Type*) [Fintype Z] [DecidableEq Z] (p : X → ℝ) (a : X) :
    Matrix Z (X × Z) ℂ :=
  Matrix.of fun i t => if a = t.1 then (Real.sqrt (p a) : ℂ) * maxAmp Z i t.2 else 0

lemma classical_gram (p : X → ℝ) (hp : ∀ a, 0 ≤ p a) (a b : X) :
    classicalInput Z p a * (classicalInput Z p b)ᴴ =
      if a = b then (p a : ℂ) • whiteState Z else 0 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single a]
  · by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl, Matrix.smul_apply, ← maxAmp_gram, Matrix.mul_apply, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [classicalInput, Matrix.of_apply, Matrix.conjTranspose_apply,
        ite_true, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hs : (Real.sqrt (p a) : ℂ) ^ 2 = p a := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hp a)]
      linear_combination (maxAmp Z i t * conj (maxAmp Z j t)) * hs
    · simp [h, Ne.symm h, classicalInput]
  · intro x _ hx
    simp [classicalInput, Ne.symm hx]
  · simp

end Purification

section Extra
variable {N X B E H K P : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype P] [DecidableEq P] {d : ℕ} [NeZero d]

/-- Purify the independent maximally mixed state on the K input. -/
def addK (K : Type*) [Fintype K] [DecidableEq K]
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) : Input N X K ((N → K) × P) d :=
  fun a => Matrix.of fun i t => maxAmp (N → K) t.1 t.2.1 * F a i t.2.2

omit [DecidableEq X] [Fintype X] [DecidableEq P] [NeZero d] in
lemma addK_gram (K : Type*) [Fintype K] [DecidableEq K] [Nonempty K]
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (a b : N → X) :
    addK K F a * (addK K F b)ᴴ = F a * (F b)ᴴ := by
  ext i j
  have he : (maxAmp (N → K) * (maxAmp (N → K))ᴴ).trace = 1 := by
    rw [maxAmp_gram, white_trace]
  conv_rhs => rw [← one_mul ((F a * (F b)ᴴ) i j), ← he]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, addK, Matrix.of_apply, star_mul, sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def bare (psi : Prep N X B E H) (F : (N → X) → Matrix (N → ZMod d) P ℂ)
    (r : Tables N X d) (i : B × (N → ZMod d)) (x : N → H) (t : E × P) :=
  bobAmp psi F r i ((t.1,x),t.2)

omit [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P] [Nonempty K] in
lemma addK_amp (psi : Prep N X B E H) (F : (N → X) → Matrix (N → ZMod d) P ℂ)
    (r : Tables N X d) (i : B × (N → ZMod d)) (x : (N → H) × (N → K))
    (t : E × (N → K) × P) :
    toBob psi (addK K F) r i (packHK N H K x) t =
      maxAmp (N → K) x.2 t.2.1 * bare psi F r i x.1 (t.1, t.2.2) := by
  rcases i with ⟨b,z⟩
  simp only [toBob, bare, packHK, Equiv.coe_fn_mk, bobAmp, superpose, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.mul_apply, addK,
    Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq X] [Fintype B] [DecidableEq B] [DecidableEq E]
    [Fintype H] [DecidableEq H] [DecidableEq P] [Nonempty K] in
lemma addK_mixed (psi : Prep N X B E H) (F : (N → X) → Matrix (N → ZMod d) P ℂ)
    (r : Tables N X d) :
    MixedPort (toBob psi (addK K F) r) (bare psi F r) := by
  intro i j x y
  have eq : entry (toBob psi (addK K F) r) i j (packHK N H K x) (packHK N H K y) =
      (maxAmp (N → K) * (maxAmp (N → K))ᴴ) x.2 y.2 *
      entry (bare psi F r) i j x.1 y.1 := by
    simp only [entry, bracket, Fintype.sum_prod_type, addK_amp, map_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq, maxAmp_gram, white_apply]
  simp only [QGapProjection.mixed, inputB, ite_mul, zero_mul, Complex.ofReal_inv, Complex.ofReal_natCast]

end Extra

section Diagonal
variable {N X B E H K P : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype P] [DecidableEq P] {d : ℕ} [NeZero d]

def DiagonalInput (F : Input N X K P d) (p : (N → X) → ℝ) : Prop :=
  ∀ a b, F a * (F b)ᴴ = if a = b then (p a : ℂ) • whiteState _ else 0

def honest (K : Type*) [Fintype K] [DecidableEq K] (d : ℕ) [NeZero d]
    (p : (N → X) → ℝ) :=
  addK K (classicalInput (N → ZMod d) p)

omit [DecidableEq P] in
lemma honest_diagonal (p : (N → X) → ℝ) (hp : ∀ a, 0 ≤ p a) :
    DiagonalInput (honest K d p) p := by
  intro a b
  rw [honest, addK_gram, classical_gram p hp]

variable {F : Input N X K P d} {p : (N → X) → ℝ}

omit [DecidableEq P] [DecidableEq K] [Nonempty K] [Fintype X] in
lemma DiagonalInput.law (h : DiagonalInput F p) (a : N → X) : hs (F a) = p a := by
  apply Complex.ofReal_inj.mp
  rw [hs_trace, h, ite_eq_left rfl, Matrix.trace_smul, white_trace, smul_eq_mul, mul_one]

omit [DecidableEq E] [Nonempty K] [Fintype E] in
lemma DiagonalInput.eve (h : DiagonalInput F p) (psi : Prep N X B E H) (r : Tables N X d) :
    QGapCompiler.eve psi F r = marginal (prepare psi F) := by
  rw [QGapCompiler.eve, environment_expanded, expanded, Fintype.sum_prod_type, marginal]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · have he : phaseWord r.2 a a = 1 := by simp [phaseWord, character_mul]
    rw [he, one_smul, cross_diag]
  · intro b _ hb
    unfold DiagonalInput at h
    simp only [cross, prepare_slice, h, ite_eq_right (Ne.symm hb), Matrix.zero_apply, zero_smul,
      smul_zero, sum_const_zero]
  · simp

omit [DecidableEq E] [Nonempty K] [DecidableEq P] [DecidableEq K]
    [DecidableEq H] [DecidableEq B] [Fintype B] in
lemma DiagonalInput.bob (h : DiagonalInput F p) (psi : Prep N X B E H) (r : Tables N X d) :
    QGapCompiler.bob psi F r = bRef psi F ⊗ₖ whiteState _ := by
  rw [QGapCompiler.bob, bobAmp, sum_gram]
  ext ⟨i,z⟩ ⟨j,y⟩
  rw [Matrix.kronecker_apply, bRef, Matrix.sum_apply]
  conv_rhs => rw [Matrix.sum_apply, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · have he : phaseWord r.2 a a = 1 := by simp [phaseWord, character_mul]
    have hu : (applied r.1 a)ᴴ * applied r.1 a = 1 :=
      tensor_unit _ (fun _ => weyl_unit _)
    rw [he, one_smul, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.kronecker_apply,
      conjTranspose_mul, ← Matrix.mul_assoc _ _ (applied r.1 a)ᴴ,
      Matrix.mul_assoc _ (F a) (F a)ᴴ, h, ite_eq_left rfl, Matrix.mul_smul, Matrix.smul_mul,
      white_commute _ hu, Matrix.smul_apply, Matrix.smul_apply, h.law, smul_eq_mul, smul_eq_mul]
    ring
  · intro b _ hb
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_mul,
      ← Matrix.mul_assoc _ _ (applied r.1 b)ᴴ, Matrix.mul_assoc _ (F a) (F b)ᴴ,
      h, ite_eq_right (Ne.symm hb), Matrix.mul_zero, Matrix.zero_mul]
    simp
  · simp

#print axioms honest_diagonal
#print axioms addK_mixed
#print axioms DiagonalInput.bob
#print axioms DiagonalInput.eve
end Diagonal
section Lower
variable {N X B E H K Y J : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J] [DecidableEq J] [Nonempty J]

/-- The lower bound following (40) for the very same channel as (39),
in bits. The witness is an explicit input, with arbitrary law p. -/
theorem q40 (f : H × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    (psi : Prep N X B E H)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (d : ℕ) [NeZero d] (p : (N → X) → ℝ) (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1) :
    let F := honest K d p
    (∑ a, hs (F a)) = 1 ∧
    bits (score psi p) + Fintype.card N *
      (bits (Real.log d) + bits (Real.log (Fintype.card Y)) -
       bits (Real.log (1 + (Fintype.card H : ℝ)^2 / Fintype.card J))) ≤
      bits (info f psi F) := by
  intro F
  have hd : DiagonalInput F p := honest_diagonal p hp
  have hf : ∑ a, hs (F a) = 1 := by simp only [hd.law, hp']
  refine ⟨hf,?_⟩
  have hb (r : Tables N X d) :
      vn (bRef psi F) + Fintype.card N * Real.log d +
      Fintype.card N * Real.log (Fintype.card Y) -
      Fintype.card N * Real.log (1 + (Fintype.card H : ℝ)^2 / Fintype.card J) ≤
        actual (bobBlocks f psi F r) := by
    have ht : (before (toBob psi F r)).trace = 1 := by
      rw [toBob_before, same_trace]
      exact prepared_trace psi hpsi F hf _ _
    have h := q16_any f hL (addK_mixed (K := K) psi (classicalInput (N → ZMod d) p) r) ht
    change vn (before (toBob psi F r)) + Fintype.card N * Real.log (Fintype.card Y) -
      actual (bobBlocks f psi F r) ≤ _ at h
    rw [toBob_before, hd.bob, tensor_white _ (bRef_pos psi F) (bRef_trace psi hpsi F hf),
      Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h
    exact sub_le_comm.mp h
  have he (r : Tables N X d) :
      actual (eveBlocks f psi F r) ≤ vn (marginal (prepare psi F)) := by
    have ht : (before (toEve psi F r)).trace = 1 := by
      rw [toEve_before]
      exact prepared_trace psi hpsi F hf _ _
    have h := forget_upper (fun _ => by unfold QGapDesign.weight; positivity)
      (by positivity) (QGapDesign.first f) _ ht
    rw [toEve_before, hd.eve] at h
    exact h
  have h1 := avg_mono hb
  have h2 := avg_mono he
  rw [avg_const] at h1
  rw [avg_const] at h2
  have hs := score_eq psi F
  simp only [hd.law] at hs
  rw [info_eq, hs]
  refine le_trans ?_ (bits_mono (sub_le_sub h1 h2))
  exact le_of_eq (by unfold bits; ring)

#print axioms q40
end Lower
end QGapCompiler
