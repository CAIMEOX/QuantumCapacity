import QGapCompilerChoi

/-! Uniform-in-block two-sided comparison with the original signal
score. The two-sided witness statements use no optimization or
continuity assumptions. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 2048

section FullInput
variable {N X K P : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]
    [Fintype K] [DecidableEq K] [Fintype P] {d : ℕ} [NeZero d]

abbrev Word (N X K : Type*) (d : ℕ) := (N → X) × (N → ZMod d) × (N → K)

def inputMatrix (F : Input N X K P d) : Matrix (Word N X K d) P ℂ :=
  Matrix.of fun i p => F i.1 i.2.1 (i.2.2,p)

def density (F : Input N X K P d) := inputMatrix F * (inputMatrix F)ᴴ

omit [DecidableEq X] [DecidableEq K] in
lemma input_trace (F : Input N X K P d) :
    (density F).trace = ((∑ a, hs (F a) : ℝ) : ℂ) := by
  simp only [density, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, inputMatrix, Matrix.of_apply, Complex.ofReal_sum, hs,
    Fintype.sum_prod_type, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

/-- The arbitrary-purification parameter covers every finite density
matrix on the grouped word, Z string and K string. -/
theorem all_inputs (rho : Matrix (Word N X K d) (Word N X K d) ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace = 1) :
    ∃ F : Input N X K (Word N X K d) d, density F = rho ∧ (∑ a, hs (F a)) = 1 := by
  let F : Input N X K (Word N X K d) d := fun a =>
    Matrix.of fun i p => rootFactor rho (a,i,p.1) p.2
  have he : density F = rho := rootFactor_gram hr
  refine ⟨F,he,Complex.ofReal_inj.mp ?_⟩
  rw [← input_trace F, he, ht, Complex.ofReal_one]

#print axioms all_inputs
end FullInput

section Physical
variable {N X A B E K P Y J : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y] {d : ℕ} [NeZero d]

/-- Bit-valued coherent information for the complementary networks.
The only prepared matrices here are computed from the local signals. -/
def physical (f : (E × B) × K ≃ Y × J) (c : X → A)
    (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) (F : Input N X K P d) :=
  let U := fun a => rootFactor (xi a)
  let V := fun a => rootFactor (zeta a)
  let G := QGapDesign.rows f
  let L := (Fintype.card J : ℝ)
  bits (vn (output (bobNetwork QGapDesign.weight G L c U V F)) -
    vn (output (eveNetwork QGapDesign.weight G L c U V F)))

lemma physical_eq (f : (E × B) × K ≃ Y × J) (c : X → A)
    (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) (F : Input N X K P d) :
    physical f c xi zeta F =
      bits (info f (signals N c (fun a => rootFactor (xi a)) (fun a => rootFactor (zeta a))) F) := by
  rw [info_cells]
  rfl

omit [DecidableEq X] in
lemma score_ideal (c : X → A) {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta)
    {p : (N → X) → ℝ} (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1) :
    score (signals N c (fun a => rootFactor (xi a)) (fun a => rootFactor (zeta a))) p =
      ideal p xi zeta := by
  rw [score_signals c hxi.norm hzeta.norm hp hp']
  exact congrArg₂ (ideal p) (funext fun a => rootFactor_gram (hxi a).1)
    (funext fun a => rootFactor_gram (hzeta a).1)

variable [Nonempty Y] [Nonempty J]

/-- The same input word probabilities are used on both sides. The
environment dimension e includes the whole local Bell half. -/
theorem compiled_upper [Nonempty E] (f : (E × B) × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    (c : X → A) (hc : Function.Injective c)
    {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta)
    (F : Input N X K P d) (hf : ∑ a, hs (F a) = 1)
    (s z : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hz : 0 < z) (hz' : z < 1) :
    let e := Fintype.card E * Fintype.card A
    physical f c xi zeta F ≤
      bits (ideal (fun a => hs (F a)) xi zeta) +
      Fintype.card N * (bits (Real.log d) + bits (Real.log (Fintype.card Y)) +
        bits (penalty (Fintype.card X) d e s) +
        bits (loss e (Fintype.card J) (Fintype.card Y) z)) := by
  intro e
  have he : Fintype.card (Tagged N E A) = e ^ Fintype.card N := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, mul_pow]
  have h := q39 f hL _ (signals_orth c hc hxi.norm hzeta.norm) F hf e he
    (by unfold e; positivity) s z hs0 hs1 hz hz'
  rw [score_ideal c hxi hzeta (fun a => hs_nonneg (F a)) hf] at h
  rw [physical_eq]
  exact h

/-- The lower bound for every law on every word space, using explicit
inputs to the very same complementary networks. -/
theorem compiled_lower [Nonempty K] (f : (E × B) × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    (c : X → A) (hc : Function.Injective c)
    {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta)
    (d : ℕ) [NeZero d] (p : (N → X) → ℝ) (hp : ∀ a, 0 ≤ p a) (hp' : ∑ a, p a = 1) :
    let F := honest K d p
    (∑ a, hs (F a)) = 1 ∧
    bits (ideal p xi zeta) + Fintype.card N *
      (bits (Real.log d) + bits (Real.log (Fintype.card Y)) -
       bits (Real.log (1 + (Fintype.card (E × B) : ℝ)^2 / Fintype.card J))) ≤
      physical f c xi zeta F := by
  intro F
  obtain ⟨ht,h⟩ := q40 f hL _ (signals_orth c hc hxi.norm hzeta.norm) d p hp hp'
  rw [score_ideal c hxi hzeta hp hp'] at h
  exact ⟨ht,by rw [physical_eq]; exact h⟩

#print axioms compiled_upper
#print axioms compiled_lower
end Physical
end QGapCompiler
