import QGapCompilerBob
import QGapCompilerFlags

/-! Equation (39) for the two complementary outputs of the same channel.
The state on X, Z and K is specified by an arbitrary joint purification F.
All three ports can be entangled among themselves and across the block. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 512

section Compiler
variable {N X B E H K Y J P : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
    [Fintype P] [DecidableEq P] {d : ℕ} [NeZero d]

abbrev Prep (N X B E H : Type*) := (N → X) → Matrix E (B × (N → H)) ℂ
abbrev Input (N X K P : Type*) (d : ℕ) :=
  (N → X) → Matrix (N → ZMod d) ((N → K) × P) ℂ

def toEve (psi : Prep N X B E H) (F : Input N X K P d) (r : Tables N X d)
    (i : E) (x : N → H × K) (t : (B × (N → ZMod d)) × P) :=
  amplitude (prepare psi F) r.1 r.2 i
    (t.1.2, (t.1.1, fun k => (x k).1), (fun k => (x k).2), t.2)

def toBob (psi : Prep N X B E H) (F : Input N X K P d) (r : Tables N X d)
    (i : B × (N → ZMod d)) (x : N → H × K) (t : E × P) :=
  bobAmp psi F r i ((t.1, fun k => (x k).1), (fun k => (x k).2), t.2)

omit [Fintype E] [DecidableEq E] [DecidableEq X] in
theorem same_joint (psi : Prep N X B E H) (F : Input N X K P d) (r : Tables N X d) :
    Joint (toEve psi F r) (toBob psi F r) := by
  intro i x j p
  exact (joint_amp psi F r i j.1 _ j.2 _).symm

def evePerm (N B H K P : Type*) (d : ℕ) :
    ((N → H × K) × (B × (N → ZMod d)) × P) ≃
      ((N → ZMod d) × (B × (N → H)) × (N → K) × P) where
  toFun a := (a.2.1.2, (a.2.1.1, fun k => (a.1 k).1), (fun k => (a.1 k).2), a.2.2)
  invFun t := (fun k => (t.2.1.2 k,t.2.2.1 k), (t.2.1.1,t.1), t.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def bobPerm (N E H K P : Type*) :
    ((N → H × K) × E × P) ≃ ((E × (N → H)) × (N → K) × P) where
  toFun a := ((a.2.1, fun k => (a.1 k).1), (fun k => (a.1 k).2), a.2.2)
  invFun t := (fun k => (t.1.2 k,t.2.1 k), t.1.1, t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype E] [DecidableEq E] [DecidableEq X] in
theorem toEve_before (psi : Prep N X B E H) (F : Input N X K P d) (r : Tables N X d) :
    before (toEve psi F r) = eve psi F r := by
  ext i j
  rw [before, Matrix.mul_apply, eve, environment, Matrix.mul_apply]
  exact Fintype.sum_equiv (evePerm N B H K P d) _ _ fun _ => rfl

omit [DecidableEq E] [DecidableEq X] [DecidableEq B] [Fintype B] [DecidableEq P]
    [DecidableEq H] [DecidableEq K] in
theorem toBob_before (psi : Prep N X B E H) (F : Input N X K P d) (r : Tables N X d) :
    before (toBob psi F r) = bob psi F r := by
  ext i j
  rw [before, Matrix.mul_apply, bob, Matrix.mul_apply]
  exact Fintype.sum_equiv (bobPerm N E H K P) _ _ fun _ => rfl

def bobBlocks (f : H × K ≃ Y × J) (psi : Prep N X B E H) (F : Input N X K P d)
    (r : Tables N X d) :=
  retain QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) (toBob psi F r)

def eveBlocks (f : H × K ≃ Y × J) (psi : Prep N X B E H) (F : Input N X K P d)
    (r : Tables N X d) :=
  forget QGapDesign.weight (QGapDesign.rows f) (Fintype.card J) (toEve psi F r)

/-- Coherent information in nats. Both output density matrices include
the entire measurement label and both first-stage random tables. -/
def info (f : H × K ≃ Y × J) (psi : Prep N X B E H) (F : Input N X K P d) :=
  vn (flagged (bobBlocks f psi F)) - vn (flagged (eveBlocks f psi F))

theorem info_eq (f : H × K ≃ Y × J) (psi : Prep N X B E H) (F : Input N X K P d) :
    info f psi F =
      avg (fun r => actual (bobBlocks f psi F r)) - avg (fun r => actual (eveBlocks f psi F r)) :=
  flag_cancel _ _ (fun _ _ => posSemidef_self_mul_conjTranspose _)
    (fun _ _ => posSemidef_self_mul_conjTranspose _)
    (fun r => joint_law _ _ _ (same_joint psi F r))

def score (psi : Prep N X B E H) (p : (N → X) → ℝ) :=
  vn (∑ a, (p a : ℂ) • (left psi a * (left psi a)ᴴ)) -
    vn (∑ a, (p a : ℂ) • (psi a * (psi a)ᴴ))

omit [DecidableEq P] [DecidableEq X] [DecidableEq H] [DecidableEq K] in
lemma score_eq (psi : Prep N X B E H) (F : Input N X K P d) :
    score psi (fun a => hs (F a)) = vn (bRef psi F) - vn (marginal (prepare psi F)) := by
  rw [prepared_marginal]
  rfl

end Compiler

lemma avg_add {O : Type*} [Fintype O] [Nonempty O] (f : O → ℝ) (c : ℝ) :
    avg (fun o => f o + c) = avg f + c := by
  conv_rhs => arg 2; rw [← avg_const (R := O) c]
  simp only [avg, sum_add_distrib, add_div]

lemma avg_sub {O : Type*} [Fintype O] [Nonempty O] (f : O → ℝ) (c : ℝ) :
    avg (fun o => f o - c) = avg f - c := by
  conv_rhs => arg 2; rw [← avg_const (R := O) c]
  simp only [avg, sum_sub_distrib, sub_div]

section Upper
variable {N X B E H K Y J P : Type*} [Fintype N] [DecidableEq N]
    [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype P] [DecidableEq P] {d : ℕ} [NeZero d]

omit [DecidableEq E] in
theorem q15_bob (f : H × K ≃ Y × J) (psi : Prep N X B E H)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : Input N X K P d) (hf : ∑ a, hs (F a) = 1) (r : Tables N X d) :
    actual (bobBlocks f psi F r) ≤ vn (bob psi F r) + Fintype.card N * Real.log (Fintype.card Y) := by
  have ht : (before (toBob psi F r)).trace = 1 := by
    rw [toBob_before, same_trace]
    exact prepared_trace psi hpsi F hf _ _
  have hu := retain_upper (fun _ => by unfold QGapDesign.weight; positivity)
    (by positivity) (QGapDesign.first f) _ ht
  rw [toBob_before] at hu
  exact hu

theorem q15_eve (f : H × K ≃ Y × J) (hL : 2 ≤ Fintype.card J) (psi : Prep N X B E H)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : Input N X K P d) (hf : ∑ a, hs (F a) = 1)
    {e z : ℝ} (he : 0 < e) (hr : (Fintype.card E : ℝ) ≤ e ^ Fintype.card N)
    (hz : 0 < z) (hz' : z < 1) (r : Tables N X d) :
    vn (eve psi F r) - Fintype.card N * loss e (Fintype.card J) (Fintype.card Y) z ≤
      actual (eveBlocks f psi F r) := by
  have ht : (before (toEve psi F r)).trace = 1 := by
    rw [toEve_before]
    exact prepared_trace psi hpsi F hf _ _
  have hu := q15_any f hL _ ht he hr hz hz'
  rw [toEve_before] at hu
  exact sub_le_comm.mp hu

/-- Equation (39). The output matrices of info are explicit direct sums
of the two reduced Gram matrices of one physical joint amplitude. -/
theorem q39 [Nonempty E] (f : H × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    (psi : Prep N X B E H)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : Input N X K P d) (hf : ∑ a, hs (F a) = 1)
    (e : ℕ) (he : Fintype.card E = e ^ Fintype.card N) (he0 : 0 < (e : ℝ))
    (s z : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hz : 0 < z) (hz' : z < 1) :
    bits (info f psi F) ≤
      bits (score psi (fun a => hs (F a))) +
      Fintype.card N * (bits (Real.log d) + bits (Real.log (Fintype.card Y)) +
        bits (penalty (Fintype.card X) d e s) +
        bits (loss e (Fintype.card J) (Fintype.card Y) z)) := by
  have hr : (Fintype.card E : ℝ) ≤ (e : ℝ) ^ Fintype.card N := by
    rw [he, Nat.cast_pow]
  have h1 := q14_bob psi hpsi F hf
  have h2 := q14_eve psi hpsi F hf e he he0 s hs0.le hs1.le
  have h3 := avg_mono (q15_bob f psi hpsi F hf)
  have h4 := avg_mono (q15_eve f hL psi hpsi F hf he0 hr hz hz')
  rw [avg_add] at h3
  rw [avg_sub] at h4
  rw [info_eq, score_eq psi F]
  refine (bits_mono (sub_le_sub h3 h4)).trans ?_
  refine (bits_mono (show _ ≤ _ from sub_le_sub
    (add_le_add_left h1 _) (sub_le_sub (sub_le_comm.mp h2) le_rfl))).trans ?_
  exact le_of_eq (by unfold bits; ring)

#print axioms same_joint
#print axioms info_eq
#print axioms q39
end Upper
end QGapCompiler
