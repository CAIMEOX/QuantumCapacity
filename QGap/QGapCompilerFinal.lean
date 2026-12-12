import QGapCompilerDims

/-! Q14--16, witness form of (3). The one-use isometry and its
algebraic Choi matrix are fixed first. The input amplitudes, their
reference dimension, the block length, and the classical law are
all quantified afterwards. -/
noncomputable section
open Matrix Finset QGapCollision
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

attribute [local instance] outcomeDecidableEq
set_option synthInstance.maxSize 2048
universe v w

section Uniform
variable {X A B E K Y J : Type*} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]
    [Fintype Y] [DecidableEq Y]

/-- Full quantifiers of the physical comparison in bits. The input
law of the upper bound is read from this very input F. -/
def Compiles (d : ℕ) [NeZero d] (f : (E × B) × K ≃ Y × J) (c : X → A)
    (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) (b r : ℕ) : Prop :=
  Valid (choi (compiledCell d f c xi zeta)) ∧
  ∀ (N : Type v) [Fintype N] [DecidableEq N],
    (∀ (P : Type w) [Fintype P] [DecidableEq P] (F : Input N X K P d),
      (∑ a, hs (F a)) = 1 →
        (∀ a, 0 ≤ hs (F a)) ∧
        physical f c xi zeta F ≤ bits (ideal (fun a => hs (F a)) xi zeta) +
          Fintype.card N * ((b:ℝ) + (r:ℝ)⁻¹)) ∧
    (∀ p : (N → X) → ℝ, (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      (∑ a, hs (honest K d p a)) = 1 ∧
        bits (ideal p xi zeta) + Fintype.card N * ((b:ℝ) - (r:ℝ)⁻¹) ≤
          physical f c xi zeta (honest K d p))

variable [Nonempty E] [Nonempty B] [Nonempty K] [Nonempty Y] [Nonempty J]

theorem uniform_bound (f : (E × B) × K ≃ Y × J) (c : X → A) (hc : Function.Injective c)
    {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta)
    (r : ℕ) (hr : 0 < r) {q : ℕ}
    (hq : q = width (Fintype.card X) (Fintype.card E * Fintype.card A) (Fintype.card (E × B)) r)
    (hL : Fintype.card J = Fintype.card (E × B) * q)
    (hD : Fintype.card Y = dimY q (Fintype.card J))
    [NeZero (dimZ q)] :
    Compiles (dimZ q) f c xi zeta (offset q (Fintype.card J)) r := by
  have h := dimensions (m := Fintype.card X)
    (Nat.mul_pos (Fintype.card_pos (α := E)) (Fintype.card_pos (α := A)))
    (Fintype.card_pos (α := E × B)) hr
  dsimp only at h
  rw [← hq, ← hL, ← hD] at h
  obtain ⟨hL',hs,hs',hu,hl⟩ := h
  have hb := integer_offset q (Fintype.card J)
  rw [← hD] at hb
  refine ⟨compiled_valid _ f c hc hxi hzeta,?_⟩
  intro N _ _
  constructor
  · intro P _ _ F hf
    refine ⟨fun a => hs_nonneg _,?_⟩
    have hu' := compiled_upper f hL' c hc hxi hzeta F hf _ _ hs hs' hs hs'
    refine hu'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    rw [hb, add_assoc]
    exact add_le_add le_rfl hu
  · intro p hp hp'
    obtain ⟨ht,hv⟩ := compiled_lower f hL' c hc hxi hzeta (dimZ q) p hp hp'
    refine ⟨ht,le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (Nat.cast_nonneg _))) hv⟩
    rw [hb]
    exact sub_le_sub le_rfl hl

end Uniform

/-- A permutation of factors gives the required design grid. -/
def grid (H : Type*) (q : ℕ) [Fintype H] :
    H × (Fin (dimY q (Fintype.card H * q)) × Fin q) ≃
      Fin (dimY q (Fintype.card H * q)) × (H × Fin q) where
  toFun t := (t.2.1,t.1,t.2.2)
  invFun t := (t.2.1,t.1,t.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

instance nonzero_dimZ (q : ℕ) : NeZero (dimZ q) := NeZero.of_pos (Nat.two_pow_pos _)
instance nonzero_dimY (q L : ℕ) : NeZero (dimY q L) := NeZero.of_pos (Nat.two_pow_pos _)

section Final
variable {X B E : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Nonempty E]

def numbering (X : Type*) [Fintype X] [Nonempty X] : X ≃ ZMod (Fintype.card X) :=
  Fintype.equivOfCardEq (ZMod.card _).symm

/-- The single-channel compiler with explicit integer precision,
dimensions and offset. All operations are independent of the block
index. Any integer r with 1/r within the requested error suffices. -/
theorem compiler {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta) (r : ℕ) (hr : 0 < r) :
    let m := Fintype.card X
    let h := Fintype.card (E × B)
    let e := Fintype.card E * m
    let q := width m e h r
    Compiles (dimZ q) (grid (E × B) q) (numbering X) xi zeta (offset q (h*q)) r := by
  intro m h e q
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) (width_two _ _ _ _)
  let : NeZero q := NeZero.of_pos hq
  have hL : Fintype.card ((E × B) × Fin q) = h*q := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hq' : q = width (Fintype.card X)
      (Fintype.card E * Fintype.card (ZMod (Fintype.card X))) h r := by
    rw [ZMod.card]
  have hu := uniform_bound (grid (E × B) q) (numbering X) (numbering X).injective
    hxi hzeta r hr hq' hL (by rw [hL, Fintype.card_fin])
  rw [hL] at hu
  exact hu

#print axioms uniform_bound
#print axioms compiler
end Final
end QGapCompiler
