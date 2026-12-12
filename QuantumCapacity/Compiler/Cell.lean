import QuantumCapacity.Compiler.Flags

/-! Single-use isometry in Lean-QIT. The alphabet, Weyl input and
purification input are all actual tensor factors of its domain. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT QGapCompiler QGapDesign
open scoped Matrix ComplexConjugate

attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 2048

abbrev Body (B Y : Type) (d : ℕ) := (B × ZMod d) × Y
abbrev Flags (X O : Type) (d : ℕ) := Table X d × O
abbrev Label (X E B K J : Type) (d : ℕ) := Flags X (Outcome ((E × B) × K) J) d
abbrev Bob (X A B E K Y J : Type) (d : ℕ) :=
  Body (B × A) Y d × Label X E B K J d
abbrev Eve (X A B E K J : Type) (d : ℕ) := (E × A) × Label X E B K J d

section Reorder
variable {X K B E Y O H : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype B] [Fintype E] [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
  [Fintype Y] (d : ℕ) [NeZero d]

def amplitude (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (ψ : X → Matrix E (B × H) ℂ) :
    Flags X O d → Body B Y d → E → Letter X K d → ℂ :=
  fun f b e x => cell w W L ψ f.1 f.2 e b.1.1 b.1.2 b.2 x

private def orderFlags (X O B E Y : Type) (d : ℕ) :
    Flags X O d × Body B Y d × E ≃ Table X d × ZMod d × E × B × O × Y where
  toFun p := (p.1.1, p.2.1.1.2, p.2.2, p.2.1.1.1, p.1.2, p.2.1.2)
  invFun t := ((t.1,t.2.2.2.2.1), ((t.2.2.2.1,t.2.1),t.2.2.2.2.2), t.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype K] in
theorem amplitude_iso {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}
    (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : QGapProjection.First w W L)
    (ψ : X → Matrix E (B × H) ℂ)
    (hψ : ∀ a b, (ψ a * (ψ b)ᴴ).trace = if a = b then 1 else 0) :
    Isometry (amplitude d w W L ψ) := by
  intro x x'
  rw [← cell_isometry hw hL hf ψ hψ x x']
  let a := amplitude d w W L ψ
  let f (p : Flags X O d × Body B Y d × E) :=
    star (a p.1 p.2.1 p.2.2 x) * a p.1 p.2.1 p.2.2 x'
  let g (p : Table X d × ZMod d × E × B × O × Y) :=
    conj (cell w W L ψ p.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.2.1 p.2.2.2.2.2 x) *
    cell w W L ψ p.1 p.2.2.2.2.1 p.2.2.1 p.2.2.2.1 p.2.1 p.2.2.2.2.2 x'
  have h := Fintype.sum_equiv (orderFlags X O B E Y d) f g (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := g)] at h
  simp only [f, g, a, Fintype.sum_prod_type] at h ⊢
  exact h

end Reorder

section Concrete
variable {X A B E K Y J : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
  [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
  [Nonempty J]

/-- Fixed data for the transformation. It contains no block length. -/
structure Data (X A B E K Y J : Type) [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [AddCommGroup A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J] where
  f : (E × B) × K ≃ Y × J
  c : X → A
  inj : Function.Injective c
  U : X → Matrix B B ℂ
  V : X → Matrix E E ℂ
  hu : Normalized U
  hv : Normalized V

namespace Data
variable (D : Data X A B E K Y J) (d : ℕ) [NeZero d]

def isometry : ReferenceIsometry (Letter X K d)
    (Bob X A B E K Y J d × Eve X A B E K J d) :=
  flaggedIso _ (amplitude_iso d (fun _ => by unfold weight; positivity)
    (by positivity) (QGapDesign.first D.f) _ (site_orth D.c D.inj D.hu D.hv))

def channel : Channel (Letter X K d) (Bob X A B E K Y J d) :=
  (D.isometry d).outputChannel

end Data
end Concrete
end QuantumCapacity.Compiler
end
