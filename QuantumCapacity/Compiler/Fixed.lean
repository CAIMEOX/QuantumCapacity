import QuantumCapacity.Compiler.Costs

/-! Fix all auxiliary dimensions using the two output dimensions and the
number of letters only. These constants suffice for the amplified gap G>64.
No unknown witness or blocklength enters the channel. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT QGapCompiler
open scoped Matrix
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

instance dim_neZero (e k : ℕ) : NeZero (dim e k) := ⟨(dim_pos e k).ne'⟩

abbrev KeySpace (X : Type) [Fintype X] := ZMod (Fintype.card X)
abbrev auxE (X E : Type) [Fintype X] [Fintype E] := Fintype.card E * Fintype.card X
abbrev auxH (B E : Type) [Fintype B] [Fintype E] := Fintype.card (E × B)
abbrev weylSize (X E : Type) [Fintype X] [Fintype E] :=
  dim (auxE X E) (2 * Fintype.card X)
abbrev YSpace (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  Fin (dim (auxE X E) (width (auxH B E)))
abbrev JSpace (B E : Type) [Fintype B] [Fintype E] := (E × B) × Fin (auxH B E + 1)
abbrev KSpace (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  YSpace X B E × Fin (auxH B E + 1)
abbrev In (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  Letter X (KSpace X B E) (weylSize X E)
abbrev Out (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  Bob X (KeySpace X) B E (KSpace X B E) (YSpace X B E) (JSpace B E) (weylSize X E)
def cost (X B E : Type) [Fintype X] [Fintype B] [Fintype E] :=
  offset (Fintype.card X) (auxE X E) (auxH B E)

variable {X B E : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Nonempty E]

/-- The data are purification matrices, allowing exact entry-by-entry
constructions without computing matrix square roots. -/
structure Signals (X B E : Type) [Fintype B] [Fintype E] where
  U : X → CMatrix B
  V : X → CMatrix E
  hu : Normalized U
  hv : Normalized V

namespace Signals
variable (S : Signals X B E)

def ofStates (ξ : X → State B) (ζ : X → State E) : Signals X B E where
  U x := (ξ x).sqrtMatrix
  V x := (ζ x).sqrtMatrix
  hu x := by rw [(ξ x).sqrtMatrix_isHermitian.eq, (ξ x).sqrtMatrix_mul_self, (ξ x).trace_eq_one]
  hv x := by rw [(ζ x).sqrtMatrix_isHermitian.eq, (ζ x).sqrtMatrix_mul_self, (ζ x).trace_eq_one]

def value {n : ℕ} (p : (Fin n → X) → ℝ) :=
  bits (ideal p (fun x => S.U x * (S.U x)ᴴ) (fun x => S.V x * (S.V x)ᴴ))

omit [Nonempty B] [Nonempty X] [Nonempty E] [DecidableEq X] in
theorem ofStates_value (ξ : X → State B) (ζ : X → State E) {n : ℕ} (p : (Fin n → X) → ℝ) :
    (ofStates ξ ζ).value p =
      bits (ideal p (fun x => (ξ x).matrix) (fun x => (ζ x).matrix)) := by
  have h {A : Type} [Fintype A] [DecidableEq A] (s : State A) :
      s.sqrtMatrix * s.sqrtMatrixᴴ = s.matrix := by
    rw [s.sqrtMatrix_isHermitian.eq, s.sqrtMatrix_mul_self]
  simp only [value, ofStates, h]

variable (c : X ≃ Fin (Fintype.card X))

def setup : Data X (KeySpace X) B E (KSpace X B E) (YSpace X B E) (JSpace B E) where
  f := { toFun := fun p => (p.2.1,p.1,p.2.2)
         invFun := fun p => (p.2.1,p.1,p.2.2)
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
  c x := ZMod.finEquiv _ (c x)
  inj := (ZMod.finEquiv _).injective.comp c.injective
  U := S.U
  V := S.V
  hu := S.hu
  hv := S.hv

def channel : Channel (In X B E) (Out X B E) :=
  (S.setup c).channel (weylSize X E)

omit [Nonempty B] [Nonempty E] [DecidableEq B] [DecidableEq E] in
lemma width_eq : Fintype.card (JSpace B E) = width (auxH B E) := by
  rw [Fintype.card_prod, Fintype.card_fin]; rfl

theorem lower {n : ℕ} (hn : 0 < n) (p : (Fin n → X) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) :
    S.value p / n + cost X B E - 1 ≤ (S.channel c).quantumCapacity := by
  have hh : 0 < auxH B E := Fintype.card_pos
  have hJ : 2 ≤ Fintype.card (JSpace B E) := by rw [width_eq]; exact width_ge hh
  have h := (S.setup c).lower (weylSize X E) hJ hn p hp ht
  rw [width_eq, Fintype.card_fin, overhead_eq] at h
  exact (sub_le_sub le_rfl (lower_budget hh)).trans h

theorem upper (q : ℝ) (h : ∀ n : ℕ, 0 < n → ∀ p : (Fin n → X) → ℝ,
    (∀ a, 0 ≤ p a) → ∑ a, p a = 1 → S.value p ≤ n * q) :
    (S.channel c).quantumCapacity ≤ q + cost X B E + 3 := by
  have he : 0 < auxE X E := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hl : 2 ≤ width (auxH B E) := width_ge Fintype.card_pos
  have hJ : 2 ≤ Fintype.card (JSpace B E) := by rw [width_eq]; exact hl
  have hu := (S.setup c).upper (weylSize X E) hJ (expo_range he) (expo_range he) q h
  rw [width_eq, Fintype.card_fin, overhead_eq, ZMod.card] at hu
  exact hu.trans (add_le_add le_rfl (upper_budget _ he (by omega)))

#print axioms upper
#print axioms lower
end Signals
end QuantumCapacity.Compiler
end
