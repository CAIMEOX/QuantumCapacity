import QuantumCapacity.Signal.Cost
import QuantumCapacity.Compiler.List

/-! The two quantitative implications for one and the same channel.
The classical score may be evaluated on arbitrary joint input laws and
at unrelated lengths on the two sides. -/
noncomputable section
namespace QuantumCapacity.Signal
open QGap.Small QGap.Letter QGap.Resampling
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable {X S G C Z : Type} [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype C] [DecidableEq C]
    [Fintype Z] [DecidableEq Z]

structure Order (X S G C Z : Type) [Fintype S] [Fintype G] where
  letters : Listing X
  receiver : Listing (BobBasis S G C Z)
  environment : Listing (EveBasis S G)

variable (a : Plan) (d : Data X S G C Z) (o : Order X S G C Z)

def family (a : Plan) (d : Data X S G C Z) (o : Order X S G C Z) :
    Compiler.Signals X (BobBasis S G C Z) (EveBasis S G) :=
  Compiler.fromMatrices o.receiver o.environment (receiver a d) (d.zeta a)
    (receiver_states a d) (d.zeta_states a)

variable [Fintype X] [DecidableEq X] [Nonempty X] [Nonempty Z] [Nonempty C]

def device := (family a d o).channel o.letters.index

def opValue {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    [Nonempty U] [Nonempty V] (s : Compiler.Signals X U V) (i : X ≃ Fin (Fintype.card X)) :=
  (s.channel i).quantumCapacity

def ordinary := opValue (family a d o) o.letters.index

def chargeOffset (X S G C Z : Type) [Fintype X] [Fintype S] [DecidableEq S]
    [Fintype G] [DecidableEq G] [Fintype C] [Fintype Z] :=
  shift S G + Compiler.cost X (BobBasis S G C Z) (EveBasis S G)

theorem family_lower {n : ℕ} (hn : 0 < n) (P : Law (Fin n → X)) :
    d.score a P / n + chargeOffset X S G C Z - 2 ≤ ordinary a d o := by
  have h := (family a d o).lower o.letters.index hn P.mass P.nonneg P.total
  unfold family at h
  rw [Compiler.fromMatrices_value] at h
  have hh := (charged_score a d P).1
  rw [Fintype.card_fin] at hh
  refine le_trans ?_ h
  unfold chargeOffset
  rw [Nat.cast_add]
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  linarith

theorem family_upper (q : ℝ)
    (h : ∀ n : ℕ, 0 < n → ∀ P : Law (Fin n → X), d.score a P ≤ n * q) :
    ordinary a d o ≤ q + chargeOffset X S G C Z + 5 := by
  have hh : ∀ n : ℕ, 0 < n → ∀ p : (Fin n → X) → ℝ,
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (family a d o).value p ≤ n * (q + shift S G + 2) := by
    intro n hn p hp ht
    let P : Law (Fin n → X) := ⟨p,hp,ht⟩
    have h₁ := (charged_score a d P).2
    rw [Fintype.card_fin] at h₁
    unfold family
    rw [Compiler.fromMatrices_value]
    refine h₁.trans ?_
    linarith only [h n hn P]
  refine ((family a d o).upper o.letters.index _ hh).trans_eq ?_
  unfold chargeOffset
  rw [Nat.cast_add]
  ring

/-- The midpoint only contains rational numbers and integer dimensions. -/
def cut (a : Plan) (H b : ℕ) : ℚ := a.baseline H + (b : ℚ) - a.rationalGap H / 2

theorem above {H n : ℕ} (hH : a.packing ≤ H) (hn : 0 < n) (P : Law (Fin n → X))
    (h : (n:ℝ) * (a.baseline H - a.gap H/8) ≤ d.score a P) :
    (cut a H (chargeOffset X S G C Z) : ℝ) + 2 ≤ ordinary a d o := by
  refine le_trans ?_ (family_lower a d o hn P)
  have hlow : (a.baseline H:ℝ) - a.gap H/8 ≤ d.score a P / n :=
    (le_div_iff₀' (by positivity : (0:ℝ) < n)).mpr h
  rw [cut]
  push_cast
  linarith only [hlow, (a.packed hH).1, (a.gap_bounds H).2]

theorem below {H : ℕ} (hH : a.packing ≤ H)
    (h : ∀ n : ℕ, 0 < n → ∀ P : Law (Fin n → X),
      d.score a P < (n:ℝ) * (a.baseline H - a.gap H)) :
    ordinary a d o + 2 < (cut a H (chargeOffset X S G C Z) : ℝ) := by
  have hhigh := family_upper a d o ((a.baseline H:ℝ) - a.gap H)
    (fun n hn P => (h n hn P).le)
  rw [cut]
  push_cast
  linarith only [hhigh,(a.packed hH).1,(a.gap_bounds H).1]

#print axioms above
#print axioms below
end QuantumCapacity.Signal
end
