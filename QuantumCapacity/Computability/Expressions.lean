import QuantumCapacity.Computability.Binary
import QuantumCapacity.Computability.Scalar

/-! Programs emitting the actual input grammar for algebraic matrix
entries, including arbitrary order roots of unity. We never run the
noncomputable complex interpretation to generate an expression. -/
noncomputable section
namespace QuantumCapacity.Effective
open ScalarCode
open scoped Classical ComplexConjugate

variable {ι κ A B : Type} [Primcodable A] [Primcodable B] {s : ι → A} {t : κ → B}
  {x y : ι → ℂ} {r q : ι → ℝ} {n : ι → ℕ} {P : ι → Prop}
  {U : ι → Type} [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]

abbrev CExpr (s : ι → A) := Written ScalarCode.value s
def RExpr (s : ι → A) (r : ι → ℝ) := CExpr s (fun i => (r i:ℂ))

theorem primNode (k : ℕ) : Primrec₂ (node k) :=
  (node_primrec k Primrec.fst Primrec.snd).to₂

theorem Track.node {a b : ι → ℕ} (ha : Track s a) (k : ℕ) (hb : Track s b) :
    Track s (fun i => ScalarCode.node k (a i) (b i)) := ha.app hb (primNode k)

theorem Track.complex (h : Track s n) : CExpr s (fun i => (n i:ℂ)) :=
  ⟨_,h.node 0 (.const 0),fun _ => by rw [value_node]; rfl⟩

theorem Known.character [∀ i, NeZero (n i)] {z : ∀ i, ZMod (n i)}
    (h : Known s z) (hn : Track s n) : CExpr s (fun i => ZMod.stdAddChar (z i)) := by
  have he (m : ℕ) [NeZero m] (a : ZMod m) :
      value (node 7 (m-1) a.val) = ZMod.stdAddChar a := by
    cases m with
    | zero => exact (NeZero.ne (0:ℕ) rfl).elim
    | succ m =>
      rw [value_node]
      change ZMod.stdAddChar (a.val : ZMod (m+1)) = _
      rw [ZMod.natCast_zmod_val]
  exact ⟨_,(hn.sub (.const 1)).node 7 h.zval,fun i => he _ _⟩

namespace CExpr

theorem add (h : CExpr s x) (k : CExpr s y) : CExpr s (fun i => x i + y i) :=
  Written.app h k (primNode 1) (fun _ _ => by rw [value_node]; rfl)
theorem sub (h : CExpr s x) (k : CExpr s y) : CExpr s (fun i => x i - y i) :=
  Written.app h k (primNode 2) (fun _ _ => by rw [value_node]; rfl)
theorem mul (h : CExpr s x) (k : CExpr s y) : CExpr s (fun i => x i * y i) :=
  Written.app h k (primNode 3) (fun _ _ => by rw [value_node]; rfl)
theorem inv (h : CExpr s x) : CExpr s (fun i => (x i)⁻¹) :=
  Written.map h (node_primrec 4 Primrec.id (Primrec.const 0)) (fun _ => by rw [value_node]; rfl)
theorem star (h : CExpr s x) : CExpr s (fun i => Star.star (x i)) :=
  Written.map h (node_primrec 5 Primrec.id (Primrec.const 0)) (fun _ => by rw [value_node]; rfl)
theorem pivot (h : CExpr s x) : CExpr s (fun i => (Real.sqrt (x i).re:ℂ)) :=
  Written.map (w := value) (f := fun z : ℂ => (Real.sqrt z.re : ℂ)) h (node_primrec 6 Primrec.id (Primrec.const 0)) (fun _ => by rw [value_node]; rfl)
theorem div (h : CExpr s x) (k : CExpr s y) : CExpr s (fun i => x i / y i) :=
  (h.mul k.inv).congr fun _ => (div_eq_mul_inv ..).symm

theorem rat {a : ι → ℚ} (h : RatExpr s a) : CExpr s (fun i => (a i:ℂ)) := by
  obtain ⟨c,hc,e⟩ := h
  refine ((hc.fst.complex.sub hc.snd.fst.complex).div hc.snd.snd.succ.complex).congr fun i => ?_
  rw [← e]
  simp [RatCode.value]

theorem zero : CExpr s (fun _ => 0) := ⟨_,Track.const 0,fun _ => value_zero⟩
theorem one : CExpr s (fun _ => 1) := ((Track.const 1).complex).congr (by simp)

theorem neg (h : CExpr s x) : CExpr s (fun i => -x i) :=
  (zero.sub h).congr (by simp)

theorem sum {f : ∀ i, U i → ℂ} (e : Enum s U)
    (h : CExpr (extend s U) (fun z => f z.1 z.2)) : CExpr s (fun i => ∑ j, f i j) :=
  Written.addUp e h value_zero (primNode 1) (fun _ _ => by rw [value_node]; rfl)

theorem prod {f : ∀ i, U i → ℂ} (e : Enum s U)
    (h : CExpr (extend s U) (fun z => f z.1 z.2)) : CExpr s (fun i => ∏ j, f i j) :=
  Written.multiply e h (z := node 0 1 0) (by simp [value_node,applyOp]) (primNode 3)
    (fun _ _ => by rw [value_node]; rfl)

end CExpr

namespace RExpr

theorem complex (h : RExpr s r) : CExpr s (fun i => (r i:ℂ)) := h
theorem congr (h : RExpr s r) (he : ∀ i, r i = q i) : RExpr s q := funext he ▸ h
theorem pull (h : RExpr s r) {u : κ → ι} (hu : Track t (fun i => s (u i))) :
    RExpr t (fun i => r (u i)) := h.complex.pull hu
theorem up (h : RExpr s r) (U : ι → Type) [∀ i, Numbering (U i)] :
    RExpr (extend s U) (fun z => r z.1) := h.complex.up U
theorem rat {a : ι → ℚ} (h : RatExpr s a) : RExpr s (fun i => (a i:ℝ)) :=
  (CExpr.rat h).congr fun _ => by simp
theorem nat (h : Track s n) : RExpr s (fun i => (n i:ℝ)) :=
  h.complex.congr fun _ => by simp
theorem zero : RExpr s (fun _ => 0) := CExpr.zero.congr (by simp)
theorem one : RExpr s (fun _ => 1) := CExpr.one.congr (by simp)
theorem two : RExpr s (fun _ => 2) := (rat (.const 2)).congr (by simp)
theorem add (h : RExpr s r) (k : RExpr s q) : RExpr s (fun i => r i + q i) :=
  (h.complex.add k.complex).congr (by simp)
theorem sub (h : RExpr s r) (k : RExpr s q) : RExpr s (fun i => r i - q i) :=
  (h.complex.sub k.complex).congr (by simp)
theorem mul (h : RExpr s r) (k : RExpr s q) : RExpr s (fun i => r i * q i) :=
  (h.complex.mul k.complex).congr (by simp)
theorem inv (h : RExpr s r) : RExpr s (fun i => (r i)⁻¹) := h.complex.inv.congr (by simp)
theorem div (h : RExpr s r) (k : RExpr s q) : RExpr s (fun i => r i / q i) :=
  (h.complex.div k.complex).congr (by simp)
theorem neg (h : RExpr s r) : RExpr s (fun i => -r i) := h.complex.neg.congr (by simp)
theorem sqrt (h : RExpr s r) : RExpr s (fun i => Real.sqrt (r i)) := h.complex.pivot
theorem ite [DecidablePred P] (hp : Decides s P) (h : RExpr s r) (k : RExpr s q) :
    RExpr s (fun i => if P i then r i else q i) :=
  (Written.ite hp h.complex k.complex).congr fun i => by by_cases hi : P i <;> simp [hi]

theorem prod {f : ∀ i, U i → ℝ} (e : Enum s U)
    (h : RExpr (extend s U) (fun z => f z.1 z.2)) : RExpr s (fun i => ∏ j, f i j) :=
  (CExpr.prod (f := fun i j => (f i j:ℂ)) e h.complex).congr (by simp [Complex.ofReal_prod])

theorem pow (h : RExpr s r) (k : Track s n) : RExpr s (fun i => r i ^ n i) :=
  (prod (f := fun i _ => r i) (Enum.fin k) (h.up _)).congr (by simp)

end RExpr
end QuantumCapacity.Effective
end
