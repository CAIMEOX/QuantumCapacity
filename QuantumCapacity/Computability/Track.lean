import Mathlib.Computability.Partrec
import Mathlib.Data.List.GetD

/-! Primitive recursive calculations relative to a supplied input code.
The index ι ranges over legal data. A witness is one primitive recursive
function on the entire raw code type. It cannot inspect proofs in ι.
The code need not be injective (e.g. different witnesses can give the
same physical input). -/
namespace QuantumCapacity.Effective
open Encodable

variable {ι κ A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]

def Track (input : ι → A) (x : ι → B) : Prop :=
  ∃ f : A → B, Primrec f ∧ ∀ i, f (input i) = x i

def Decides (input : ι → A) (P : ι → Prop) : Prop :=
  ∃ f : A → Bool, Primrec f ∧ ∀ i, f (input i) = true ↔ P i

variable {s : ι → A} {t : κ → D} {f : ι → B} {g : ι → C} {P Q : ι → Prop}

namespace Track

theorem input (s : ι → A) : Track s s := ⟨id,Primrec.id,fun _ => rfl⟩

theorem const (b : B) : Track s (fun _ => b) := ⟨_,Primrec.const b,fun _ => rfl⟩

theorem congr (hf : Track s f) {h : ι → B} (he : ∀ i, f i = h i) : Track s h :=
  funext he ▸ hf

theorem pull (hf : Track s f) {u : κ → ι} (hu : Track t (fun j => s (u j))) :
    Track t (fun j => f (u j)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨U,hU,eU⟩ := hu
  exact ⟨_,hF.comp hU,fun j => by rw [eU,eF]⟩

theorem map {h : B → C} (hf : Track s f) (hh : Primrec h) :
    Track s (fun i => h (f i)) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨_,hh.comp hF,fun i => by rw [eF]⟩

theorem pair (hf : Track s f) (hg : Track s g) : Track s (fun i => (f i,g i)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨_,hF.pair hG,fun i => by rw [eF,eG]⟩

theorem app {h : B → C → D} (hf : Track s f) (hg : Track s g) (hh : Primrec₂ h) :
    Track s (fun i => h (f i) (g i)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨_,hh.comp hF hG,fun i => by rw [eF,eG]⟩

theorem fst {p : ι → B × C} (h : Track s p) : Track s (fun i => (p i).1) := h.map Primrec.fst
theorem snd {p : ι → B × C} (h : Track s p) : Track s (fun i => (p i).2) := h.map Primrec.snd

theorem encode (h : Track s f) : Track s (fun i => Encodable.encode (f i)) :=
  h.map Primrec.encode

theorem decode (d : B) (h : Track s (fun i => Encodable.encode (f i))) : Track s f :=
  ((h.map Primrec.decode).app (const d) Primrec.option_getD).congr fun i => by simp

theorem predicate {h : B → Prop} [DecidablePred h] (hf : Track s f) (hh : PrimrecPred h) :
    Decides s (fun i => h (f i)) := by
  obtain ⟨F,hF,eF⟩ := hf.map hh.decide
  exact ⟨_,hF,fun i => by rw [eF,decide_eq_true_iff]⟩

theorem eq [DecidableEq B] {g : ι → B} (hf : Track s f) (hg : Track s g) :
    Decides s (fun i => f i = g i) :=
  (hf.pair hg).predicate (h := fun x : B × B => x.1 = x.2) Primrec.eq

theorem isTrue {b : ι → Bool} (h : Track s b) : Decides s (fun i => b i = true) := h.eq (const _)

section Arithmetic
variable {x y : ι → ℕ}

theorem succ (h : Track s x) : Track s (fun i => x i + 1) := h.map Primrec.succ
theorem add (h : Track s x) (k : Track s y) : Track s (fun i => x i + y i) := h.app k Primrec.nat_add
theorem sub (h : Track s x) (k : Track s y) : Track s (fun i => x i - y i) := h.app k Primrec.nat_sub
theorem mul (h : Track s x) (k : Track s y) : Track s (fun i => x i * y i) := h.app k Primrec.nat_mul
theorem div (h : Track s x) (k : Track s y) : Track s (fun i => x i / y i) := h.app k Primrec.nat_div
theorem mod (h : Track s x) (k : Track s y) : Track s (fun i => x i % y i) := h.app k Primrec.nat_mod
theorem pow (h : Track s x) (k : Track s y) : Track s (fun i => x i ^ y i) :=
  h.app k (Primrec₂.unpaired'.mp Nat.Primrec.pow)
theorem max (h : Track s x) (k : Track s y) : Track s (fun i => Max.max (x i) (y i)) :=
  h.app k Primrec.nat_max
theorem le (h : Track s x) (k : Track s y) : Decides s (fun i => x i ≤ y i) :=
  (h.pair k).predicate (h := fun p : ℕ × ℕ => p.1 ≤ p.2) Primrec.nat_le
theorem lt (h : Track s x) (k : Track s y) : Decides s (fun i => x i < y i) :=
  (h.pair k).predicate (h := fun p : ℕ × ℕ => p.1 < p.2) Primrec.nat_lt
theorem pack (h : Track s x) (k : Track s y) : Track s (fun i => Nat.pair (x i) (y i)) :=
  h.app k Primrec₂.natPair
theorem unpair (h : Track s x) : Track s (fun i => (x i).unpair) := h.map Primrec.unpair

end Arithmetic

theorem lift {U : ι → Type} (x : ∀ i, U i → C) (h : Track s f) :
    Track (fun z : Σ i, U i => (s z.1,x z.1 z.2)) (fun z => f z.1) := by
  obtain ⟨F,hF,eF⟩ := h
  exact ⟨_, hF.comp Primrec.fst,fun i => eF _⟩

theorem arg {U : ι → Type} (s : ι → A) (x : ∀ i, U i → B) :
    Track (fun z : Σ i, U i => (s z.1,x z.1 z.2)) (fun z => x z.1 z.2) :=
  ⟨_, Primrec.snd,fun _ => rfl⟩

theorem subdomain (P : ι → Prop) (h : Track s f) :
    Track (fun i : Subtype P => s i.val) (fun i => f i.val) := by
  obtain ⟨F,hF,eF⟩ := h
  exact ⟨_,hF,fun i => eF _⟩

end Track

namespace Decides

theorem bool [DecidablePred P] (h : Decides s P) : Track s (fun i => decide (P i)) := by
  obtain ⟨F,hF,eF⟩ := h
  exact ⟨_,hF,fun i => by rw [Bool.eq_iff_iff, eF,decide_eq_true_iff]⟩

theorem congr (h : Decides s P) (he : ∀ i, P i ↔ Q i) : Decides s Q :=
  funext (fun i => propext (he i)) ▸ h

theorem pull (h : Decides s P) {u : κ → ι} (hu : Track t (fun j => s (u j))) :
    Decides t (fun j => P (u j)) := by
  classical
  exact (h.bool.pull hu).isTrue.congr (fun _ => decide_eq_true_iff)

theorem and (h : Decides s P) (k : Decides s Q) : Decides s (fun i => P i ∧ Q i) := by
  classical
  exact (h.bool.app k.bool (Primrec.dom_bool₂ Bool.and)).isTrue.congr (by simp)

theorem or (h : Decides s P) (k : Decides s Q) : Decides s (fun i => P i ∨ Q i) := by
  classical
  exact (h.bool.app k.bool (Primrec.dom_bool₂ Bool.or)).isTrue.congr (by simp)

theorem not (h : Decides s P) : Decides s (fun i => ¬ P i) := by
  classical
  exact (h.bool.map (Primrec.dom_bool Bool.not)).isTrue.congr (by simp)

theorem ite [DecidablePred P] {g : ι → B} (h : Decides s P) (hf : Track s f) (hg : Track s g) :
    Track s (fun i => if P i then f i else g i) := by
  obtain ⟨c,hc,ec⟩ := h.bool
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨G,hG,eG⟩ := hg
  exact ⟨_, Primrec.cond hc hF hG,fun i => by
    rw [ec,eF,eG]; by_cases hi : P i <;> simp [hi]⟩

theorem split (h : Decides s P)
    (hp : Track (fun i : Subtype P => s i.1) (fun i => f i.1))
    (hn : Track (fun i : {i // ¬ P i} => s i.1) (fun i => f i.1)) : Track s f := by
  classical
  obtain ⟨c,hc,ec⟩ := h.bool
  obtain ⟨F,hF,eF⟩ := hp
  obtain ⟨G,hG,eG⟩ := hn
  refine ⟨_, Primrec.cond hc hF hG,fun i => ?_⟩
  rw [ec]
  by_cases hi : P i
  · simp only [decide_eq_true hi, Bool.cond_true]
    exact eF ⟨i,hi⟩
  · simp only [decide_eq_false hi, Bool.cond_false]
    exact eG ⟨i,hi⟩

end Decides
end QuantumCapacity.Effective
