import QuantumCapacity.Computability.Rational
import Mathlib.Data.List.Infix

/-! Evaluation of predicates with bounds and dependent guards. -/
namespace QuantumCapacity.Effective
open scoped Classical
variable {ι A B : Type} [Primcodable A] [Primcodable B] {s : ι → A}
  {P Q : ι → Prop} {l : ι → List B} {U : ι → Type} [∀ i, Numbering (U i)]

theorem Decides.const (p : Prop) : Decides s (fun _ => p) :=
  ⟨_,Primrec.const (decide p),fun _ => decide_eq_true_iff⟩

theorem Decides.imp (h : Decides s P) (k : Decides s Q) : Decides s (fun i => P i → Q i) :=
  (h.not.or k).congr fun _ => by tauto

theorem Decides.subdomain (h : Decides s P) (Q : ι → Prop) :
    Decides (fun i : Subtype Q => s i.1) (fun i => P i.1) :=
  h.pull (u := Subtype.val) ((Track.input s).subdomain Q)

theorem Decides.splitProp (h : Decides s P)
    (hp : Decides (fun i : Subtype P => s i.1) (fun i => Q i.1))
    (hn : Decides (fun i : {i // ¬ P i} => s i.1) (fun i => Q i.1)) : Decides s Q :=
  (h.split (f := fun i => decide (Q i)) hp.bool hn.bool).isTrue.congr fun _ => decide_eq_true_iff

theorem Decides.guard (h : Decides s P) {f : ∀ i, P i → Prop}
    (hp : Decides (fun i : Subtype P => s i.1) (fun i => f i.1 i.2)) :
    Decides s (fun i => ∃ a : P i, f i a) := by
  apply h.splitProp
  · exact hp.congr fun i => ⟨fun hh => ⟨i.2,hh⟩,fun ⟨_,hh⟩ => hh⟩
  · exact (Decides.const False).congr fun i => ⟨False.elim,fun ⟨a,_⟩ => i.2 a⟩

theorem Track.someIn (h : Track s l) {f : ι → B → Prop}
    (hf : Decides (fun z : ι × B => (s z.1,z.2)) (fun z => f z.1 z.2)) :
    Decides s (fun i => ∃ x ∈ l i, f i x) :=
  ((h.listMap (fun i x => decide (f i x)) hf.bool).mem (Track.const true)).congr (by simp)

theorem Track.allIn (h : Track s l) {f : ι → B → Prop}
    (hf : Decides (fun z : ι × B => (s z.1,z.2)) (fun z => f z.1 z.2)) :
    Decides s (fun i => ∀ x ∈ l i, f i x) :=
  (h.someIn (f := fun i x => ¬f i x) hf.not).not.congr (by simp)

theorem Known.weaken {x : ∀ i, U i} (h : Known s x) (B : Type) [Primcodable B] :
    Known (fun z : ι × B => (s z.1,z.2)) (fun z => x z.1) := h.code.weaken B

theorem Enum.weaken [∀ i, Catalogue (U i)] (h : Enum s U) (B : Type) [Primcodable B] :
    Enum (fun z : ι × B => (s z.1,z.2)) (fun z => U z.1) := h.keys.weaken B

theorem Known.cons {x : ∀ i, U i} {l : ∀ i, List (U i)} (h : Known s x) (k : Known s l) :
    Known s (fun i => x i :: l i) := (h.code.cons k.list).encode

theorem Known.nil : Known s (fun i => ([] : List (U i))) :=
  Track.const (Encodable.encode ([] : List ℕ))

theorem Known.push {x : ∀ i, U i} {l : ∀ i, List (U i)} (h : Known s l) (k : Known s x) :
    Known s (fun i => l i ++ [x i]) :=
  ((h.list.concat k.code).congr (h := fun i => (l i ++ [x i]).map name)
    (fun i => by simp)).encode

theorem Track.inits (h : Track s l) : Track s (fun i => (l i).inits) := by
  refine (h.length.succ.range.listMap (fun i n => (l i).take n)
    ((h.weaken ℕ).take (Track.second ℕ s))).congr fun i => ?_
  apply List.ext_getElem
  · simp
  · intro j hj h'
    simp only [List.getElem_map,List.getElem_range,List.getElem_inits]

theorem Known.inits {l : ∀ i, List (U i)} (h : Known s l) :
    Track s (fun i => (l i).inits.map name) := by
  refine (h.list.inits.listMap (fun _ t => Encodable.encode t)
    (Track.second (List ℕ) s).encode).congr fun i => ?_
  rw [List.map_inits,List.map_map]
  rfl

theorem Known.split {x : ∀ i, U i} (h : Decides s P)
    (hp : Known (fun i : Subtype P => s i.1) (fun i => x i.1))
    (hn : Known (fun i : {i // ¬ P i} => s i.1) (fun i => x i.1)) : Known s x :=
  h.split hp.code hn.code

end QuantumCapacity.Effective
