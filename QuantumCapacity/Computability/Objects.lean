import QuantumCapacity.Computability.Catalogue

/-! Uniform operations on the numbered finite objects. Unlike ordinary
computability on a single fixed finite type, the alphabet of each input
can have a different size. -/
namespace QuantumCapacity.Effective

open Encodable
open scoped Classical
variable {ι κ A D : Type} [Primcodable A] [Primcodable D] {s : ι → A} {t : κ → D}

def Known (s : ι → A) {U : ι → Type} [∀ i, Numbering (U i)] (x : ∀ i, U i) : Prop :=
  Track s (fun i => name (x i))

def Enum (s : ι → A) (U : ι → Type) [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] : Prop :=
  Track s (fun i => names (U i))

def extend (s : ι → A) (U : ι → Type) [∀ i, Numbering (U i)] (z : Σ i, U i) := (s z.1, name z.2)

variable {U V : ι → Type} [∀ i, Numbering (U i)] [∀ i, Numbering (V i)]
  {x y : ∀ i, U i} {z : ∀ i, V i}

theorem outer (s : ι → A) (U : ι → Type) [∀ i, Numbering (U i)] :
    Track (extend s U) (fun z => s z.1) := ⟨_,Primrec.fst,fun _ => rfl⟩

theorem inner (s : ι → A) (U : ι → Type) [∀ i, Numbering (U i)] :
    Known (extend s U) (fun z => z.2) := ⟨_,Primrec.snd,fun _ => rfl⟩

theorem Track.up {B : Type} [Primcodable B] {f : ι → B} (h : Track s f)
    (V : ι → Type) [∀ i, Numbering (V i)] : Track (extend s V) (fun z => f z.1) :=
  h.pull (u := Sigma.fst) (outer s V)

theorem Decides.up {p : ι → Prop} (h : Decides s p)
    (V : ι → Type) [∀ i, Numbering (V i)] : Decides (extend s V) (fun z => p z.1) :=
  h.pull (u := Sigma.fst) (outer s V)

namespace Known

theorem code (h : Known s x) : Track s (fun i => name (x i)) := h

theorem congr (h : Known s x) (he : ∀ i, x i = y i) : Known s y := funext he ▸ h

theorem pull (h : Known s x) {f : κ → ι} (hf : Track t (fun j => s (f j))) :
    Known t (fun j => x (f j)) := h.code.pull hf

theorem up (h : Known s x) (V : ι → Type) [∀ i, Numbering (V i)] :
    Known (extend s V) (fun z => x z.1) := h.code.up V

theorem subdomain (h : Known s x) (p : ι → Prop) :
    Known (fun i : Subtype p => s i.1) (fun i => x i.1) := h.code.subdomain p

theorem eq (h : Known s x) (k : Known s y) : Decides s (fun i => x i = y i) :=
  (h.code.eq k.code).congr (fun _ => named_eq)

theorem pair (h : Known s x) (k : Known s z) :
    Known s (fun i => (x i,z i)) := h.code.pack k.code

theorem fst {p : ∀ i, U i × V i} (h : Known s p) :
    Known s (fun i => (p i).1) := by
  refine h.code.unpair.fst.congr ?_
  intro i
  change (Nat.pair (name (p i).1) (name (p i).2)).unpair.1 = _
  rw [Nat.unpair_pair]

theorem snd {p : ∀ i, U i × V i} (h : Known s p) :
    Known s (fun i => (p i).2) := by
  refine h.code.unpair.snd.congr ?_
  intro i
  change (Nat.pair (name (p i).1) (name (p i).2)).unpair.2 = _
  rw [Nat.unpair_pair]

theorem sigma {V : ∀ i, U i → Type} [∀ i a, Numbering (V i a)]
    (h : Known s x) {y : ∀ i, V i (x i)} (k : Known s y) :
    Known s (fun i => Sigma.mk (β := V i) (x i) (y i)) := h.code.pack k.code

theorem sigmaFst {V : ∀ i, U i → Type} [∀ i a, Numbering (V i a)]
    {p : ∀ i, Sigma (V i)} (h : Known s p) :
    Known s (fun i => (p i).1) := by
  refine h.code.unpair.fst.congr ?_
  intro i
  change (Nat.pair (name (p i).1) (name (p i).2)).unpair.1 = _
  rw [Nat.unpair_pair]

theorem sigmaSnd {V : ∀ i, U i → Type} [∀ i a, Numbering (V i a)]
    {p : ∀ i, Sigma (V i)} (h : Known s p) :
    Known s (fun i => (p i).2) := by
  refine h.code.unpair.snd.congr ?_
  intro i
  change (Nat.pair (name (p i).1) (name (p i).2)).unpair.2 = _
  rw [Nat.unpair_pair]

theorem val {P : ∀ i, U i → Prop} {a : ∀ i, Subtype (P i)} (h : Known s a) :
    Known s (fun i => (a i).val) := h.code

theorem fin {n : ι → ℕ} {i : ∀ j, Fin (n j)} (h : Known s i) :
    Track s (fun j => (i j).val) := h.code

theorem zval {n : ι → ℕ} [∀ j, NeZero (n j)] {i : ∀ j, ZMod (n j)} (h : Known s i) :
    Track s (fun j => (i j).val) := h.code

theorem bool {b : ι → Bool} (h : Known s b) : Track s b := Track.decode false h.code

theorem list {l : ∀ i, List (U i)} (h : Known s l) :
    Track s (fun i => (l i).map name) := Track.decode [] h.code

theorem list_length {l : ∀ i, List (U i)} (h : Known s l) :
    Track s (fun i => (l i).length) := h.list.length.congr (fun _ => List.length_map _)

theorem pos [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (h : Known s x) (e : Enum s U) : Track s (fun i => ((order (U i)).index (x i)).val) :=
  (Track.index e h.code).congr fun _ => position _

theorem app [∀ i, Catalogue (U i)] {f : ∀ i, U i → V i}
    (h : Known s f) (e : Enum s U) (k : Known s x) : Known s (fun i => f i (x i)) := by
  have ht : Track s (fun i => (items (U i)).map (fun v => name (f i v))) :=
    Track.decode [] h.code
  refine (ht.read (Track.index e k.code) 0).congr fun i => ?_
  rw [names,idx_map Numbering.inj,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_idxOf (mem_items _)]
  rfl

theorem perm [∀ i, Catalogue (U i)] {f : ∀ i, Equiv.Perm (U i)}
    (h : Known s f) (e : Enum s U) (k : Known s x) : Known s (fun i => f i (x i)) :=
  app (f := fun i a => f i a) h.code e k

theorem member [∀ i, Catalogue (U i)] {f : ∀ i, Finset (U i)}
    (h : Known s f) (e : Enum s U) (k : Known s x) : Decides s (fun i => x i ∈ f i) :=
  (app (f := fun i a => decide (a ∈ f i)) h.code e k).bool.isTrue.congr
    (fun _ => decide_eq_true_iff)

end Known

theorem Track.boolName {b : ι → Bool} (h : Track s b) : Known s b := h.encode

theorem Decides.choose {P : ι → Prop} [DecidablePred P] (h : Decides s P)
    (hx : Known s x) (hy : Known s y) : Known s (fun i => if P i then x i else y i) :=
  (h.ite hx.code hy.code).congr fun i => by by_cases hp : P i <;> simp [hp]

namespace Enum

variable [∀ i, Catalogue (U i)]

theorem keys (h : Enum s U) : Track s (fun i => names (U i)) := h

theorem pull (h : Enum s U) {f : κ → ι} (hf : Track t (fun j => s (f j))) :
    Enum t (fun j => U (f j)) := h.keys.pull hf

theorem up (h : Enum s U) (V : ι → Type) [∀ i, Numbering (V i)] :
    Enum (extend s V) (fun z => U z.1) := h.keys.up V

theorem subdomain (h : Enum s U) (p : ι → Prop) :
    Enum (fun i : Subtype p => s i.1) (fun i => U i.1) := h.keys.subdomain p

theorem card [∀ i, Fintype (U i)] (h : Enum s U) :
    Track s (fun i => Fintype.card (U i)) := h.keys.length.congr fun _ => names_length _

theorem fixed (s : ι → A) (B : Type) [Numbering B] [Catalogue B] :
    Enum s (fun _ => B) := Track.const _

theorem fin {n : ι → ℕ} (h : Track s n) : Enum s (fun i => Fin (n i)) :=
  h.range.congr fun _ => (names_fin _).symm

theorem zmod {n : ι → ℕ} [∀ i, NeZero (n i)] (h : Track s n) :
    Enum s (fun i => ZMod (n i)) := h.range.congr fun _ => (names_zmod _).symm

theorem tabulate {C : Type} [Primcodable C] (h : Enum s U) (f : ∀ i, U i → C)
    (hf : Track (extend s U) (fun z => f z.1 z.2)) :
    Track s (fun i => (items (U i)).map (f i)) :=
  Track.tabulate (name := fun _ => name) (fun i => items (U i)) h.keys f hf

theorem each {C : Type} [Primcodable C] (h : Enum s U) (f : ∀ i, U i → List C)
    (hf : Track (extend s U) (fun z => f z.1 z.2)) :
    Track s (fun i => (items (U i)).flatMap (f i)) :=
  Track.each (name := fun _ => name) (fun i => items (U i)) h.keys f hf

theorem pi (h : Enum s U) {f : ∀ i, U i → V i}
    (hf : Known (extend s U) (fun z => f z.1 z.2)) : Known s f :=
  (h.tabulate (fun i a => name (f i a)) hf.code).encode

end Enum
end QuantumCapacity.Effective
