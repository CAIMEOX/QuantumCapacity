import QuantumCapacity.Listing
import QuantumCapacity.Computability.Lists
import Mathlib.Data.ZMod.Basic

/-! Numeric names for finite objects. A name can be sparse. A catalogue
specifies a reproducible order by the list of its names, independently
of the order chosen by a Fintype instance. -/
noncomputable section
namespace QuantumCapacity.Effective
open Encodable
open scoped Classical

class Numbering (A : Type) where
  name : A → ℕ
  inj : Function.Injective name

export Numbering (name)

class Catalogue (A : Type) where
  order : Listing A

def order (A : Type) [Catalogue A] := Catalogue.order (A := A)
def items (A : Type) [Catalogue A] := (order A).items
def names (A : Type) [Catalogue A] [Numbering A] := (items A).map name

variable {A B : Type}

theorem named_eq [Numbering A] {x y : A} : name x = name y ↔ x = y := Numbering.inj.eq_iff
theorem mem_items [Catalogue A] (a : A) : a ∈ items A := (order A).full a

theorem names_iff [Catalogue A] [Numbering A] {i : ℕ} :
    i ∈ names A ↔ ∃ a : A, name a = i := by
  simp only [names, List.mem_map, mem_items, true_and]

theorem items_length (A : Type) [Fintype A] [Catalogue A] :
    (items A).length = Fintype.card A := (order A).length

theorem names_length (A : Type) [Fintype A] [Catalogue A] [Numbering A] :
    (names A).length = Fintype.card A := by rw [names,List.length_map,items_length]

theorem idx_map {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B}
    (h : Function.Injective f) (l : List A) (a : A) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.idxOf_cons, h.eq_iff, ih]

theorem position [Numbering A] [Catalogue A] [Fintype A] [DecidableEq A] (a : A) :
    (names A).idxOf (name a) = ((order A).index a).val :=
  idx_map Numbering.inj _ _

theorem map_inj {f : A → B} (hin : Function.Injective f) : Function.Injective (List.map f) := by
  intro l
  induction l with
  | nil => rintro (_|_) <;> simp
  | cons a l ih =>
    rintro (_|⟨b,s⟩)
    · simp
    · simp only [List.map_cons,List.cons.injEq]
      exact fun h => ⟨hin h.1, ih h.2⟩

private theorem inverse_keys [Numbering A] (l : List ℕ)
    (hl : ∀ i, i ∈ l ↔ ∃ a : A, name a = i) :
    ∃ x : Listing A, x.items.map name = l.dedup := by
  have hx (n : {n // n ∈ l.dedup}) : ∃ a : A, name a = n.val :=
    (hl _).mp (List.mem_dedup.mp n.property)
  choose v hv using hx
  let vs := l.dedup.attach.map v
  have he : vs.map name = l.dedup := by
    unfold vs
    rw [List.map_map]
    have h : name ∘ v = fun n => n.val := funext hv
    rw [h]
    simp
  refine ⟨⟨vs, List.Nodup.of_map name (he.symm ▸ l.nodup_dedup),?_⟩,he⟩
  intro a
  have hn : name a ∈ vs.map name := he.symm ▸ List.mem_dedup.mpr ((hl _).mpr ⟨a,rfl⟩)
  obtain ⟨b,hb,hba⟩ := List.mem_map.mp hn
  exact Numbering.inj hba ▸ hb

@[instance_reducible] def fromNames (A : Type) [Numbering A] (l : List ℕ)
    (hl : ∀ i, i ∈ l ↔ ∃ a : A, name a = i) : Catalogue A :=
  ⟨(inverse_keys l hl).choose⟩

theorem names_from [Numbering A] (l : List ℕ)
    (hl : ∀ i, i ∈ l ↔ ∃ a : A, name a = i) :
    @names A (fromNames A l hl) _ = l.dedup := (inverse_keys l hl).choose_spec

instance : Numbering ℕ := ⟨id,Function.injective_id⟩
instance : Numbering Bool := ⟨encode,encode_injective⟩
instance : Numbering Unit := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
instance (n : ℕ) : Numbering (Fin n) := ⟨Fin.val,Fin.val_injective⟩
instance (n : ℕ) [NeZero n] : Numbering (ZMod n) := ⟨ZMod.val,ZMod.val_injective n⟩
instance [Numbering A] [Numbering B] : Numbering (A × B) where
  name x := Nat.pair (name x.1) (name x.2)
  inj := by
    rintro ⟨a,b⟩ ⟨x,y⟩ h
    exact Prod.ext (Numbering.inj (Nat.pair_eq_pair.mp h).1) (Numbering.inj (Nat.pair_eq_pair.mp h).2)
instance [Numbering A] [Numbering B] : Numbering (A ⊕ B) where
  name := Sum.elim (fun a => Nat.pair 0 (name a)) (fun b => Nat.pair 1 (name b))
  inj := by
    intro i j
    cases i <;> cases j <;> simp [Nat.pair_eq_pair,named_eq]
instance [Numbering A] : Numbering (Option A) where
  name := fun x => (x.map (fun a => name a + 1)).getD 0
  inj := by intro x y; cases x <;> cases y <;> simp [named_eq]
instance [Numbering A] : Numbering (List A) :=
  ⟨fun l => encode (l.map name), encode_injective.comp (map_inj Numbering.inj)⟩
instance [Numbering A] (p : A → Prop) : Numbering (Subtype p) :=
  ⟨fun v => name v.val, Numbering.inj.comp Subtype.val_injective⟩
instance [Numbering A] {B : A → Type} [∀ i, Numbering (B i)] : Numbering (Sigma B) where
  name p := Nat.pair (name p.1) (name p.2)
  inj := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have h₁ : a = b := Numbering.inj (Nat.pair_eq_pair.mp h).1
    subst b
    have h₂ : x = y := Numbering.inj (Nat.pair_eq_pair.mp h).2
    exact h₂ ▸ rfl

instance [Catalogue A] [Numbering B] : Numbering (A → B) where
  name f := encode ((items A).map fun x => name (f x))
  inj := by
    intro f g h
    have he := List.map_inj_left.mp (encode_injective h)
    exact funext fun a => Numbering.inj (he a (mem_items a))

instance [Catalogue A] [Numbering A] : Numbering (Equiv.Perm A) :=
  ⟨fun π => name (fun i => π i), fun _ _ h => Equiv.ext (congrFun (Numbering.inj h))⟩

instance [Catalogue A] : Numbering (Finset A) where
  name s := name (fun a => decide (a ∈ s))
  inj := by
    intro s t h
    have h' := Numbering.inj h
    ext a
    simpa using congrFun h' a

instance : Catalogue Bool := ⟨⟨[false,true],by decide,by decide⟩⟩
instance : Catalogue Unit := ⟨⟨[()],by decide,by decide⟩⟩

instance finCatalogue (n : ℕ) : Catalogue (Fin n) := fromNames _ (List.range n) (by
  intro i
  rw [List.mem_range]
  exact ⟨fun h => ⟨⟨i,h⟩,rfl⟩,by rintro ⟨a,rfl⟩; exact a.isLt⟩)

instance zmodCatalogue (n : ℕ) [NeZero n] : Catalogue (ZMod n) := fromNames _ (List.range n) (by
  intro i
  rw [List.mem_range]
  exact ⟨fun h => ⟨↑i,ZMod.val_natCast_of_lt h⟩,by rintro ⟨a,rfl⟩; exact a.val_lt⟩)

theorem names_fin (n : ℕ) : names (Fin n) = List.range n := by
  unfold finCatalogue
  rw [names_from,List.dedup_eq_self.mpr List.nodup_range]

theorem names_zmod (n : ℕ) [NeZero n] : names (ZMod n) = List.range n := by
  unfold zmodCatalogue
  rw [names_from,List.dedup_eq_self.mpr List.nodup_range]

end QuantumCapacity.Effective
end
