import QuantumCapacity.Computability.Numbering

/-! Enumeration of the finite label spaces used in the compiler. A
catalogue is built from lists of names with a proved range, so the
inverse chosen in `fromNames` never has to be evaluated by the program. -/
noncomputable section
namespace QuantumCapacity.Effective
open Encodable
open scoped Classical

variable {A B : Type}

section Lists
def allLists (l : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => l.flatMap fun a => (allLists l n).map (a :: ·)

theorem allLists_iff (l : List ℕ) (n : ℕ) (xs : List ℕ) :
    xs ∈ allLists l n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ l := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [allLists]
  | succ n ih =>
    cases xs with
    | nil => simp [allLists]
    | cons x xs =>
      simp only [allLists, List.mem_flatMap, List.mem_map, List.cons.injEq, ih, List.length_cons,
        Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨a,ha,ys,⟨hl,hy⟩,rfl,rfl⟩
        exact ⟨hl,ha,hy⟩
      · rintro ⟨hl,ha,hy⟩
        exact ⟨x,ha,xs,⟨hl,hy⟩,rfl,rfl⟩

theorem allLists_prim : Primrec₂ allLists := by
  have h : Primrec₂ fun l : List ℕ => fun s : ℕ × List (List ℕ) =>
      l.flatMap fun x => s.2.map (x :: ·) := by
    exact (Primrec.list_flatMap Primrec.fst <|
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  refine (Primrec.nat_rec (Primrec.const [[]]) h).of_eq fun l n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [allLists, ih]
end Lists

instance prodCatalogue [Catalogue A] [Numbering A] [Catalogue B] [Numbering B] : Catalogue (A × B) :=
  fromNames _ ((names A).flatMap fun x => (names B).map (Nat.pair x)) (by
    intro n
    simp only [List.mem_flatMap,names_iff,List.mem_map]
    constructor
    · rintro ⟨x,⟨a,rfl⟩,y,⟨b,rfl⟩,rfl⟩
      exact ⟨(a,b),rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩)

instance sumCatalogue [Catalogue A] [Numbering A] [Catalogue B] [Numbering B] : Catalogue (A ⊕ B) :=
  fromNames _ (((names A).map (Nat.pair 0)) ++ ((names B).map (Nat.pair 1))) (by
    intro n
    simp only [List.mem_append,List.mem_map,names_iff]
    constructor
    · rintro (⟨_,⟨a,rfl⟩,rfl⟩|⟨_,⟨b,rfl⟩,rfl⟩)
      · exact ⟨.inl a,rfl⟩
      · exact ⟨.inr b,rfl⟩
    · rintro ⟨(a|b),rfl⟩
      · exact .inl ⟨_,⟨a,rfl⟩,rfl⟩
      · exact .inr ⟨_,⟨b,rfl⟩,rfl⟩)

instance optionCatalogue [Catalogue A] [Numbering A] : Catalogue (Option A) :=
  fromNames _ (0 :: (names A).map Nat.succ) (by
    intro n
    simp only [List.mem_cons,List.mem_map,names_iff]
    constructor
    · rintro (rfl|⟨_,⟨a,rfl⟩,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some a,rfl⟩
    · rintro ⟨(_|a),rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_,⟨a,rfl⟩,rfl⟩)

instance sigmaCatalogue [Catalogue A] [Numbering A] {B : A → Type}
    [∀ a, Catalogue (B a)] [∀ a, Numbering (B a)] : Catalogue (Sigma B) :=
  fromNames _ ((items A).flatMap fun a => (names (B a)).map (Nat.pair (name a))) (by
    intro n
    simp only [List.mem_flatMap,mem_items,true_and,List.mem_map,names_iff]
    constructor
    · rintro ⟨a,_,⟨b,rfl⟩,rfl⟩
      exact ⟨⟨a,b⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨a,_,⟨b,rfl⟩,rfl⟩)

def filtered (A : Type) [Catalogue A] [Numbering A] (P : A → Prop) :=
  ((items A).filter (fun a => decide (P a))).map name

theorem filtered_iff [Catalogue A] [Numbering A] (p : A → Prop) (i : ℕ) :
    i ∈ filtered A p ↔ ∃ a, p a ∧ name a = i := by
  simp [filtered,mem_items]

instance subCatalogue [Catalogue A] [Numbering A] (p : A → Prop) : Catalogue (Subtype p) :=
  fromNames _ (filtered A p) (by
    intro n
    rw [filtered_iff]
    exact ⟨fun ⟨a,h,e⟩ => ⟨⟨a,h⟩,e⟩,fun ⟨x,e⟩ => ⟨x.val,x.property,e⟩⟩)

instance funCatalogue [Catalogue A] [Catalogue B] [Numbering B] : Catalogue (A → B) :=
  fromNames _ ((allLists (names B) (items A).length).map encode) (by
    intro n
    simp only [List.mem_map,allLists_iff,names_iff]
    constructor
    · rintro ⟨l,⟨hl,hm⟩,rfl⟩
      have ha (a : A) : (items A).idxOf a < l.length := by
        rw [hl]; exact List.idxOf_lt_length_iff.mpr (mem_items _)
      choose f hf using fun a => hm _ (List.getElem_mem (ha a))
      refine ⟨f,congrArg encode ?_⟩
      refine List.ext_getElem (by simp [hl]) (fun i h h' => ?_)
      rw [List.getElem_map,hf]
      have hd : (items A).Nodup := (order A).nodup
      simp only [hd.idxOf_getElem]
    · rintro ⟨f,rfl⟩
      refine ⟨(items A).map (fun a => name (f a)), ⟨List.length_map _,?_⟩,rfl⟩
      intro n hn
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hn
      exact ⟨f a,rfl⟩)

instance finsetCatalogue [Catalogue A] [Fintype A] : Catalogue (Finset A) :=
  fromNames _ (names (A → Bool)) (by
    intro n
    rw [names_iff]
    constructor
    · rintro ⟨f,rfl⟩
      refine ⟨Finset.univ.filter (fun a => f a = true),?_⟩
      change name (fun a => decide (a ∈ Finset.univ.filter (fun b => f b = true))) = name f
      exact congrArg name (funext fun a => by simp)
    · rintro ⟨s,rfl⟩
      exact ⟨fun a => decide (a ∈ s),rfl⟩)

instance permCatalogue [Numbering A] [Catalogue A] [Fintype A] : Catalogue (Equiv.Perm A) :=
  fromNames _ (filtered (A → A) Function.Injective) (by
    intro n
    rw [filtered_iff]
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p,p.injective,rfl⟩)

end QuantumCapacity.Effective
end
