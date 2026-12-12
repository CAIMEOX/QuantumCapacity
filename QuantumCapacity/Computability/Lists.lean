import QuantumCapacity.Computability.Track

/-! Finite iteration, including lists of objects whose types depend on the
instance. The inner program sees the outer input and a single item code. -/
namespace QuantumCapacity.Effective
open Encodable
variable {ι A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
  {s : ι → A} {l : ι → List B} {x : ι → B} {n : ι → ℕ}

namespace Track

theorem length (h : Track s l) : Track s (fun i => (l i).length) := h.map Primrec.list_length

theorem range (h : Track s n) : Track s (fun i => List.range (n i)) := h.map Primrec.list_range

theorem cons (h : Track s x) (h' : Track s l) :
    Track s (fun i => x i :: l i) := h.app h' Primrec.list_cons

theorem append {g : ι → List B} (h : Track s l) (k : Track s g) :
    Track s (fun i => l i ++ g i) := h.app k Primrec.list_append

theorem concat (h : Track s l) (k : Track s x) :
    Track s (fun i => l i ++ [x i]) := h.append (k.cons (const []))

theorem flatten {l : ι → List (List B)} (h : Track s l) :
    Track s (fun i => (l i).flatten) := h.map Primrec.list_flatten

theorem take (h : Track s l) (k : Track s n) :
    Track s (fun i => (l i).take (n i)) := k.app h Primrec.list_take

theorem drop (h : Track s l) (k : Track s n) :
    Track s (fun i => (l i).drop (n i)) := k.app h Primrec.list_drop

theorem reverse (h : Track s l) : Track s (fun i => (l i).reverse) := h.map Primrec.list_reverse

theorem index [DecidableEq B] (h : Track s l) (k : Track s x) :
    Track s (fun i => (l i).idxOf (x i)) := k.app h Primrec.list_idxOf

theorem mem [DecidableEq B] (h : Track s l) (k : Track s x) :
    Decides s (fun i => x i ∈ l i) :=
  ((h.index k).lt h.length).congr fun _ => List.idxOf_lt_length_iff

theorem read (h : Track s l) (k : Track s n) (d : B) :
    Track s (fun i => (l i).getD (n i) d) := h.app k (Primrec.list_getD d)

theorem readAt (h : Track s l) (k : Track s n) (d : B) (hn : ∀ i, n i < (l i).length) :
    Track s (fun i => (l i)[n i]'(hn i)) :=
  (h.read k d).congr fun i => List.getD_eq_getElem _ _ (hn i)

theorem foldl (h : Track s l) {z : ι → C} (hz : Track s z) {f : C → B → C}
    (hf : Primrec₂ f) : Track s (fun i => (l i).foldl f (z i)) := by
  obtain ⟨L,hL,eL⟩ := h
  obtain ⟨Z,hZ,eZ⟩ := hz
  refine ⟨_,Primrec.list_foldl (h := fun _ p => f p.1 p.2) hL hZ
    ((Primrec₂.uncurry.mpr hf).comp Primrec.snd).to₂, fun i => ?_⟩
  rw [eL,eZ]

theorem foldr (h : Track s l) {z : ι → C} (hz : Track s z) {f : B → C → C}
    (hf : Primrec₂ f) : Track s (fun i => (l i).foldr f (z i)) := by
  obtain ⟨L,hL,eL⟩ := h
  obtain ⟨Z,hZ,eZ⟩ := hz
  refine ⟨_,Primrec.list_foldr (h := fun _ p => f p.1 p.2) hL hZ
    ((Primrec₂.uncurry.mpr hf).comp Primrec.snd).to₂, fun i => ?_⟩
  rw [eL,eZ]

theorem dedup [DecidableEq B] (h : Track s l) : Track s (fun i => (l i).dedup) := by
  let step : B → List B → List B := fun x xs =>
    if xs.idxOf x < xs.length then xs else x :: xs
  have hp : Primrec₂ step :=
    (Primrec.ite (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.fst Primrec.snd)
      (Primrec.list_length.comp Primrec.snd)) Primrec.snd
      (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to₂
  refine (h.foldr (const []) hp).congr fun i => ?_
  induction l i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,ih]
    simp only [step,List.idxOf_lt_length_iff,List.mem_dedup,List.dedup_cons]

theorem sum {l : ι → List ℕ} (h : Track s l) : Track s (fun i => (l i).sum) := by
  refine (h.foldr (const 0) Primrec.nat_add).congr fun i => ?_
  induction l i with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem prod {l : ι → List ℕ} (h : Track s l) : Track s (fun i => (l i).prod) := by
  refine (h.foldr (const 1) Primrec.nat_mul).congr fun i => ?_
  induction l i with
  | nil => rfl
  | cons x xs ih => simp [ih]

variable {U : ι → Type} {name : ∀ i, U i → B}

theorem tabulate (items : ∀ i, List (U i)) (hi : Track s (fun i => (items i).map (name i)))
    (f : ∀ i, U i → C)
    (hf : Track (fun z : Σ i, U i => (s z.1, name z.1 z.2)) (fun z => f z.1 z.2)) :
    Track s (fun i => (items i).map (f i)) := by
  obtain ⟨L,hL,eL⟩ := hi
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨_,Primrec.list_map hL hF.to₂, fun i => ?_⟩
  rw [eL,List.map_map]
  exact List.map_congr_left fun x _ => eF ⟨i,x⟩

theorem each (items : ∀ i, List (U i)) (hi : Track s (fun i => (items i).map (name i)))
    (f : ∀ i, U i → List C)
    (hf : Track (fun z : Σ i, U i => (s z.1, name z.1 z.2)) (fun z => f z.1 z.2)) :
    Track s (fun i => (items i).flatMap (f i)) := by
  refine (tabulate items hi f hf).flatten.congr fun i => ?_
  exact (List.flatMap_def ..).symm

theorem listMap (h : Track s l) (f : ι → B → C)
    (hf : Track (fun z : ι × B => (s z.1,z.2)) (fun z => f z.1 z.2)) :
    Track s (fun i => (l i).map (f i)) := by
  obtain ⟨L,hL,eL⟩ := h
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨_, Primrec.list_map hL hF.to₂, fun i => ?_⟩
  rw [eL]
  exact List.map_congr_left fun x _ => eF (i,x)

theorem weaken (B : Type) [Primcodable B] {x : ι → C} (hx : Track s x) :
    Track (fun z : ι × B => (s z.1,z.2)) (fun z => x z.1) := by
  obtain ⟨F,hF,eF⟩ := hx
  exact ⟨_, hF.comp Primrec.fst,fun i => eF _⟩

theorem second (B : Type) [Primcodable B] (s : ι → A) :
    Track (fun z : ι × B => (s z.1,z.2)) (fun z => z.2) := ⟨_, Primrec.snd, fun _ => rfl⟩

end Track
end QuantumCapacity.Effective
