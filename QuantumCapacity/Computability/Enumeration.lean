import QuantumCapacity.Computability.Objects

/-! Uniform enumeration and bounded quantification. The number of
positions and the finite sort at each position can both vary. -/
namespace QuantumCapacity.Effective
open Encodable
open scoped Classical
variable {ι A : Type} [Primcodable A] {s : ι → A} {U V : ι → Type}
  [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)]
  [∀ i, Numbering (V i)] [∀ i, Catalogue (V i)]

namespace Enum

theorem prod (h : Enum s U) (k : Enum s V) : Enum s (fun i => U i × V i) := by
  have hpair : Primrec₂ fun l r : List ℕ => l.flatMap fun x => r.map (Nat.pair x) :=
    (Primrec.list_flatMap Primrec.fst <|
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  refine (h.keys.app k.keys hpair).dedup.congr fun i => ?_
  unfold prodCatalogue
  rw [names_from]

theorem sum (h : Enum s U) (k : Enum s V) : Enum s (fun i => U i ⊕ V i) := by
  have hp (n : ℕ) : Primrec (fun l : List ℕ => l.map (Nat.pair n)) :=
    Primrec.list_map Primrec.id (Primrec₂.natPair.comp (Primrec.const n) Primrec.snd).to₂
  refine ((h.keys.map (hp 0)).append (k.keys.map (hp 1))).dedup.congr fun _ => ?_
  unfold sumCatalogue
  rw [names_from]

theorem option (h : Enum s U) : Enum s (fun i => Option (U i)) := by
  have hp : Primrec (fun l : List ℕ => l.map Nat.succ) :=
    Primrec.list_map Primrec.id (Primrec.succ.comp Primrec.snd).to₂
  refine ((Track.const 0).cons (h.keys.map hp)).dedup.congr fun _ => ?_
  unfold optionCatalogue
  rw [names_from]

theorem arrow (h : Enum s U) (k : Enum s V) : Enum s (fun i => U i → V i) := by
  have hp : Primrec (fun l : List (List ℕ) => l.map encode) :=
    Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂
  have hl : Track s (fun i => (items (U i)).length) :=
    h.keys.length.congr fun _ => List.length_map _
  refine ((k.keys.app hl allLists_prim).map hp).dedup.congr fun _ => ?_
  unfold funCatalogue
  rw [names_from]

theorem finset [∀ i, Fintype (U i)] (h : Enum s U) : Enum s (fun i => Finset (U i)) := by
  refine (h.arrow (fixed s Bool)).keys.dedup.congr fun _ => ?_
  unfold finsetCatalogue
  symm
  rw [names_from]

theorem sigma (h : Enum s U) {W : ∀ i, U i → Type}
    [∀ i x, Numbering (W i x)] [∀ i x, Catalogue (W i x)]
    (k : Enum (extend s U) (fun z => W z.1 z.2)) :
    Enum s (fun i => Sigma (W i)) := by
  have hp : Primrec₂ fun (n : ℕ) (l : List ℕ) => l.map (Nat.pair n) :=
    (Primrec.list_map Primrec.snd
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  have H := h.each (fun i x => (names (W i x)).map (Nat.pair (name x)))
    ((inner s U).code.app k.keys hp)
  refine H.dedup.congr fun _ => ?_
  unfold sigmaCatalogue
  rw [names_from]

theorem exists_ (h : Enum s U) {P : ∀ i, U i → Prop}
    (hp : Decides (extend s U) (fun z => P z.1 z.2)) :
    Decides s (fun i => ∃ x, P i x) := by
  have hm := h.tabulate (fun i x => decide (P i x)) hp.bool
  refine (hm.mem (Track.const true)).congr (fun i => ?_)
  simp [mem_items]

theorem forall_ (h : Enum s U) {P : ∀ i, U i → Prop}
    (hp : Decides (extend s U) (fun z => P z.1 z.2)) :
    Decides s (fun i => ∀ x, P i x) :=
  (h.exists_ (P := fun i x => ¬P i x) hp.not).not.congr (by simp)

theorem filter (h : Enum s U) {P : ∀ i, U i → Prop}
    (hp : Decides (extend s U) (fun z => P z.1 z.2)) :
    Track s (fun i => filtered (U i) (P i)) := by
  have H := h.each (fun i x => if P i x then [name x] else [])
    (hp.ite ((inner s U).code.cons (Track.const [])) (Track.const []))
  refine H.congr fun i => ?_
  unfold filtered
  induction items (U i) with
  | nil => rfl
  | cons x l ih => by_cases hh : P i x <;> simp [hh,ih]

theorem sub (h : Enum s U) {P : ∀ i, U i → Prop}
    (hp : Decides (extend s U) (fun z => P z.1 z.2)) :
    Enum s (fun i => Subtype (P i)) := by
  refine (h.filter hp).dedup.congr fun _ => ?_
  unfold subCatalogue
  rw [names_from]

theorem perm [∀ i, Fintype (U i)] (h : Enum s U) :
    Enum s (fun i => Equiv.Perm (U i)) := by
  have hfun := h.arrow h
  have he := h.up (fun i => U i → U i)
  have p : Decides (extend s (fun i => U i → U i)) (fun z => Function.Injective z.2) := by
    have hF := inner s (fun i => U i → U i)
    apply Decides.congr (P := fun z => ∀ x y, z.2 x = z.2 y → x = y)
    · apply he.forall_
      let W := fun z : Σ i, U i → U i => U z.1
      let W' := fun z : Σ z, W z => W z.1
      have hd := he.up W
      apply hd.forall_
      have hx := (inner (extend s (fun i => U i → U i)) W).up W'
      have hy := inner (extend (extend s (fun i => U i → U i)) W) W'
      have hf := (hF.up W).up W'
      have hu := hd.up W'
      exact ((((hf.app hu hx).eq (hf.app hu hy)).not).or (hx.eq hy)).congr fun z => by tauto
    · intro z; exact ⟨fun e _ _ => e _ _, fun e _ _ => @e _ _⟩
  refine (hfun.filter (P := fun _ => Function.Injective) p).dedup.congr fun _ => ?_
  unfold permCatalogue
  rw [names_from]

end Enum
end QuantumCapacity.Effective
