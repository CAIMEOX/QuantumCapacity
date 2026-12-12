import QuantumCapacity.Computability.Tests
import QGapPerfectAlphabet

/-! Uniform catalogues of the finite prefixes and the actual transitions
of a word test. The empty prefix exists even in the absence of words. -/
noncomputable section
namespace QuantumCapacity.Effective
open QGap.Readback QGap.Perfect
open scoped Classical

section Fixed
variable {G I : Type} [Numbering G] [Catalogue I] [Fintype I] (W : I → Word G)

def transitions := (items I).flatMap fun i => (W i).inits.map name

omit [Fintype I] in
theorem transitions_iff (n : ℕ) : n ∈ transitions W ↔ ∃ w, Used W w ∧ name w = n := by
  simp only [transitions,List.mem_flatMap,List.mem_map,List.mem_inits,mem_items,true_and,
    List.IsPrefix,Used]
  constructor
  · rintro ⟨i,w,⟨t,ht⟩,hn⟩
    exact ⟨w,⟨i,t,ht.symm⟩,hn⟩
  · rintro ⟨w,⟨i,t,ht⟩,hn⟩
    exact ⟨i,w,⟨t,ht.symm⟩,hn⟩

instance prefixCatalogue : Catalogue ↥(prefixes W) :=
  fromNames _ (name ([] : Word G) :: transitions W) (by
    intro n
    rw [List.mem_cons,transitions_iff]
    constructor
    · rintro (rfl | ⟨w,hw,rfl⟩)
      · exact ⟨⟨[],Finset.mem_insert_self ..⟩,rfl⟩
      · exact ⟨⟨w,mem_prefixes hw⟩,rfl⟩
    · rintro ⟨⟨w,hw⟩,rfl⟩
      rcases Finset.mem_insert.mp hw with rfl | h
      · exact Or.inl rfl
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨t,ht⟩ := (List.mem_inits ..).mp (List.mem_toFinset.mp hi)
      exact Or.inr ⟨w,⟨i,t,ht.symm⟩,rfl⟩)

instance slotNumbering (g : G) : Numbering (Slot W g) where
  name z := name (z.prev,z.pos)
  inj := by
    rintro ⟨w,b,h⟩ ⟨w',b',h'⟩ e
    have he : (w,b) = (w',b') := Numbering.inj e
    cases he
    rfl

abbrev Candidate (W : I → Word G) := ↥(prefixes W) × Bool

def isSlot (g : G) (a : Candidate W) := Used W (a.1.1 ++ [(g,a.2)])

instance slotCatalogue (g : G) : Catalogue (Slot W g) :=
  fromNames _ (filtered (Candidate W) (isSlot W g)) (by
    intro n
    rw [filtered_iff]
    constructor
    · rintro ⟨⟨⟨w,_⟩,b⟩,h,rfl⟩
      exact ⟨⟨w,b,h⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(⟨z.prev,mem_prefixes (used_prev z.active)⟩,z.pos),z.active,rfl⟩)
end Fixed

variable {ι A : Type} [Primcodable A] {s : ι → A}
  {G I : ι → Type} [∀ i, Numbering (G i)] [∀ i, Catalogue (G i)]
  [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)] [∀ i, Fintype (I i)]
  {W : ∀ i, I i → Word (G i)} {g : ∀ i, G i}

omit [∀ i, Catalogue (G i)] [∀ i, Numbering (I i)] [∀ i, Catalogue (I i)]
    [∀ i, Fintype (I i)] in
theorem Known.slotPair {x : ∀ i, Slot (W i) (g i)} (h : Known s x) :
    Known s (fun i => ((x i).prev,(x i).pos)) := h.code

structure Vocab (s : ι → A) (W : ∀ i, I i → Word (G i)) : Prop where
  gens : Enum s G
  indices : Enum s I
  word : Known (extend s I) (fun z => W z.1 z.2)

namespace Vocab

omit [∀ i, Fintype (I i)] in
theorem up (h : Vocab s W) (U : ι → Type) [∀ i, Numbering (U i)] :
    Vocab (extend s U) (fun z => W z.1) := by
  refine ⟨h.gens.up U,h.indices.up U,?_⟩
  exact h.word.pull (f := fun z : Σ z : Σ i, U i, I z.1 => ⟨z.1.1,z.2⟩)
    (((outer s U).up _).pair (inner (extend s U) _).code)

omit [∀ i, Fintype (I i)] in
theorem allWords (h : Vocab s W) : Known s W := h.indices.pi h.word

omit [∀ i, Fintype (I i)] in
theorem steps (h : Vocab s W) : Track s (fun i => transitions (W i)) :=
  h.indices.each (fun i a => (W i a).inits.map name) h.word.inits

omit [∀ i, Fintype (I i)] in
theorem used (h : Vocab s W) {w : ∀ i, Word (G i)} (hw : Known s w) :
    Decides s (fun i => Used (W i) (w i)) :=
  (h.steps.mem hw.code).congr (fun i => by simp [transitions_iff,named_eq])

theorem prefs (h : Vocab s W) : Enum s (fun i => ↥(prefixes (W i))) := by
  refine ((Track.const (Encodable.encode ([] : List ℕ))).cons h.steps).dedup.congr fun i => ?_
  unfold prefixCatalogue
  rw [names_from]
  rfl

theorem slots (h : Vocab s W) (hg : Known s g) : Enum s (fun i => Slot (W i) (g i)) := by
  let U := fun i => Candidate (W i)
  have e := h.prefs.prod (Enum.fixed s Bool)
  have v := inner s U
  have test := (h.up U).used (v.fst.val.push ((hg.up U).pair v.snd))
  refine (e.filter (P := fun i => isSlot (W i) (g i)) test).dedup.congr fun i => ?_
  unfold slotCatalogue
  rw [names_from]

theorem tables (h : Vocab s W) {C : ι → Type}
    [∀ i, Numbering (C i)] [∀ i, Catalogue (C i)] (hc : Enum s C) :
    Enum s (fun i => Table (W i) (C i)) := by
  apply h.gens.sigma
  exact ((h.up G).slots (inner s G)).arrow (hc.up G)

theorem paint {C : ι → Type} [∀ i, Numbering (C i)] (h : Vocab s W)
    {f : ∀ i, Paint (W i) (C i)} (hf : Known s f) {w : ∀ i, Word (G i)}
    (hw : Known s w) (hm : ∀ i, w i ∈ prefixes (W i)) :
    Known s (fun i => readPaint (W i) (f i) (w i)) := by
  have hv : Known s (fun i => (⟨w i,hm i⟩ : ↥(prefixes (W i)))) := hw.code
  exact (hf.app h.prefs hv).congr fun i => by simp [readPaint,hm]

theorem report {C : ι → Type} [∀ i, Numbering (C i)] (h : Vocab s W)
    {f : ∀ i, Paint (W i) (C i)} (hf : Known s f) :
    Known s (fun i a => bit (readPaint (W i) (f i) (W i a) = readPaint (W i) (f i) [])) := by
  have left := (h.up I).paint (hf.up I) h.word
    (fun z => mem_prefixes ⟨z.2,[],by simp⟩)
  have right := h.paint hf Known.nil (fun _ => Finset.mem_insert_self ..)
  apply h.indices.pi
  exact ((left.eq (right.up I)).bool.boolName).congr fun i => by simp [bit]

end Vocab

theorem Track.vocab {T : ι → SubgroupTestValue.SubgroupTestData} (h : Track s T) :
    Vocab s (fun i => Source.words (T i)) :=
  ⟨h.generators,h.indices,(h.up _).word (inner s _)⟩

end QuantumCapacity.Effective
end
