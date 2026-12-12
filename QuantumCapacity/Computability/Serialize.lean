import QuantumCapacity.Computability.Isometry

/-! One finite, row-major Choi input for the ordinary channel. The
listing fixes the order on both sides. We prove that the same table
satisfies the validity promise and has the required operational value. -/
noncomputable section
namespace QuantumCapacity.Effective
open Compiler
open scoped Classical
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 40000
set_option maxHeartbeats 2000000

variable {ι A : Type} [Primcodable A] {s : ι → A}

section Table
variable {U V : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
  [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)]
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Numbering (V i)] [∀ i, Catalogue (V i)]

omit [∀ i, DecidableEq (U i)] [∀ i, DecidableEq (V i)] in
theorem Enum.table (e : Enum s U) (g : Enum s V)
    (f : ∀ i, U i → V i → U i → V i → ScalarCode)
    (h : Track (extend s (fun i => U i × V i × U i × V i))
      (fun z => f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)) :
    Track s (fun i => Serialize.table (order (U i)) (order (V i)) (f i)) := by
  have le : Track s (fun i => (order (U i)).items.length) := e.card.congr fun _ => (Listing.length _).symm
  have lg : Track s (fun i => (order (V i)).items.length) := g.card.congr fun _ => (Listing.length _).symm
  refine Track.pair (le.sub (.const 1)) (Track.pair (lg.sub (.const 1)) ?_)
  let W := fun z : Σ i, U i => V z.1
  let R := fun z : Σ z, W z => U z.1.1
  let T := fun z : Σ z, R z => V z.1.1.1
  let a := extend s U
  let b := extend a W
  let c := extend b R
  have hi := (((inner s U).up W).up R).up T
  have hk := ((inner a W).up R).up T
  have hj := (inner b R).up T
  have hl := inner c T
  have hv := (((outer s U).up W).up R).up T
  have hu := hv.pair (hi.pair (hk.pair (hj.pair hl))).code
  change Track s (fun i => (items (U i)).flatMap fun x => (items (V i)).flatMap fun y =>
    (items (U i)).flatMap fun z => (items (V i)).map (f i x y z))
  apply e.each
  apply (g.up U).each
  apply ((e.up U).up W).each
  apply (((g.up U).up W).up R).tabulate
  exact h.pull (u := fun z : Σ z, T z => ⟨z.1.1.1.1,z.1.1.1.2,z.1.1.2,z.1.2,z.2⟩) hu

theorem Enum.serialize [∀ i, Nonempty (U i)] [∀ i, Nonempty (V i)]
    (e : Enum s U) (g : Enum s V) (N : ∀ i, QIT.Channel (U i) (V i))
    (h : CExpr (extend s (fun i => U i × V i × U i × V i))
      (fun z => Coding.entry (N z.1) z.2.1 z.2.2.2.1 z.2.2.1 z.2.2.2.2)) :
    ∃ x : ι → ChoiCode, Track s x ∧ ∀ i, Supplies (x i) (N i).quantumCapacity := by
  obtain ⟨a,ha,he⟩ := h
  let f := fun i (j : U i) (b : V i) (k : U i) (c : V i) => a ⟨i,j,b,k,c⟩
  exact ⟨_,e.table g f ha, fun i =>
    Serialize.supplies (N i) (order _) (order _) (f i) (fun j b k c => he ⟨i,j,b,k,c⟩)⟩

end Table

section Device
variable {X B E : ι → Type}
  [∀ i, Numbering (X i)] [∀ i, Catalogue (X i)] [∀ i, Fintype (X i)]
  [∀ i, Numbering (B i)] [∀ i, Catalogue (B i)] [∀ i, Fintype (B i)]
  [∀ i, Numbering (E i)] [∀ i, Catalogue (E i)] [∀ i, Fintype (E i)]
  [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (E i)]
  {F : ∀ i, Signals (X i) (B i) (E i)}
  [∀ i, Nonempty (B i)] [∀ i, Nonempty (E i)]

theorem Prepared.serialize (h : Prepared s F) :
    ∃ x : ι → ChoiCode, Track s x ∧ ∀ i,
      Supplies (x i) ((F i).channel (order (X i)).index).quantumCapacity := by
  let U := fun i => In (X i) (B i) (E i)
  let V := fun i => Out (X i) (B i) (E i)
  let W := fun i => U i × V i × U i × V i
  have z := inner s W
  apply h.spaces.domain.serialize h.spaces.codomain (fun i => (F i).channel (order (X i)).index)
  exact (h.up W).entry z.fst z.snd.snd.fst z.snd.fst z.snd.snd.snd

end Device

theorem Input.serialize {p : ι → Source.Problem} [∀ i, Nonempty (p i).Alphabet]
    (h : Input s p) {m : ∀ i, (p i).Hash} (hm : Known s m) :
    ∃ x : ι → ChoiCode, Track s x ∧ ∀ i,
      Supplies (x i) ((p i).capacity (coordinates (p i)) (m i) (bases (p i))) :=
  (h.prepare hm).serialize

#print axioms Input.serialize
end QuantumCapacity.Effective
end
