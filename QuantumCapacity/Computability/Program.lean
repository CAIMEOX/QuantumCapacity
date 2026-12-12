import QuantumCapacity.Computability.Serialize

/-! The single-channel compiler. A primitive recursive map is total on
all raw inputs, with a mathematical specification on every positive-weight
test and every positive gap denominator. -/
noncomputable section
namespace QuantumCapacity
open Source (Problem Raw)
open scoped Classical
set_option synthInstance.maxSize 30000
set_option maxHeartbeats 1500000

/-- Both margins include the actual capacity offset. The threshold is
part of the output, so it can depend on the test and its gap. -/
def TwoBitGap (p : Problem) (y : ChoiCode × Fraction) : Prop :=
  ∃ N : y.1.System, y.1.Presents N ∧
    (Perfect p.T → y.2.value + 2 ≤ N.quantumCapacity) ∧
    (Sound p.T p.K → N.quantumCapacity + 2 < y.2.value)

namespace Effective

variable {ι A : Type} [Primcodable A] {s : ι → A} {p : ι → Problem}

theorem Input.nonemptyResult [∀ i, Nonempty (p i).Alphabet] (h : Input s p) :
    ∃ y, Track s y ∧ ∀ i, TwoBitGap (p i) (y i) := by
  obtain ⟨m,hm,hgood⟩ := h.chooseHash
  obtain ⟨x,hx,hcap⟩ := h.serialize hm
  obtain ⟨r,hr,hcut⟩ := h.cut.fraction
  refine ⟨_,hx.pair hr,fun i => ?_⟩
  obtain ⟨N,hN,hv⟩ := hcap i
  refine ⟨N,hN,?_,?_⟩
  · intro hp
    change (r i).value + 2 ≤ N.quantumCapacity
    rw [hcut,hv]
    exact (p i).high_value _ _ _ (hgood i) hp
  · intro hn
    change N.quantumCapacity + 2 < (r i).value
    rw [hcut,hv]
    exact (p i).low_value _ _ _ hn

/-- The fixed one-dimensional output needs a cut strictly above two. -/
def emptyResult : ChoiCode × Fraction := (Source.Problem.trivial.1.1,(3,0,0))

theorem emptyResult_gap (p : Problem) (h : ¬ Nonempty p.Alphabet) : TwoBitGap p emptyResult := by
  obtain ⟨N,hN,_⟩ := p.empty_query h
  refine ⟨N,hN,fun hp => False.elim (h (p.nonempty hp)),fun _ => ?_⟩
  have hu := (Coding.weak_converse N).trans N.regularizedCoherentInformation_le_log_card
  change N.quantumCapacity ≤ QIT.log2 (Fintype.card (Fin 1)) at hu
  simp [QIT.log2] at hu
  change N.quantumCapacity + 2 < Fraction.value (3,0,0)
  norm_num [Fraction.value]
  linarith

theorem Input.result (h : Input s p) : ∃ y, Track s y ∧ ∀ i, TwoBitGap (p i) (y i) := by
  let P := fun i => Nonempty (p i).Alphabet
  let : ∀ i : Subtype P, Nonempty (p i.val).Alphabet := fun i => i.property
  obtain ⟨x,hx,he⟩ := (h.subdomain P).nonemptyResult
  refine ⟨fun i => if hi : P i then x ⟨i,hi⟩ else emptyResult,h.hasLetters.split ?_ ?_,?_⟩
  · exact hx.congr fun i => by simp [show P i.1 from i.2]
  · exact (Track.const emptyResult).congr fun i => by simp [show ¬P i.1 from i.2]
  · intro i
    dsimp only
    split
    · next hi => exact he ⟨i,hi⟩
    · next hi => exact emptyResult_gap _ hi

end Effective

/-- Uniform effective version of the two-sided channel construction. -/
theorem primitiveCompiler :
    ∃ f : Raw → ChoiCode × Fraction, Primrec f ∧ ∀ p : Problem, TwoBitGap p (f p.val) := by
  obtain ⟨y,⟨f,hf,he⟩,hy⟩ := Effective.Input.raw.result
  exact ⟨f,hf,fun p => (he p).symm ▸ hy p⟩

theorem TwoBitGap.separates {p : Problem} {y : ChoiCode × Fraction} (h : TwoBitGap p y) :
    Separates p.T p.K ((y.1,0),y.2) := by
  obtain ⟨N,hN,high,low⟩ := h
  refine ⟨N,hN,fun hp => ?_,fun hn => ?_⟩
  · change y.2.value + tolerance 0 ≤ N.quantumCapacity
    norm_num [tolerance]
    linarith [high hp]
  · change N.quantumCapacity + tolerance 0 < y.2.value
    norm_num [tolerance]
    linarith [low hn]

theorem gapCompiler : GapCompiler := by
  obtain ⟨f,hf,he⟩ := primitiveCompiler
  have hp : Primrec (fun i => (((f i).1,0),(f i).2) : Raw → Query) :=
    ((Primrec.fst.comp hf).pair (Primrec.const 0)).pair (Primrec.snd.comp hf)
  exact ⟨_,hp.to_comp,fun T K hw hk =>
    ⟨_,Part.mem_some _,(he ⟨(T,K),hw,hk⟩).separates⟩⟩

#print axioms primitiveCompiler
#print axioms gapCompiler
end QuantumCapacity
end
