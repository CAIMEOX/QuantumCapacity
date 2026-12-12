import QuantumCapacity.Computability.Predicates
import QuantumCapacity.Source.Action

/-! Reading a weighted test from its actual MIPRE encoding. The program
implements precisely the conventions in Source.Action, including ignored
out-of-range generators and failing out-of-range literals. -/
namespace QuantumCapacity.Effective
open SubgroupTestValue
open Source (Gen Row Index Challenge row)
open scoped Classical

variable {ι A : Type} [Primcodable A] {s : ι → A} {T : ι → SubgroupTestData}

namespace Track

theorem testTuple (h : Track s T) : Track s (fun i => SubgroupTestData.equivTuple (T i)) :=
  h.map (Primrec.of_equiv (e := SubgroupTestData.equivTuple))

theorem nGen (h : Track s T) : Track s (fun i => (T i).nGen) := h.testTuple.fst

theorem challenges (h : Track s T) : Track s (fun i => (T i).challenges) := h.testTuple.snd

theorem generators (h : Track s T) : Enum s (fun i => Gen (T i)) := Enum.fin h.nGen.succ

theorem rows (h : Track s T) : Enum s (fun i => Row (T i)) := Enum.fin h.challenges.length

theorem challenge (h : Track s T) {a : ∀ i, Row (T i)} (ha : Known s a) :
    Track s (fun i => row (T i) (a i)) :=
  h.challenges.readAt ha.fin (0,[],[]) (fun i => (a i).isLt)

theorem indices (h : Track s T) : Enum s (fun i => Index (T i)) := by
  let V := fun i => Row (T i)
  apply h.rows.sigma
  exact Enum.fin ((h.up V).challenge (inner s V)).snd.fst.length

private def letters (n : ℕ) (a : Letter) : List ℕ :=
  if a.1 < n then [Nat.pair a.1 (Encodable.encode (!a.2))] else []

private theorem wordNames (n : ℕ) (w : Word) :
    (w.map (letters n)).flatten = (Source.extend (Words.normalize n w)).map name := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨g,b⟩ := l
    rw [List.map_cons,List.flatten_cons,ih]
    by_cases h : g < n
    · simp only [letters, h, ite_true, Words.normalize, dite_eq_left, Source.extend, List.map_cons]
      rfl
    · simp [letters,h,Words.normalize]

theorem normalize {n : ι → ℕ} {w : ι → Word} (h : Track s n) (hw : Track s w) :
    Known s (fun i => Source.extend (Words.normalize (n i) (w i))) := by
  have a := second Letter s
  have H := hw.listMap (fun i => letters (n i))
    ((a.fst.lt (h.weaken Letter)).ite
      ((a.fst.pack (a.snd.map (Primrec.dom_bool Bool.not)).encode).cons (const [])) (const []))
  exact (H.flatten.congr (h := fun i => (Source.extend (Words.normalize (n i) (w i))).map name)
    (fun i => wordNames _ _)).encode

theorem word (h : Track s T) {a : ∀ i, Index (T i)} (ha : Known s a) :
    Known s (fun i => Source.words (T i) (a i)) := by
  have hrow := h.challenge ha.sigmaFst
  exact h.nGen.normalize (hrow.snd.fst.readAt ha.sigmaSnd.fin [] (fun i => (a i).2.isLt))

theorem wordLength (h : Track s T) :
    Track s (fun i => QGap.Readback.totalLength (Source.words (T i))) := by
  let V := fun i => Index (T i)
  apply h.indices.addUp
  exact ((h.up V).word (inner s V)).list_length

theorem formula (h : Track s T) {a : ∀ i, Row (T i)} (ha : Known s a)
    {b : ∀ i, Index (T i) → Bool} (hb : Known s b) :
    Decides s (fun i => Source.test (T i) (a i) (b i)) := by
  have hh := h.challenge ha
  unfold Source.test
  apply hh.snd.snd.someIn
  apply (second (List Letter) s).allIn
  have lit := second Letter (fun z : ι × List Letter => (s z.1,z.2))
  have len := (hh.snd.fst.length.weaken (List Letter)).weaken Letter
  let P := fun z : (ι × List Letter) × Letter =>
    z.2.1 < (row (T z.1.1) (a z.1.1)).2.1.length
  apply (lit.fst.lt len).guard
  have hr := ((ha.weaken (List Letter)).weaken Letter).subdomain P
  have hI := ((h.indices.weaken (List Letter)).weaken Letter).subdomain P
  have hf := ((hb.weaken (List Letter)).weaken Letter).subdomain P
  have hi : Known (fun j : Subtype P => ((s j.1.1.1,j.1.1.2),j.1.2))
      (fun j => (⟨j.1.2.1,j.2⟩ : Fin (row (T j.1.1.1) (a j.1.1.1)).2.1.length)) :=
    lit.fst.subdomain P
  exact (hf.app hI (hr.sigma (V := fun j x => Fin (row (T j.1.1.1) x).2.1.length)
    hi)).bool.eq (lit.snd.subdomain P)

theorem positiveWeight (h : Track s T) (hT : ∀ i, 0 < (T i).totalWeight)
    {a : ∀ i, Row (T i)} (ha : Known s a) :
    Decides s (fun i => 0 < (Source.law (T i) (hT i)).mass (a i)) := by
  refine ((Track.const 0).lt (h.challenge ha).fst).congr fun i => ?_
  have hpos : (0:ℝ) < (T i).totalWeight := by exact_mod_cast hT i
  simp [Source.law,lt_div_iff₀ hpos]

end Track
end QuantumCapacity.Effective
