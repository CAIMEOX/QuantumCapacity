import QGapPerfectAlphabet

/-!
# The honest joint input is supported on the actual word alphabet

The encoding uses the same seed at the two matched endpoints, possibly
in different physical letters. All labels used by Bob, including the
key and the repeated fixed linear code, agree before push-forward.
-/
open Finset QGap.Resampling QGap.Readback QGap.Perfect QGap.Letter
open QGap.Activity
open scoped Classical
noncomputable section
namespace QGap.Small.Plan

variable (a : Plan) {H : ℕ} {V G I T : Type} [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype I] [Fintype T] [LinearOrder ((V × Fin H) × G)]
  (hdim : Fintype.card G = a.d)

local instance (priority := high) encodeEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

variable (M : a.Code H) (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (π : Action V G) (c : V × Fin H → Aux I)
    (hc : Good a.levels W (copies H π) a.k test μ c)

def encode (hc : Good a.levels W (copies H π) a.k test μ c)
    (w : Inputs (V × Fin H) G a.k) (v : V) : a.Alpha H W test μ :=
  (fun i => ⟨trim W (labels (copies H π) c w) (v,i),by
    intro t ht
    simp only [trim_report,trim_root]
    exact hc.legal w t ht (v,i)⟩,
   fun i => let j := ((v,i.1),i.2)
            (w.2.1 j, w.2.1 ((edges (copies H π)).symm j),
              w.2.2 j, w.2.2 ((edges (copies H π)).symm j)))

include hc in
lemma realizes_encode :
    (a.letters hdim M W test μ).Realizes (a.packedExperiment W π c)
      (a.encode W test μ π c hc) := by
  refine ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,?_,?_⟩
  · intro w v i g
    refine (honest_left a.levels W (copies H π) c a.k w ((v,i),g)).trans ?_
    exact congrArg (fun b => rep b (w.2.2 ((v,i),g)))
      (trim_left W (labels (copies H π) c w) (fun j => (v,j)) i g).symm
  intro w v i g
  refine (honest_right a.levels W (copies H π) c a.k w ((v,i),g)).trans ?_
  exact congrArg (fun b => rep b (w.2.2 ((edges (copies H π)).symm ((v,i),g))))
    (trim_right W (labels (copies H π) c w) (fun j => (v,j)) i g).symm

include hc in
lemma message_encode (w : Inputs (V × Fin H) G a.k) :
    (a.letters hdim M W test μ).message (a.encode W test μ π c hc w) =
      (roots (labels (copies H π) c w),a.codeword hdim M ((a.packedExperiment W π c).X w)) := by
  refine Prod.ext ?_ rfl
  funext i
  exact congrArg Prod.fst (trim_root W (labels (copies H π) c w) i)

instance alphaFintype : Fintype (a.Alpha H W test μ) := by unfold Alpha; infer_instance

def honestLaw (hc : Good a.levels W (copies H π) a.k test μ c) :
    Law (V → a.Alpha H W test μ) :=
  push (a.packedExperiment W π c).P (a.encode W test μ π c hc)

include hc in
lemma letter_nonempty [Nonempty V] : Nonempty (a.Alpha H W test μ) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨a.encode W test μ π c hc (fun _ _ => false, fun _ => false, fun _ => (false,false)) v⟩

theorem empty_excludes [Nonempty V] (h : IsEmpty (a.Alpha H W test μ)) :
    QGap.Readback.rejection W test μ π ≠ 0 := by
  intro he
  obtain ⟨_,c,hc⟩ := perfect_packed a.levels W π a.k H test μ he
  exact not_isEmpty_iff.mpr (a.letter_nonempty W test μ π c hc) h

variable (laws : Principles (((V × Fin H) × G) ⊕ ((V × Fin H) × G)))
    (s : Entropy) (hs : Agrees s laws)
    (hH : a.packing ≤ H) (hm : a.HashOK M)

include hs hH hm in
theorem yes_letters [Nonempty V] (hw : Certified s)
    (h : QGap.Readback.rejection W test μ π = 0) :
    let d := a.letters hdim M W test μ
    ∃ c, ∃ hc : Good a.levels W (copies H π) a.k test μ c,
      let e := a.packedExperiment W π c
      let q := a.probe e rfl laws
      let enc := a.encode W test μ π c hc
      d.Realizes e enc ∧
      (Fintype.card V : ℝ)*((a.baseline H:ℝ)-a.gap H/8) ≤
        q.bob (fun w => d.message (enc w)) - q.eve + E e.P q.charge := by
  obtain ⟨c,hc,he⟩ := a.guaranteed hdim M W π laws s hs hH hm hw test μ h
  refine ⟨c,hc,a.realizes_encode hdim M W test μ π c hc,?_⟩
  simp only [message_encode a hdim M W test μ π c hc]
  exact he

#print axioms realizes_encode
#print axioms message_encode
#print axioms honestLaw
#print axioms empty_excludes
#print axioms yes_letters
end QGap.Small.Plan
