import QGapPerfectDecode
import QGapCompilerHash

/-!
# The joint encoding with concrete spectral entropy in bits

The matrix probe carries the general entropy principles, with its entropy
identified as vn / log 2. The equal-marginal hash estimate supplies the
one-call bound directly, so no continuity premise is used here.
-/
open Finset QGap.Resampling QGap.Readback QGap.Perfect QGap.Letter QGap.Activity
open scoped Classical
noncomputable section
namespace QGap.Small.Plan
variable (a : Plan) {H : ℕ} {V G I T : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [Nonempty G] [Fintype I] [Fintype T] [LinearOrder ((V × Fin H) × G)]
  [NeZero H] (hdim : Fintype.card G = a.d)

local instance (priority := high) denseEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

variable (M : a.Code H) (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (π : Action V G)
    (s : MatrixEntropy (((V × Fin H) × G) ⊕ ((V × Fin H) × G)))
    (hs : ∀ B, s.bits B = QGapCompiler.bits (QGapCompiler.vn B))
    (hH : a.packing ≤ H) (hm : a.HashOK M)

include hs hH hm

theorem yes_dense13 (h : QGap.Readback.rejection W test μ π = 0) :
    let d := a.letters hdim M W test μ
    ∃ c, ∃ hc : Good a.levels W (copies H π) a.k test μ c,
      let e := a.packedExperiment W π c
      let q := a.probe e rfl s.principles
      let enc := a.encode W test μ π c hc
      d.Realizes e enc ∧
      (Fintype.card V : ℝ) * (a.baseline H:ℝ) - Fintype.card V*a.winter H -
        2*a.τ*a.h*(γ a.x)^2*QGapSignals.remainder a.t a.u*
          ((Fintype.card V:ℝ)*H*a.d) ≤
        q.bob (fun w => d.message (enc w)) - q.eve + E e.P q.charge := by
  obtain ⟨_,c,hc⟩ := perfect_packed a.levels W π a.k H test μ h
  refine ⟨c,hc,a.realizes_encode hdim M W test μ π c hc,?_⟩
  simp only [message_encode a hdim M W test μ π c hc]
  exact a.packed_from_call hdim M W π c s.principles QGapCompiler.perfectEntropy
    (QGapCompiler.perfect_agrees s hs)
    (a.packed_oneCall M _ QGapCompiler.certified hH hm)

theorem yes_dense (h : QGap.Readback.rejection W test μ π = 0) :
    let d := a.letters hdim M W test μ
    ∃ c, ∃ hc : Good a.levels W (copies H π) a.k test μ c,
      let e := a.packedExperiment W π c
      let q := a.probe e rfl s.principles
      let enc := a.encode W test μ π c hc
      d.Realizes e enc ∧
      (Fintype.card V : ℝ)*((a.baseline H:ℝ)-a.gap H/8) ≤
        q.bob (fun w => d.message (enc w)) - q.eve + E e.P q.charge := by
  obtain ⟨c,hc,hr,h13⟩ := a.yes_dense13 hdim M W test μ π s hs hH hm h
  exact ⟨c,hc,hr,a.yes_score hH h13⟩

#print axioms yes_dense13
#print axioms yes_dense
#print axioms no_letters
end QGap.Small.Plan
