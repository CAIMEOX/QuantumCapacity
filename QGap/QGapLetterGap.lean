import QGapLetterCharge
import QGapPerfectDense

/-! The lower bound and the universal upper bound use the same finite
alphabet, signal families and single-letter real-valued fee. -/
open QGap.Letter QGap.Resampling QGap.Readback QGap.Perfect QGap.Activity
open scoped Classical
noncomputable section
namespace QGap.Small.Plan

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable (a : Plan) {H : ℕ} {V G I T : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [Fintype T]
  [LinearOrder ((V × Fin H) × G)] [NeZero H] (hdim : Fintype.card G = a.d)

local instance (priority := high) joinEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

variable (M : a.Code H) (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (π : Action V G)
    (s : MatrixEntropy (((V × Fin H) × G) ⊕ ((V × Fin H) × G)))
    (hs : ∀ B, s.bits B = QGapCompiler.bits (QGapCompiler.vn B))
    (hH : a.packing ≤ H) (hm : a.HashOK M)

include hs hH

include hm in
theorem yes_ideal (h : QGap.Readback.rejection W test μ π = 0) :
    let d := a.letters hdim M W test μ
    ∃ P : Law (V → a.Alpha H W test μ),
      (Fintype.card V : ℝ)*((a.baseline H:ℝ)-a.gap H/8) ≤ d.score a P := by
  let d := a.letters hdim M W test μ
  obtain ⟨c,hc,hr,hh⟩ := a.yes_dense hdim M W test μ π s hs hH hm h
  exact ⟨push (a.packedExperiment W π c).P (a.encode W test μ π c hc),
    hh.trans_eq (d.score_push a (a.packedExperiment W π c)
      (a.encode W test μ π c hc) hr rfl rfl s hs).symm⟩

theorem no_ideal (P : Law (V → a.Alpha H W test μ)) (hf : a.Fits W)
    (hno : ∀ p : Action (V × Fin H) G, (a.g:ℝ) ≤ QGap.Readback.rejection W test μ p) :
    (a.letters hdim M W test μ).score a P < Fintype.card V*((a.baseline H:ℝ)-a.gap H) := by
  let d := a.letters hdim M W test μ
  exact lt_of_eq_of_lt (d.score_law a s hs P) (a.no_letters hdim M W test μ P hH hf s hno)

#print axioms yes_ideal
#print axioms no_ideal
end QGap.Small.Plan
