import QGapPerfectPacking

/-!
# (13) with a one-call entropy bound

This is the same construction as packed13, allowing the more specific
continuity proof for the concrete spectral entropy. A full continuity
theorem for arbitrary pairs of classical-quantum ensembles is optional.
-/
open Finset QGap.Resampling QGap.FlagBridge QGap.FlagBridge.Experiment QGap.Perfect
open QGap.Readback QGap.Activity
open scoped Classical
noncomputable section
namespace QGap.Perfect

def Certified (s : Entropy) : Prop :=
  ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {u γ v : ℝ},
  u ∈ Set.Icc (0:ℝ) 1 → |γ| ≤ 1 → ∀ M : QGapHash.Code I J, QGapHash.cost u γ M < v →
  0 < v → v < 1/2 →
    Fintype.card J - (2*v*Fintype.card J + (1+v)*QGapSignals.bitH (v/(1+v))) ≤ oneCall s u γ M

theorem Winter.asCertified {s : Entropy} (h : Winter s) : Certified s :=
  by intro I J _ _ _ _ u γ v; exact certified s h

end QGap.Perfect

namespace QGap.Small.Plan
variable (a : Plan) {H : ℕ} {V G I T : Type} [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype I] [Fintype T] [LinearOrder ((V × Fin H) × G)]
  (hdim : Fintype.card G = a.d)

local instance (priority := high) packedEquality : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

variable (M : a.Code H) (W : I → Word G) (π : Action V G)
    (c : V × Fin H → Aux I) (laws : Principles (((V × Fin H) × G) ⊕ ((V × Fin H) × G)))
    (s : Entropy) (hs : Agrees s laws)
    (hH : a.packing ≤ H) (hc : a.HashOK M)

theorem packed_oneCall (hw : Certified s) (hH : a.packing ≤ H) (hc : a.HashOK M) :
    a.hash H - a.winter H ≤ oneCall s a.u (γ a.x) M := by
  have hγ : |γ a.x| ≤ 1 := by rw [abs_of_nonneg a.tiny.hγ.le]; nlinarith [a.tiny.hsmall]
  have hu : (a.u:ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(a.pair.2.1.trans a.pair.2.2.1).le,a.pair.2.2.2.1.le.trans (by norm_num)⟩
  simpa only [Fintype.card_fin,winter] using
    hw hu hγ M hc.2 (QGapHash.bound_pos ..) (a.winter_small hH).1

include hs in
theorem packed_from_call (h : a.hash H - a.winter H ≤ oneCall s a.u (γ a.x) M) :
    (Fintype.card V : ℝ) * (a.baseline H:ℝ) - Fintype.card V*a.winter H -
      2*a.τ*a.h*(γ a.x)^2*QGapSignals.remainder a.t a.u*
        ((Fintype.card V:ℝ)*H*a.d) ≤ a.scoreYes hdim M W π c laws := by
  let p := edges (copies H π)
  let tag := semantic W (copies H π) c a.k
  let q := a.probe (experiment a.levels p tag) rfl laws
  let o := a.packingOrder hdim H V
  change _ ≤ q.bob (withRoot (hashAll o M)) - q.eve + E (experiment a.levels p tag).P q.charge
  rw [← q.score_eq]
  apply le_trans _ (signal_loss a.levels p tag q s hs a.pair.2.2.1 a.pair.2.2.2.2.1.le _)
  rw [full_increment a.levels p o M s a.k tag q hs]
  simp only [Fintype.card_prod,Fintype.card_fin,hdim,Nat.cast_mul,baseline,
    Nat.cast_add,q,probe,experiment,levels,QGap.Small.Plan.h]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

include hs hH hc in
theorem guaranteed [Nonempty V] (hw : Certified s)
    (test : T → (I → Bool) → Prop) (μ : Law T) (h : QGap.Readback.rejection W test μ π = 0) :
    ∃ c, Good a.levels W (copies H π) a.k test μ c ∧
      (Fintype.card V : ℝ)*((a.baseline H:ℝ)-a.gap H/8) ≤
        a.scoreYes hdim M W π c laws := by
  obtain ⟨_,c,hc'⟩ := perfect_packed a.levels W π a.k H test μ h
  exact ⟨c,hc',a.yes_score hH (a.packed_from_call hdim M W π c laws s hs
    (a.packed_oneCall M s hw hH hc))⟩

#print axioms packed_from_call
#print axioms guaranteed
end QGap.Small.Plan
