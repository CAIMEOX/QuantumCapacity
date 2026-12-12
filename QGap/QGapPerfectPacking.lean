import QGapPerfectIncrement

/-!
# Applying (13) to a perfect finite action

The hash is chosen from the source parameters alone, before the type of
vertices or any action is supplied. The input ordering inside a letter
is shared by every call and depends only on H and the generators.
-/
open Finset QGap.Resampling QGap.FlagBridge QGap.FlagBridge.Experiment QGap.Perfect
open QGap.Readback QGap.Activity
open scoped Classical
noncomputable section
namespace QGap.Small.Plan

variable (a : Plan) {H : ℕ}

def levels : Levels where
  γ := γ a.x
  τ := a.τ
  ρ := ρ a.x
  γ_lo := a.tiny.hγ.le
  γ_hi := by nlinarith only [a.tiny.hsmall]
  τ_lo := a.τ_bounds.1.le
  τ_hi := by
    have h : (γ a.x)^6 ≤ (γ a.x)^2 :=
      pow_le_pow_of_le_one a.tiny.hγ.le (by nlinarith only [a.tiny.hsmall]) (by decide)
    linarith only [h,a.τ_bounds.2,a.tiny.hsmall]
  ρ_lo := a.tiny.hρ
  ρ_hi := by linarith only [a.tiny.hρ,a.tiny.hrho]

abbrev Code (H : ℕ) := QGapHash.Code (Fin (H*a.d)) (Fin (a.hash H))

/-- This predicate uses only one letter of length H*d. -/
def HashOK (M : a.Code H) : Prop :=
  QGapHash.certificate a.u (γ a.x) M < (a.v H)^2 ∧ QGapHash.cost a.u (γ a.x) M < a.v H

theorem fixed_code (hH : a.packing ≤ H) : ∃ M : a.Code H, a.HashOK M := by
  obtain ⟨M,h₁,h₂,_⟩ := a.packed_hash hH
  exact ⟨M,h₁,h₂⟩

abbrev Answers (H : ℕ) (V : Type) := V → QGapHash.Bits (Fin (a.hash H))

theorem answer_card (H : ℕ) (V : Type) [Fintype V] [DecidableEq V] :
    Fintype.card (a.Answers H V) = 2^(Fintype.card V * a.hash H) := by
  simp [Answers,QGapHash.Bits,QGapHash.Bit,ZMod.card,Nat.mul_comm,← pow_mul]

variable {V G I T : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  [Fintype G] [Fintype I] [Fintype T] [LinearOrder ((V × Fin H) × G)]
  (hdim : Fintype.card G = a.d)

def slots (H : ℕ) : Fin (H*a.d) ≃ Fin H × G :=
  Fintype.equivOfCardEq (by simp [hdim])

def packingOrder (H : ℕ) (V : Type) : V × Fin (H*a.d) ≃ (V × Fin H) × G :=
  ((Equiv.refl V).prodCongr (a.slots hdim H)).trans (Equiv.prodAssoc V (Fin H) G).symm

local instance (priority := high) packedEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

variable (M : a.Code H) (W : I → Word G) (π : Action V G)
   (c : V × Fin H → Aux I) (laws : Principles (((V × Fin H) × G) ⊕ ((V × Fin H) × G)))

def packedExperiment := honest a.levels W (copies H π) c a.k

def codeword : (((V × Fin H) × G) → Bool) → a.Answers H V :=
  hashAll (a.packingOrder hdim H V) M

omit [Fintype V] [Nonempty V] [DecidableEq V] [LinearOrder ((V × Fin H) × G)] in
lemma codeword_local (x : ((V × Fin H) × G) → Bool) (v : V) :
    a.codeword hdim M x v = QGapHash.applyCode M (fun i =>
      bitRecode (x ((v,(a.slots hdim H i).1),(a.slots hdim H i).2))) := rfl

def scoreYes :=
  let e := a.packedExperiment W π c
  let q := a.probe e rfl laws
  q.bob (fun w => (roots (labels (copies H π) c w),a.codeword hdim M (e.X w))) -
    q.eve + E e.P q.charge

variable (s : Entropy) (hs : Agrees s laws) (hw : Winter s)
  (hH : a.packing ≤ H) (hc : a.HashOK M)

include hs hw hH hc in
omit [Nonempty V] in
theorem packed13 :
    (Fintype.card V : ℝ) * (a.baseline H:ℝ) - Fintype.card V*a.winter H -
      2*a.τ*a.h*(γ a.x)^2*QGapSignals.remainder a.t a.u*
        ((Fintype.card V:ℝ)*H*a.d) ≤ a.scoreYes hdim M W π c laws := by
  let q := a.probe (a.packedExperiment W π c) rfl laws
  have h13 := score13 a.levels (edges (copies H π)) (a.packingOrder hdim H V) M s a.k
    (semantic W (copies H π) c a.k) q hs hw a.pair.2.2.1 a.pair.2.2.2.2.1.le
    hc.2 (QGapHash.bound_pos ..) (a.winter_small hH).1
  apply le_trans _ h13
  simp only [Fintype.card_prod,Fintype.card_fin,hdim,Nat.cast_mul,baseline,winter,
    Nat.cast_add,q,probe,experiment,levels,h]
  exact le_of_eq (by ring)

variable (test : T → (I → Bool) → Prop) (μ : Law T)

include hs hw hH hc in
theorem perfect_fee (h : QGap.Readback.rejection W test μ π = 0) :
    ∃ c, Good a.levels W (copies H π) a.k test μ c ∧
      (Fintype.card V : ℝ)*((a.baseline H:ℝ)-a.gap H/8) ≤
        a.scoreYes hdim M W π c laws := by
  obtain ⟨_,c,hc'⟩ := perfect_packed a.levels W π a.k H test μ h
  exact ⟨c,hc',a.yes_score hH (a.packed13 hdim M W π c laws s hs hw hH hc)⟩

#print axioms fixed_code
#print axioms packed13
#print axioms perfect_fee
end QGap.Small.Plan
