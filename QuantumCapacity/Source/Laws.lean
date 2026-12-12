import QuantumCapacity.Source.Ranked

/-! One and the same numbered alphabet gives the two score bounds.
The code is fixed before meeting an action. The upper bound also works
for an arbitrary bad code, without its hash certificate. -/
noncomputable section
namespace QuantumCapacity.Source.Coordinates
open QGap.Small QGap.Readback QGap.Perfect QGap.Resampling
open QuantumCapacity.Entropy
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000

variable {I G T V : Type} [Fintype I] [Fintype G] [Nonempty G] [DecidableEq G]
  [Fintype T] [Fintype V] [DecidableEq V] [Nonempty V]
  {H : ℕ} [NeZero H] [LinearOrder ((V × Fin H) × G)] {a : Plan} {W : I → Word G}
  (test : T → (I → Bool) → Prop) (μ : Law T)
  (o : Coordinates a H W) (M : a.Code H)

local instance (priority := high) lawsDecEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

theorem lower (hH : a.packing ≤ H) (hdim : Fintype.card G = a.d) (hm : a.HashOK M)
    (π : Action V G) (h : rejection W test μ π = 0) :
    ∃ P : Law (V → a.Alpha H W test μ),
      (Fintype.card V : ℝ) * (a.baseline H - a.gap H / 8) ≤ (o.data test μ M).score a P := by
  obtain ⟨_,c,hc⟩ := perfect_packed a.levels W π a.k H test μ h
  let d := o.data test μ M
  let enc := a.encode W test μ π c hc
  let e := o.experiment π c
  let S := matrixEntropy (((V × Fin H) × G) ⊕ ((V × Fin H) × G))
  let q := a.probe e rfl S.principles
  have hS : ∀ B, S.bits B = QGapCompiler.bits (QGapCompiler.vn B) := fun _ => rfl
  have he := d.score_push (N := V) a e enc (o.realized test μ M π c hc) rfl rfl S hS
  refine ⟨QGap.Letter.push e.P enc, ?_⟩
  rw [he]
  simp only [d, enc, honest_message test μ o M π c hc]
  have hs := score13 a.levels (edges (copies H π)) (o.packing V) M QGapCompiler.perfectEntropy
    a.k (o.taggedAction π c) q (agrees _) winter a.pair.2.2.1 a.pair.2.2.2.2.1.le
    hm.2 (QGapHash.bound_pos ..) (a.winter_small hH).1
  apply a.yes_score hH
  refine le_trans ?_ hs
  simp only [Fintype.card_prod, Fintype.card_fin, hdim, Nat.cast_mul, Plan.baseline,
    Plan.winter, Nat.cast_add, q, Plan.probe, QGap.Perfect.experiment, Plan.levels, Plan.h]
  exact le_of_eq (by ring)

theorem upper (hH : a.packing ≤ H) (hf : a.Fits W) (P : Law (V → a.Alpha H W test μ))
    (hno : ∀ p : Action (V × Fin H) G, (a.g:ℝ) ≤ rejection W test μ p) :
    (o.data test μ M).score a P < Fintype.card V * ((a.baseline H:ℝ)-a.gap H) := by
  let d := o.data test μ M
  let e := d.experiment a P
  let S := matrixEntropy (((V × Fin H) × G) ⊕ ((V × Fin H) × G))
  have hS : ∀ B, S.bits B = QGapCompiler.bits (QGapCompiler.vn B) := fun _ => rfl
  have h := d.score_law (N := V) a S hS P
  refine lt_of_eq_of_lt h ?_
  exact a.strict_fee hH W test μ hf.1 hf.2.1 hf.2.2.1
    (by simp : Fintype.card (V × Fin H) = Fintype.card V * H)
    e rfl rfl rfl S (a.fullPaint W test μ)
    (fun x _ => o.decodes test μ M P x)
    (fun x _ => a.check_letter W test μ x)
    (fun x => o.spacing test μ M P hf x)
    (hashAll (o.packing V) M) (a.answer_card H V).le hno

#print axioms lower
#print axioms upper
end QuantumCapacity.Source.Coordinates
end
