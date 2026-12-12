import QGapPerfectEncode

/-!
# Every law on the same word alphabet satisfies the readback hypotheses

The spacing is fixed by Fits. It applies to arbitrary seeds, including
different choices at the two endpoints, without a distributional promise.
-/
open Finset QGap.Resampling QGap.Readback QGap.Perfect QGap.Letter
open QGap.Activity
open scoped Classical
noncomputable section
namespace QGap.Small.Plan

variable (a : Plan) {H : ℕ} {V G I T : Type} [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype I] [Fintype T] [LinearOrder ((V × Fin H) × G)]
  (hdim : Fintype.card G = a.d)

local instance (priority := high) decodeEq : DecidableEq ((V × Fin H) × G) :=
  (inferInstance : LinearOrder ((V × Fin H) × G)).toDecidableEq

variable (M : a.Code H) (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (P : Law (V → a.Alpha H W test μ))

def fullPaint (x : V → a.Alpha H W test μ) (w : Word G) (v : V × Fin H) :=
  a.parse (x v.1) w v.2

omit [LinearOrder ((V × Fin H) × G)] [Fintype V] [DecidableEq V] [Fintype G] in
lemma check_letter (x : V → a.Alpha H W test μ) (t : T) (ht : 0 < μ.mass t) (v : V × Fin H) :
    test t (reported W (a.fullPaint W test μ x) v) := ((x v.1).1 v.2).2 t ht

omit [LinearOrder ((V × Fin H) × G)] in
lemma decode_letter (x : V → a.Alpha H W test μ) :
    let e := (a.letters hdim M W test μ).experiment a P
    Decodes W (a.fullPaint W test μ x) (e.u x) (e.v x) := by
  intro e i j h
  exact rep_decode (a := leftTable W (a.fullPaint W test μ x) i)
    (b := rightTable W (a.fullPaint W test μ x) j)
    (s := ((x i.1.1).2 (i.1.2,i.2)).2.2.1)
    (r := ((x j.1.1).2 (j.1.2,j.2)).2.2.2) h

omit [LinearOrder ((V × Fin H) × G)] in
lemma spacing_letter (hf : a.Fits W) (x : V → a.Alpha H W test μ)
    (i j : (V × Fin H) × G) :
    let e := (a.letters hdim M W test μ).experiment a P
    e.u x i ≠ e.v x j → (a.Δ:ℝ) ≤ |(e.u x i:ℝ) - (e.v x j:ℝ)| :=
  hf.2.2.2 (leftTable W (a.fullPaint W test μ x) i)
    (rightTable W (a.fullPaint W test μ x) j)
    ((x i.1.1).2 (i.1.2,i.2)).2.2.1 ((x j.1.1).2 (j.1.2,j.2)).2.2.2

omit [LinearOrder ((V × Fin H) × G)] in
lemma message_letter (x : V → a.Alpha H W test μ) :
    let d := a.letters hdim M W test μ
    d.message x = (roots (a.fullPaint W test μ x),a.codeword hdim M ((d.experiment a P).X x)) := rfl

theorem positive_pack (hH : a.packing ≤ H) : 0 < H := lt_of_lt_of_le (Nat.succ_pos _) hH

theorem no_letters [Nonempty V] [Nonempty G] [NeZero H]
    (hH : a.packing ≤ H) (hf : a.Fits W)
    (S : MatrixEntropy (((V × Fin H) × G) ⊕ ((V × Fin H) × G)))
    (hno : ∀ p : Action (V × Fin H) G, (a.g:ℝ) ≤ QGap.Readback.rejection W test μ p) :
    let d := a.letters hdim M W test μ
    let e := d.experiment a P
    let q := a.probe e rfl S.principles
    q.bob d.message - q.eve + E e.P q.charge <
        Fintype.card V*((a.baseline H:ℝ)-a.gap H) := by
  let d := a.letters hdim M W test μ
  let e := d.experiment a P
  exact a.strict_fee hH W test μ hdim hf.2.1 hf.2.2.1
    (by simp : Fintype.card (V × Fin H) = Fintype.card V * H)
    e rfl rfl rfl S (a.fullPaint W test μ)
    (fun x _ => a.decode_letter hdim M W test μ P x)
    (fun x _ => a.check_letter W test μ x)
    (fun x => a.spacing_letter hdim M W test μ P hf x)
    (a.codeword hdim M) (a.answer_card H V).le hno

#print axioms decode_letter
#print axioms spacing_letter
#print axioms message_letter
#print axioms no_letters
end QGap.Small.Plan
