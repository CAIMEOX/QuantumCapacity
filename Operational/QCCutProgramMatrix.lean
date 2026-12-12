import QCCutProgramScalar

/-! Evaluation of powers with variable dimension and exponent. A cycle
has one distinguished edge from M and k further edges from T. -/
noncomputable section
namespace QuantumCapacity.QCut
open Effective QGapCompiler Finset

theorem trace_cycle {I : Type} [Fintype I] [DecidableEq I] (M T : Square I) (k : ℕ) :
    (M * T ^ k).trace =
      ∑ p : Fin (k+1) → I, M (p (Fin.last k)) (p 0) *
        ∏ t : Fin k, T (p t.castSucc) (p t.succ) := by
  induction k generalizing M with
  | zero =>
    rw [pow_zero, mul_one]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) I).symm _ _ (fun i => ?_)
    simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1+1) => I)),
      Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, show Fin.last (k+1) = (Fin.last k).succ from rfl,
      Fin.castSucc_zero, Fin.castSucc_succ, mul_assoc]

variable {ι κ A D : Type} [Primcodable A] [Primcodable D] {s : ι → A} {t : κ → D}
    {U : ι → Type} [∀ i, Numbering (U i)]
    {M : ∀ i, Square (U i)}

def MatrixExpr (s : ι → A) {U : ι → Type} [∀ i, Numbering (U i)]
    (M : ∀ i, Square (U i)) : Prop :=
  CExpr (extend s (fun i => U i × U i)) (fun z => M z.1 z.2.1 z.2.2)

namespace MatrixExpr

theorem eval (h : MatrixExpr s M) {f : κ → ι}
    (hf : Track t (fun j => s (f j))) {x y : ∀ j, U (f j)}
    (hx : Known t x) (hy : Known t y) : CExpr t (fun j => M (f j) (x j) (y j)) :=
  Written.pull h (f := fun j => ⟨f j, x j, y j⟩) (hf.pair (hx.pair hy).code)

theorem pull (h : MatrixExpr s M) {f : κ → ι} (hf : Track t (fun j => s (f j))) :
    MatrixExpr t (fun j => M (f j)) :=
  by
    let V := fun j => U (f j) × U (f j)
    exact h.eval (f := fun z : Σ j, V j => f z.1) (hf.up V)
      (inner t V).fst (inner t V).snd

theorem up (h : MatrixExpr s M) (V : ι → Type) [∀ i, Numbering (V i)] :
    MatrixExpr (extend s V) (fun z => M z.1) :=
  h.pull (f := Sigma.fst) (outer s V)

theorem entry (h : MatrixExpr s M) {x y : ∀ i, U i}
    (hx : Known s x) (hy : Known s y) : CExpr s (fun i => M i (x i) (y i)) :=
  h.eval (f := id) (Track.input s) hx hy

variable [∀ i, DecidableEq (U i)]

theorem complement (h : MatrixExpr s M) : MatrixExpr s (fun i => 1 - M i) := by
  have u := inner s (fun i => U i × U i)
  have a : CExpr (extend s (fun i => U i × U i)) (fun z =>
      (1 : Square (U z.1)) z.2.1 z.2.2) :=
    (Written.ite (u.fst.eq u.snd) CExpr.one CExpr.zero).congr
      (fun _ => Matrix.one_apply.symm)
  exact a.sub h

variable [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]
    {k : ι → ℕ} {T : ∀ i, Square (U i)}

theorem tracePow (h : MatrixExpr s M) (g : MatrixExpr s T) (hk : Track s k)
    (e : Enum s U) : CExpr s (fun i => (M i * T i ^ k i).trace) := by
  let P := fun i => Fin (k i + 1) → U i
  let D := fun z : Σ i, P i => Fin (k z.1)
  let en := Enum.fin hk.succ
  have ep : Enum s P := en.arrow e
  have ed : Enum (extend s P) D := Enum.fin (hk.up P)
  have hp := inner s P
  have ht := inner (extend s P) D
  have hz : Known s (fun i => (0 : Fin (k i + 1))) := Track.const 0
  have hl : Known s (fun i => Fin.last (k i)) := hk
  have hc : Known (extend (extend s P) D) (fun z => (z.2 : Fin _).castSucc) := ht.fin
  have hs : Known (extend (extend s P) D) (fun z => (z.2 : Fin _).succ) := ht.fin.succ
  have a := (h.up P).entry (hp.app (en.up P) (hl.up P)) (hp.app (en.up P) (hz.up P))
  have b := ((g.up P).up D).entry ((hp.up D).app ((en.up P).up D) hc)
    ((hp.up D).app ((en.up P).up D) hs)
  have c := CExpr.prod (f := fun z t => T z.1 (z.2 t.castSucc) (z.2 t.succ)) ed b
  exact (CExpr.sum (f := fun i p => M i (p (Fin.last (k i))) (p 0) *
    ∏ t : Fin (k i), T i (p t.castSucc) (p t.succ)) ep (a.mul c)).congr
      (fun i => (trace_cycle _ _ _).symm)

theorem entropy_expr (h : MatrixExpr s M) (hk : Track s k) (e : Enum s U) :
    RExpr s (fun i => entropy (k i) (M i)) := by
  let V := fun i => Fin (k i)
  have ha := (inner s V).fin
  exact RExpr.sumRange (f := fun i n =>
    (M i * (1 - M i) ^ (n + 1)).trace.re / ((n:ℝ)+1)) hk
    (((h.up V).tracePow (h.complement.up V) ha.succ (e.up V)).realPart.div
      ((RExpr.nat ha).add RExpr.one))

end MatrixExpr

end QuantumCapacity.QCut
end
