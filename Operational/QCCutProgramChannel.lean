import QCCutProgramMatrix

/-! A single row-major Choi table, its tensor powers, the reference-input
state and both marginals are evaluated on the same raw input. -/
noncomputable section
namespace QuantumCapacity.QCut
open Effective QGapCompiler ScalarCode

variable {ι A : Type} [Primcodable A] {s : ι → A} {x : ι → ChoiCode}
    {n : ι → ℕ} {v : ι → List (Fraction × Fraction)}
    {U V R : ι → Type} [∀ i, Numbering (U i)] [∀ i, Numbering (V i)]
    [∀ i, Numbering (R i)]

theorem matrix_expr (hx : Track s x) : MatrixExpr s (fun i => (x i).matrix) := by
  let I := fun i => (x i).In × (x i).Out
  let K := fun i => I i × I i
  have hu := inner s K
  have hr := hu.fst
  have hc := hu.snd
  have ha := hx.fst.succ.up K
  have hb := hx.snd.fst.succ.up K
  have hidx := (((((hr.fst.fin.mul hb).add hr.snd.fin).mul ha).add hc.fst.fin).mul hb).add
    hc.snd.fin
  exact ⟨_, (hx.snd.snd.up K).read hidx 0, fun _ => rfl⟩

theorem amplitude_expr {u : ∀ i, U i} (hv : Track s v) (hu : Known s u) :
    CExpr s (fun i => amplitudes (v i) name (u i)) :=
  ⟨_, (hv.read hu.code ((0,0,0),(0,0,0))).map QGapTable.pairCode_primrec,
    fun _ => QGapTable.pairCode_value _⟩

section Vector
variable [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]

theorem mass_expr (hv : Track s v) (e : Enum s U) :
    RExpr s (fun i => mass (amplitudes (v i) (name : U i → ℕ))) := by
  have h := amplitude_expr (hv.up U) (inner s U)
  exact RExpr.finiteSum (f := fun i a =>
    (amplitudes (v i) name a * star (amplitudes (v i) name a)).re) e
      (h.mul h.star).realPart

theorem pureM_expr (hv : Track s v) (e : Enum s U) :
    MatrixExpr s (fun i => pureM (amplitudes (v i) (name : U i → ℕ))) := by
  let K := fun i => U i × U i
  have h := inner s K
  exact ((amplitude_expr (hv.up K) h.fst).mul (amplitude_expr (hv.up K) h.snd).star).div
    ((mass_expr hv e).up K).complex

end Vector

namespace MatrixExpr

theorem stacked {J : ∀ i, Choi (U i) (V i)} (h : MatrixExpr s J) (hn : Track s n) :
    MatrixExpr s (fun i => stack (fun _ : Fin (n i) => J i)) := by
  let I := fun i => (Fin (n i) → U i) × (Fin (n i) → V i)
  let K := fun i => I i × I i
  let D := fun z : Σ i, K i => Fin (n z.1)
  have hrc := (inner s K).up D
  have ht := inner (extend s K) D
  have en := (Enum.fin hn).up K
  have hr := (hrc.fst.fst.app (en.up D) ht).pair (hrc.fst.snd.app (en.up D) ht)
  have hc := (hrc.snd.fst.app (en.up D) ht).pair (hrc.snd.snd.app (en.up D) ht)
  exact CExpr.prod (f := fun z t => J z.1 (z.2.1.1 t, z.2.1.2 t)
    (z.2.2.1 t, z.2.2.2 t)) en (((h.up K).up D).entry hr hc)

theorem applyChannel [∀ i, Fintype (U i)] [∀ i, Catalogue (U i)]
    {J : ∀ i, Choi (U i) (V i)} {M : ∀ i, Square (R i × U i)}
    (h : MatrixExpr s J) (g : MatrixExpr s M) (e : Enum s U) :
    MatrixExpr s (fun i => act (J i) (M i)) := by
  let I := fun i => R i × V i
  let K := fun i => I i × I i
  let D := fun z : Σ i, K i => U z.1
  let E := fun z : Σ z, D z => U z.1.1
  have hrc := ((inner s K).up D).up E
  have hx := (inner (extend s K) D).up E
  have hy := inner (extend (extend s K) D) E
  have hm := (((g.up K).up D).up E).entry (hrc.fst.fst.pair hx) (hrc.snd.fst.pair hy)
  have hj := (((h.up K).up D).up E).entry (hx.pair hrc.fst.snd) (hy.pair hrc.snd.snd)
  let f := fun (z : Σ i, K i) (x y : U z.1) =>
    M z.1 (z.2.1.1,x) (z.2.2.1,y) * J z.1 (x,z.2.1.2) (y,z.2.2.2)
  exact CExpr.sum (f := fun z x => ∑ y, f z x y) (e.up K)
    (CExpr.sum (f := fun z y => f z.1 z.2 y) ((e.up K).up D) (hm.mul hj))

theorem discarded [∀ i, Fintype (R i)] [∀ i, Catalogue (R i)]
    {M : ∀ i, Square (R i × V i)} (h : MatrixExpr s M) (e : Enum s R) :
    MatrixExpr s (fun i => discard (M i)) := by
  let K := fun i => (Unit × V i) × (Unit × V i)
  let D := fun z : Σ i, K i => R z.1
  have hrc := (inner s K).up D
  have hr := inner (extend s K) D
  exact CExpr.sum (f := fun z r => M z.1 (r,z.2.1.2) (r,z.2.2.2)) (e.up K)
    (((h.up K).up D).entry (hr.pair hrc.fst.snd) (hr.pair hrc.snd.snd))

end MatrixExpr
end QuantumCapacity.QCut
end
