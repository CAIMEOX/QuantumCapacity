import QuantumCapacity.Blocks.Test
import QCCutProgramFull
import QuantumCapacity.Computability.Rows

/-! The mesh and series test are uniformly primitive recursive in the
raw table, rational threshold and block length. No real-valued entropy
evaluation or optimization oracle is used. -/
noncomputable section
namespace QuantumCapacity.Blocks
open Effective QCut
open scoped Classical
set_option maxHeartbeats 900000

variable {ι A : Type} [Primcodable A] {s : ι → A} {x : ι → ChoiCode}
  {r : ι → Fraction} {n d : ι → ℕ}

theorem refEnum (hx : Track s x) (hn : Track s n) : Enum s (fun i => Ref (x i) (n i)) :=
  (Enum.fin hn).arrow (Enum.fin hx.fst.succ)

theorem ixEnum (hx : Track s x) (hn : Track s n) : Enum s (fun i => Ix (x i) (n i)) :=
  (refEnum hx hn).prod (refEnum hx hn)

theorem sizeTrack (hx : Track s x) (hn : Track s n) :
    Track s (fun i => meshSize (x i) (n i)) := by
  have h := (ixEnum hx hn).card
  have e := (refEnum hx hn).card
  exact (((Track.const 12).mul h.succ).mul (h.pow (.const 2))).mul
    (((Track.const 32).mul e).pow (.const 2))

theorem termsTrack (hx : Track s x) (hr : Track s r) (hn : Track s n) :
    Track s (fun i => terms (x i) (r i) (n i)) := by
  have h := (hx.fst.succ.pow hn).mul (hx.snd.fst.succ.pow hn)
  have k := (hn.mul (hr.fst.add hr.snd.fst)).mul (.const 2)
  exact ((Track.const 16).mul (h.add k)).succ

theorem netEnum (hx : Track s x) (hn : Track s n) :
    Enum s (fun i => Net (x i) (n i)) := by
  have h := Enum.fin ((Track.const 2).mul (sizeTrack hx hn)).succ
  exact (ixEnum hx hn).arrow (h.prod h)

theorem coordExpr (hd : Track s d) {u : ∀ i, Axis (d i)} (hu : Known s u) :
    RExpr s (fun i => coord (u i)) :=
  ((RExpr.nat hu.fin).sub (RExpr.nat hd)).div (RExpr.nat hd)

theorem pointExpr (hd : Track s d) {u : ∀ i, Point (d i)} (hu : Known s u) :
    CExpr s (fun i => val (u i)) := by
  refine ((coordExpr hd hu.fst).complex.add
    ((coordExpr hd hu.snd).complex.mul CExpr.imag)).congr fun i => ?_
  exact Complex.re_add_im (val (u i))

variable {w : ∀ i, Net (x i) (n i)}

theorem massExpr (hx : Track s x) (hn : Track s n) (hw : Known s w) :
    RExpr s (fun i => mass (val ∘ w i)) := by
  let U := fun i => Ix (x i) (n i)
  have e := ixEnum hx hn
  have hv := pointExpr ((sizeTrack hx hn).up U) ((hw.up U).app (e.up U) (inner s U))
  unfold mass
  apply RExpr.finiteSum e
  exact (hv.mul hv.star).realPart

theorem pureExpr (hx : Track s x) (hn : Track s n) (hw : Known s w) :
    QCut.MatrixExpr s (fun i => pureM (val ∘ w i)) := by
  let U := fun i => Ix (x i) (n i) × Ix (x i) (n i)
  have e := (ixEnum hx hn).up U
  have hd := (sizeTrack hx hn).up U
  have v := inner s U
  have hl := pointExpr hd ((hw.up U).app e v.fst)
  have hr := pointExpr hd ((hw.up U).app e v.snd)
  exact (hl.mul hr.star).div ((massExpr hx hn hw).up U).complex

theorem scoreExpr (hx : Track s x) (hr : Track s r) (hn : Track s n) (hw : Known s w) :
    RExpr s (fun i => score (x i) (n i) (terms (x i) (r i) (n i)) (val ∘ w i)) := by
  have ea := refEnum hx hn
  have eb := (Enum.fin hn).arrow (Enum.fin hx.snd.fst.succ)
  have h := ((matrix_expr hx).stacked hn).applyChannel (pureExpr hx hn hw) ea
  have hm := termsTrack hx hr hn
  have ht := (h.discarded ea).entropy_expr hm ((Enum.fixed s Unit).prod eb)
  exact ht.sub (h.entropy_expr hm (ea.prod eb))

theorem decidePass (hx : Track s x) (hr : Track s r) (hn : Track s n) :
    Decides s (fun i => Pass (x i) (r i) (n i)) := by
  let U := fun i => Net (x i) (n i)
  have hw := inner s U
  have hm := massExpr (hx.up U) (hn.up U) hw
  have hk := (margin_expr hx hr hn (termsTrack hx hr hn)).up U
  have hv := scoreExpr (hx.up U) (hr.up U) (hn.up U) hw
  apply (netEnum hx hn).exists_
  exact (RExpr.zero.strictLt hm ScalarCode.real_sign).and (hk.strictLt hv ScalarCode.real_sign)

def Seen (x : ChoiCode) (r : Fraction) (b : ℕ) :=
  ∃ n : Fin b, Pass x r (n.val+1)

theorem decideSeen (hx : Track s x) (hr : Track s r) (hn : Track s n) :
    Decides s (fun i => Seen (x i) (r i) (n i)) := by
  let U := fun i => Fin (n i)
  apply (Enum.fin hn).exists_
  exact decidePass (hx.up U) (hr.up U) (inner s U).fin.succ

theorem seen_primrec : PrimrecPred (fun p : ChoiCode × Fraction × ℕ => Seen p.1 p.2.1 p.2.2) := by
  have h := Track.input (id : ChoiCode × Fraction × ℕ → _)
  exact (decideSeen h.fst h.snd.fst h.snd.snd).bool.primitive.primrecPred

end QuantumCapacity.Blocks
end
