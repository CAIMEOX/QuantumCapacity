import QCCutProgramChannel
import QCCutAnalysis
import Mathlib.Computability.RE

/-! The witness test is primitive recursive given the sign algorithm on
closed scalar expressions. Its projection is a recursively enumerable
predicate on all raw descriptions. Correctness holds for every actual
channel presentation and every signed rational threshold. -/
noncomputable section
namespace QuantumCapacity.QCut
open Effective ScalarCode

section Tracked
variable {ι A : Type} [Primcodable A] {s : ι → A} {x : ι → ChoiCode}
    {n m : ι → ℕ} {v : ι → List (Fraction × Fraction)} {r : ι → Fraction}

theorem ln2_expr (hm : Track s m) : RExpr s (fun i => ln2 (m i)) := by
  have ht := (inner s (fun i => Fin (m i))).fin
  exact RExpr.sumRange (f := fun _ a => ((1:ℝ)/2)^(a+1) / ((a:ℝ)+1)) hm
    (((RExpr.one.div RExpr.two).pow ht.succ).div ((RExpr.nat ht).add RExpr.one))

theorem margin_expr (hx : Track s x) (hr : Track s r) (hn : Track s n) (hm : Track s m) :
    RExpr s (fun i => margin (x i) (r i) (n i) (m i)) := by
  have hd := (hx.fst.succ.pow hn).mul (hx.snd.fst.succ.pow hn)
  have hb := ((RExpr.nat hn).mul (RExpr.nat (hr.fst.add hr.snd.fst))).mul RExpr.two
  have hc := ((RExpr.nat hd).add hb).div ((RExpr.nat hm).add RExpr.one)
  exact (((RExpr.nat hn).mul (RExpr.fractionValue hr)).mul (ln2_expr hm)).add hc

theorem score_expr (hx : Track s x) (hn : Track s n) (hm : Track s m) (hv : Track s v) :
    RExpr s (fun i => score (x i) (n i) (m i) (amplitudes (v i) name)) := by
  have ea := (Enum.fin hn).arrow (Enum.fin hx.fst.succ)
  have eb := (Enum.fin hn).arrow (Enum.fin hx.snd.fst.succ)
  have hu := pureM_expr hv (ea.prod ea)
  have hw := ((matrix_expr hx).stacked hn).applyChannel hu ea
  have hd := (hw.discarded ea).entropy_expr hm ((Enum.fixed s Unit).prod eb)
  exact hd.sub (hw.entropy_expr hm (ea.prod eb))

theorem accepts_decides (hs : PrimrecPred (fun a : ScalarCode => 0 ≤ (value a).re))
    (hx : Track s x) (hr : Track s r) (hn : Track s n) (hm : Track s m) (hv : Track s v) :
    Decides s (fun i => Accepts (x i) (r i) (n i, m i, v i) name) := by
  have ea := (Enum.fin hn).arrow (Enum.fin hx.fst.succ)
  have hp := RExpr.zero.strictLt (mass_expr hv (ea.prod ea)) hs
  have hq := (margin_expr hx hr hn hm).strictLt (score_expr hx hn hm hv) hs
  exact ((Track.const 0).lt hn).and (((Track.const 0).lt hm).and (hp.and hq))

end Tracked

def Check (p : (ChoiCode × Fraction) × Witness) : Prop :=
  Accepts p.1.1 p.1.2 p.2 name

theorem check_primrec (hs : PrimrecPred (fun a : ScalarCode => 0 ≤ (value a).re)) :
    PrimrecPred Check := by
  classical
  have h := Track.input (id : (ChoiCode × Fraction) × Witness → _)
  have hd : Decides id Check :=
    accepts_decides hs h.fst.fst h.fst.snd h.snd.fst h.snd.snd.fst h.snd.snd.snd
  exact hd.bool.primitive.primrecPred

theorem check_iff {x : ChoiCode} {N : x.System} (hx : x.Presents N) (r : Fraction) :
    (∃ c : Witness, Check ((x,r),c)) ↔ N.quantumCapacity > r.value :=
  (capacity_iff hx r (fun _ => name) (fun _ => Numbering.inj)).symm

/-- Unbounded search over a primitive-recursive certificate type. Every
encoded certificate is reached, even if some natural numbers fail to decode. -/
theorem re_project {A B : Type} [Primcodable A] [Primcodable B] (b : B)
    {P : A × B → Prop} (hP : PrimrecPred P) : REPred (fun a => ∃ c, P (a,c)) := by
  classical
  let read := fun n => (Encodable.decode (α := B) n).getD b
  have hr : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  have hg : Primrec (fun p : A × ℕ => decide (P (p.1, read p.2))) :=
    hP.decide.comp (Primrec.fst.pair (hr.comp Primrec.snd))
  have hsearch : Partrec (fun a : A =>
      Nat.rfind fun n => Part.some (decide (P (a, read n)))) :=
    Partrec.rfind hg.to_comp.partrec
  refine hsearch.dom_re.of_eq fun a => ?_
  constructor
  · intro h
    obtain ⟨n,hn,_⟩ := Nat.rfind_dom.mp h
    exact ⟨read n, of_decide_eq_true (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨c,hc⟩
    refine Nat.rfind_dom.mpr ⟨Encodable.encode c,Part.mem_some_iff.mpr ?_,fun _ => trivial⟩
    exact (decide_eq_true (by simpa [read] using hc)).symm

theorem check_re (hs : PrimrecPred (fun a : ScalarCode => 0 ≤ (value a).re)) :
    REPred (fun p : ChoiCode × Fraction => ∃ c : Witness, Check (p,c)) :=
  re_project (0,0,[]) (check_primrec hs)

/-- A decidable input restriction can be checked in the same search.
The restriction must include existence of a channel on the supplied table. -/
theorem lower_cut_re (hs : PrimrecPred (fun a : ScalarCode => 0 ≤ (value a).re))
    {P : ChoiCode → Prop} (hp : PrimrecPred (fun x : ChoiCode => P x ∧ ∃ N, x.Presents N)) :
    REPred (fun p : ChoiCode × Fraction =>
      P p.1 ∧ ∃ N : p.1.System, p.1.Presents N ∧ N.quantumCapacity > p.2.value) := by
  have hv : PrimrecPred (fun q : (ChoiCode × Fraction) × Witness =>
      P q.1.1 ∧ ∃ N, q.1.1.Presents N) := hp.comp (Primrec.fst.comp Primrec.fst)
  refine (re_project (0,0,[]) (hv.and (check_primrec hs))).of_eq fun p => ?_
  constructor
  · rintro ⟨c, ⟨h, N, hN⟩, hc⟩
    exact ⟨h, N, hN, (check_iff hN p.2).mp ⟨c,hc⟩⟩
  · rintro ⟨h,N,hN,hq⟩
    obtain ⟨c,hc⟩ := (check_iff hN p.2).mpr hq
    exact ⟨c,⟨h,N,hN⟩,hc⟩

#print axioms check_primrec
#print axioms check_iff
#print axioms check_re
#print axioms lower_cut_re
end QuantumCapacity.QCut
end
