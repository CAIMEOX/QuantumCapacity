import QCCutProgram
import QCHighValid
import QGapOperationalEffective

/-!
Strict lower cuts, including rejection of malformed inputs. Rationality
can be imposed semantically on the value of the supplied expression,
or syntactically by accepting only a table of pairs of signed fractions.
-/
noncomputable section
namespace QuantumCapacity.QCut
open Effective QGapCompiler ScalarCode
open scoped ComplexOrder

theorem check_primitive : PrimrecPred Check := check_primrec real_sign

theorem all_re : REPred (fun p : ChoiCode × Fraction =>
    ∃ N : p.1.System, p.1.Presents N ∧ N.quantumCapacity > p.2.value) := by
  have hv := ChoiCode.valid_primrec.of_eq
    (q := fun x => True ∧ ∃ N, x.Presents N) (by simp)
  exact (lower_cut_re real_sign (P := fun _ => True) hv).of_eq (by simp)

def lowerPosDef (p : ChoiCode × Fraction) : Prop :=
  p.1.matrix.PosDef ∧ ∃ N : p.1.System, p.1.Presents N ∧ N.quantumCapacity > p.2.value

theorem posDef_re : REPred lowerPosDef :=
  lower_cut_re real_sign (P := fun x => x.matrix.PosDef) ChoiCode.posDef_valid_primrec

private theorem re_pull {A B : Type} [Primcodable A] [Primcodable B]
    {P : B → Prop} {f : A → B} (h : REPred P) (hf : Primrec f) :
    REPred (fun i => P (f i)) := by
  unfold REPred at *
  exact h.comp hf.to_comp

theorem literal_re : REPred (fun p : Grid.RationalCode × Fraction =>
    lowerPosDef (Grid.embed p.1, p.2)) := by
  have he : Primrec (fun p : Grid.RationalCode × Fraction => (Grid.embed p.1,p.2)) :=
    (Grid.embed_primrec.comp Primrec.fst).pair Primrec.snd
  exact re_pull posDef_re he

private theorem decide_scalar_eq {ι A : Type} [Primcodable A] {s : ι → A}
    {x y : ι → ℂ} (hx : CExpr s x) (hy : CExpr s y) : Decides s (fun i => x i = y i) := by
  have d := hx.sub hy
  have m := (d.mul d.star).realPart
  exact (RExpr.zero.strictLt m real_sign).not.congr fun i => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, not_lt,
      ← sub_eq_zero, ← Complex.normSq_eq_zero]
    exact ⟨fun h => le_antisymm h (Complex.normSq_nonneg _), Eq.le⟩

abbrev RatList := List (Fraction × Fraction)
abbrev PairIx (x : ChoiCode) := (x.In × x.Out) × (x.In × x.Out)

def RationalWitness (p : ChoiCode × RatList) : Prop :=
  ∀ t : PairIx p.1, p.1.matrix t.1 t.2 = amplitudes p.2 name t

theorem rationalWitness_primrec : PrimrecPred RationalWitness := by
  classical
  let s := (id : ChoiCode × RatList → _)
  have hx := (Track.input s).fst
  have hu := (Enum.fin hx.fst.succ).prod (Enum.fin hx.snd.fst.succ)
  let K := fun p : ChoiCode × RatList => PairIx p.1
  have hm := matrix_expr hx
  have ha := amplitude_expr ((Track.input s).snd.up K) (inner s K)
  have h : Decides s RationalWitness := (hu.prod hu).forall_
    (P := fun p t => p.1.matrix t.1 t.2 = amplitudes p.2 name t)
    (decide_scalar_eq (show CExpr (extend s K) (fun z =>
      z.1.1.matrix z.2.1 z.2.2) from hm) ha)
  exact h.bool.primitive.primrecPred

private theorem decode_rational (z : Fraction × Fraction) : Rational.Pair (decode z) := by
  refine ⟨⟨RatCode.value z.1, ?_⟩, ⟨RatCode.value z.2, ?_⟩⟩ <;>
    simp [decode] <;> simp [Fraction.value, RatCode.value]

theorem rationalWitness_iff (x : ChoiCode) :
    (∃ v : RatList, RationalWitness (x,v)) ↔ ∀ i j, Rational.Pair (x.matrix i j) := by
  constructor
  · rintro ⟨v,hv⟩ i j
    have he : x.matrix i j = amplitudes v name (i,j) := hv (i,j)
    rw [he]
    exact decode_rational _
  · intro hr
    choose f hf using fun t : PairIx x => QGapTable.pair_representable (hr t.1 t.2)
    obtain ⟨v,hv⟩ := list_coordinates name Numbering.inj f
    refine ⟨v,?_⟩
    intro t
    change x.matrix t.1 t.2 = amplitudes v name t
    rw [hv, ← hf t, QGapTable.pairCode_value]
    rfl

/-- This checks the value of every entry, regardless of its scalar syntax.
Both the rational table and the strict lower bound use finite certificates. -/
theorem rational_re : REPred (fun p : ChoiCode × Fraction =>
    p.1.matrix.PosDef ∧ (∀ i j, Rational.Pair (p.1.matrix i j)) ∧
      ∃ N : p.1.System, p.1.Presents N ∧ N.quantumCapacity > p.2.value) := by
  let T := (ChoiCode × Fraction) × RatList × Witness
  have hx : Primrec (fun q : T => q.1.1) := Primrec.fst.comp Primrec.fst
  have hv := ChoiCode.posDef_valid_primrec.comp hx
  have hr := rationalWitness_primrec.comp (hx.pair (Primrec.fst.comp Primrec.snd))
  have hc := check_primitive.comp (f := fun q : T => (q.1, q.2.2))
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  refine (re_project ([], (0,0,[])) (hv.and (hr.and hc))).of_eq fun p => ?_
  constructor
  · rintro ⟨⟨v,c⟩,⟨hp,N,hN⟩,hs,ht⟩
    exact ⟨hp, (rationalWitness_iff p.1).mp ⟨v,hs⟩, N, hN,
      (check_iff hN p.2).mp ⟨c,ht⟩⟩
  · rintro ⟨hp,hs,N,hN,hq⟩
    obtain ⟨v,hv⟩ := (rationalWitness_iff p.1).mpr hs
    obtain ⟨c,hc⟩ := (check_iff hN p.2).mpr hq
    exact ⟨(v,c),⟨hp,N,hN⟩,hv,hc⟩

#print axioms check_primitive
#print axioms all_re
#print axioms posDef_re
#print axioms literal_re
#print axioms rational_re
end QuantumCapacity.QCut
end
