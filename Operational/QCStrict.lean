import QCCutProgramFull
import QGapOperationalFixed
import QGapOperationalFormat
import QuantumCapacity.Noncomputability
import Mathlib.Computability.Reduce

/-!
# Strict cuts of the operational quantum capacity

The input of the strongest version is a pair of dimensions minus one,
a list of signed rational pairs in row-major order, and a rational cut.
Malformed data and non-positive-definite matrices do not belong to the
strict cut. No solver is required to halt outside its promise.

The operational theorem used in this module is the effective
QuantumCapacity.haltingReduction. Its uniformity includes all orderings
needed by the compiler. In particular we never extract a program from
the mere existence of a channel for each individual input.
-/
noncomputable section
open scoped ComplexOrder
open HaltingGameValue
open Nat.Partrec (Code)

namespace QuantumCapacity

/-- No precision argument, and an explicit table of rational pairs.
A program is only required to return on legal strictly positive inputs. -/
theorem fixed_rational_impossible : ¬ Grid.FixedApproximation :=
  fun h => not_uniform (Grid.uniform_of_fixed ScalarCode.real_sign h)

/-- One computable map to positive definite rational Choi tables with
a strict margin exceeding one bit on each side of its specified cut. -/
theorem positive_rational_reduction :
    ∃ f : Code → Grid.RationalCode × Fraction, Computable f ∧ ∀ e,
      let x := Grid.embed (f e).1
      x.matrix.PosDef ∧ (∀ i j, QGapCompiler.Rational.Pair (x.matrix i j)) ∧
      ∃ N : x.System, x.Presents N ∧
        (HaltsOnEmptyInput e → (f e).2.value + 1 < N.quantumCapacity) ∧
        (¬ HaltsOnEmptyInput e → N.quantumCapacity + 1 < (f e).2.value) := by
  obtain ⟨h,hh,hgap⟩ := haltingReduction
  have hc := (Grid.round_primrec ScalarCode.real_sign).to_comp.comp (Computable.fst.comp hh)
  refine ⟨fun e => (Grid.round (h e).1,(h e).2),hc.pair (Computable.snd.comp hh),?_⟩
  intro e
  obtain ⟨N,hN,hy,hn⟩ := hgap e
  obtain ⟨_,_,hp,hr,K,hK,hd⟩ := Grid.rounded_channel hN
  refine ⟨hp,hr,K,hK,fun e₀ => ?_,fun e₀ => ?_⟩
  · change (h e).2.value + 1 < K.quantumCapacity
    linarith only [hy e₀,(abs_lt.mp hd).1]
  change K.quantumCapacity + 1 < (h e).2.value
  linarith only [hn e₀,(abs_lt.mp hd).2]

namespace QCut

/-- Many-one completeness, with the ordinary quantification over all
recursively enumerable predicates on effectively coded types. -/
def Complete {X : Type} [Primcodable X] (p : X → Prop) : Prop :=
  REPred p ∧ ∀ {Y : Type} [Primcodable Y] (q : Y → Prop), REPred q → ManyOneReducible q p

/-- A reduction to halting is obtained by fixing the input of the
semidecider and ignoring the argument supplied to the resulting code. -/
theorem to_halting {Y : Type} [Primcodable Y] {q : Y → Prop} (h : REPred q) :
    ManyOneReducible q HaltsOnEmptyInput := by
  have hprog := (Partrec.nat_iff.2 h).comp (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hprog)
  refine ⟨fun y => c.curry (Encodable.encode y),
    Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode,?_⟩
  intro y
  rw [HaltsOnEmptyInput,Code.eval_curry,hc]
  simp [Part.assert]

theorem of_halting {X : Type} [Primcodable X] {p : X → Prop} (h : REPred p)
    (hr : ManyOneReducible HaltsOnEmptyInput p) : Complete p :=
  ⟨h,fun _ hq => (to_halting hq).trans hr⟩

def rationalCut (p : Grid.RationalCode × Fraction) : Prop :=
  lowerPosDef (Grid.embed p.1, p.2)

def expressionCut (p : ChoiCode × Fraction) : Prop :=
  ∃ N : p.1.System, p.1.Presents N ∧ N.quantumCapacity > p.2.value

def expressionRationalCut (p : ChoiCode × Fraction) : Prop :=
  p.1.matrix.PosDef ∧ (∀ i j, QGapCompiler.Rational.Pair (p.1.matrix i j)) ∧ expressionCut p

/-- The same computable map works with the rational input format and
with its exact inclusion into the expression format. -/
theorem lower_reductions :
    ∃ f : Code → Grid.RationalCode × Fraction, Computable f ∧ ∀ e,
      let y := (Grid.embed (f e).1,(f e).2)
      (HaltsOnEmptyInput e ↔ rationalCut (f e)) ∧
      (HaltsOnEmptyInput e ↔ expressionCut y) ∧
      (HaltsOnEmptyInput e ↔ expressionRationalCut y) := by
  obtain ⟨f,hf,hh⟩ := positive_rational_reduction
  refine ⟨f,hf,fun e => ?_⟩
  obtain ⟨hp,hr,N,hN,hy,hn⟩ := hh e
  have hx : HaltsOnEmptyInput e ↔ expressionCut (Grid.embed (f e).1, (f e).2) := by
    constructor
    · intro h
      exact ⟨N,hN,show N.quantumCapacity > (f e).2.value by linarith only [hy h]⟩
    rintro ⟨K,hK,hv⟩
    have he : K = N := ChoiCode.Presents.unique hK hN
    subst K
    change N.quantumCapacity > (f e).2.value at hv
    by_contra h
    linarith only [hn h,hv]
  exact ⟨⟨fun h => ⟨hp,hx.mp h⟩,fun h => hx.mpr h.2⟩,hx,
    ⟨fun h => ⟨hp,hr,hx.mp h⟩,fun h => hx.mpr h.2.2⟩⟩

theorem rational_complete : Complete rationalCut := by
  obtain ⟨f,hf,h⟩ := lower_reductions
  exact of_halting literal_re ⟨f,hf,fun e => (h e).1⟩

theorem expression_complete : Complete expressionCut := by
  obtain ⟨f,hf,h⟩ := lower_reductions
  exact of_halting all_re ⟨_,(Grid.embed_primrec.to_comp.comp
    (Computable.fst.comp hf)).pair (Computable.snd.comp hf),fun e => (h e).2.1⟩

theorem expression_rational_complete : Complete expressionRationalCut := by
  obtain ⟨f,hf,h⟩ := lower_reductions
  exact of_halting rational_re ⟨_,(Grid.embed_primrec.to_comp.comp
    (Computable.fst.comp hf)).pair (Computable.snd.comp hf),fun e => (h e).2.2⟩

theorem Complete.not_decidable {X : Type} [Primcodable X] {p : X → Prop}
    (h : Complete p) : ¬ ComputablePred p :=
  fun hp => MIPRE.halting_undecidable (ComputablePred.computable_of_manyOneReducible
    (h.2 HaltsOnEmptyInput MIPRE.halting_re) hp)

end QCut

/-- The strict comparison includes a variable rational threshold.
The first two statements are about numerical approximation. -/
theorem ordinary_capacity_result :
    (¬ UniformApproximation) ∧ (¬ Grid.FixedApproximation) ∧
    QCut.Complete QCut.rationalCut ∧ QCut.Complete QCut.expressionCut ∧
    QCut.Complete QCut.expressionRationalCut :=
  ⟨not_uniform,fixed_rational_impossible,QCut.rational_complete,
   QCut.expression_complete,QCut.expression_rational_complete⟩

#print axioms fixed_rational_impossible
#print axioms positive_rational_reduction
#print axioms QCut.rational_complete
#print axioms QCut.expression_complete
#print axioms QCut.expression_rational_complete
#print axioms ordinary_capacity_result
end QuantumCapacity
end
