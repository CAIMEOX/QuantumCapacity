import QCStrict

/-! The strict gap survives an effective perturbation to positive
definite Choi matrices with *literal* Gaussian rational entries. The
input is just a pair of dimensions minus one and a list of signed
fractions for real and imaginary parts. -/
noncomputable section
namespace QuantumCapacity
open scoped ComplexOrder
open Nat.Partrec

namespace Grid

/-- The rounding algorithm has no residual real sign oracle. -/
theorem round_computable : Primrec round := round_primrec ScalarCode.real_sign

/-- At every legal source input all sizes of the actual query are known
before either of the two promises is used. -/
theorem rationalCompiler :
    ∃ f : Source.Raw → RationalCode × Fraction, Primrec f ∧ ∀ p : Source.Problem,
      let y := f p.val
      (embed y.1).matrix.PosDef ∧
      ∃ N : (embed y.1).System, (embed y.1).Presents N ∧
        (Perfect p.T → y.2.value + 1 < N.quantumCapacity) ∧
        (Sound p.T p.K → N.quantumCapacity + 1 < y.2.value) := by
  obtain ⟨g,hg,he⟩ := primitiveCompiler
  refine ⟨fun i => (round (g i).1,(g i).2),
    (round_computable.comp (Primrec.fst.comp hg)).pair (Primrec.snd.comp hg),fun p => ?_⟩
  obtain ⟨N,hN,high,low⟩ := he p
  obtain ⟨_,_,hd,_,K,hK,hv⟩ := rounded_channel hN
  have h := abs_lt.mp hv
  refine ⟨hd,K,hK,fun hp => ?_,fun hn => ?_⟩
  · change (g p.val).2.value + 1 < K.quantumCapacity
    linarith [high hp]
  · change K.quantumCapacity + 1 < (g p.val).2.value
    linarith [low hn]

/-- Scaling the capacity by grouping equal physical calls lets us
absorb any prescribed finite additive error. -/
theorem no_fixed_error (ε : ℝ) :
    ¬ ∃ f : RationalCode →. Fraction, Partrec f ∧
      ∀ (x : RationalCode) (N : (embed x).System), (embed x).Presents N →
        (embed x).matrix.PosDef → ∃ r ∈ f x, |r.value - N.quantumCapacity| ≤ ε := by
  rintro ⟨f,hf,he⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ε
  obtain ⟨g,hg,hs⟩ := haltingReduction
  choose N hn hp hl using hs
  have hcorrect (c : Code) : (embed (query ((g c).1,k))).matrix.PosDef ∧
      ∃ K : (embed (query ((g c).1,k))).System, (embed (query ((g c).1,k))).Presents K ∧
        |K.quantumCapacity - (N c).quantumCapacity * count k| < 1 := by
    obtain ⟨hd,_,h⟩ := query_correct (hn c) k
    exact ⟨hd,h⟩
  choose K hK hclose using fun c => (hcorrect c).2
  choose r hr ha using fun c => he _ (K c) (hK c) (hcorrect c).1
  have hq := (query_primrec ScalarCode.real_sign).to_comp.comp
    ((Computable.fst.comp hg).pair (Computable.const k))
  have hc : Computable r := (hf.comp hq).of_eq_tot hr
  have ht := Fraction.computable_compareLE.comp (Computable.snd.comp hg)
    (rescale_primrec.to_comp.comp ((Computable.fst.comp hg).pair (Computable.const k)) hc)
  refine MIPRE.halting_undecidable (ComputablePred.computable_iff.mpr ⟨_,ht,?_⟩)
  funext c
  apply propext
  rw [Fraction.compareLE_iff,rescale_value,le_div_iff₀ (by exact_mod_cast count_pos k)]
  have hb := abs_le.mp (ha c)
  have hd := abs_lt.mp (hclose c)
  have hn' : (0:ℝ) < count k := by exact_mod_cast count_pos k
  have hgap : ε + 1 < 2 * (count k : ℝ) := by
    unfold count
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  constructor
  · intro H
    linarith [mul_le_mul_of_nonneg_right (hp c H) hn'.le]
  · intro H
    by_contra hn
    linarith [mul_lt_mul_of_pos_right (hl c hn) hn']

end Grid

theorem QCut.Complete.not_coRE {α : Type} [Primcodable α] {P : α → Prop}
    (hp : QCut.Complete P) : ¬ REPred (fun x => ¬P x) :=
  fun hc => hp.not_decidable (ComputablePred.computable_iff_re_compl_re'.mpr ⟨hp.1,hc⟩)

#print axioms Grid.rationalCompiler
#print axioms Grid.no_fixed_error
end QuantumCapacity
end
