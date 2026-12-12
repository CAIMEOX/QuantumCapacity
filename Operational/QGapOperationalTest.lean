import QGapOperationalFixed
import QGapOperationalSource

/-!
A direct alternative for Source.Problem. Its stronger two-bit margins
already permit rational rounding at the same physical dimensions.
-/
noncomputable section
namespace QuantumCapacity.Source.Problem
open scoped ComplexOrder

variable (p : Problem)

theorem rounded_query [Nonempty p.Alphabet] (r : p.Rank) (m : p.Hash) (b : p.Bases)
    (hm : p.plan.HashOK m) {x : ChoiCode} (hx : Supplies x (p.capacity r m b))
    {t : Fraction} (ht : t.value = (p.cut : ℝ)) :
    let y := Grid.embed (Grid.round x)
    y.matrix.PosDef ∧ (∀ i j, QGapCompiler.Rational.Pair (y.matrix i j)) ∧
      Separates p.T p.K ((y,0),t) := by
  obtain ⟨hp,hr,w,⟨N,hN,hv⟩,hd⟩ := Grid.transfer hx
  refine ⟨hp,hr,N,hN,?_,?_⟩
  · intro y
    change t.value + tolerance 0 ≤ N.quantumCapacity
    rw [ht,hv]
    norm_num [tolerance]
    linarith only [p.high_value r m b hm y, (abs_lt.mp hd).1]
  intro z
  change N.quantumCapacity + tolerance 0 < t.value
  rw [ht,hv]
  norm_num [tolerance]
  linarith only [p.low_value r m b z, (abs_lt.mp hd).2]

theorem rounded_empty_query (h : ¬ Nonempty p.Alphabet) :
    let y := Grid.embed (Grid.round trivial.1.1)
    y.matrix.PosDef ∧ (∀ i j, QGapCompiler.Rational.Pair (y.matrix i j)) ∧
      Separates p.T p.K ((y,0),trivial.2) := by
  obtain ⟨N,hN,_,_⟩ := p.empty_query h
  obtain ⟨_,_,hp,hr,K,hK,hd⟩ := Grid.rounded_channel hN
  refine ⟨hp,hr,K,hK,fun y => False.elim (h (p.nonempty y)),?_⟩
  intro _
  have hu := (Coding.weak_converse N).trans N.regularizedCoherentInformation_le_log_card
  have hu' : N.quantumCapacity ≤ 0 := by
    simpa only [trivial, ChoiCode.Out, Fintype.card_fin, zero_add, Nat.cast_one, QIT.log2,
      Real.log_one, zero_div] using hu
  change K.quantumCapacity + tolerance 0 < Fraction.value (2,0,0)
  norm_num [tolerance,Fraction.value]
  linarith only [hu',(abs_lt.mp hd).2]

#print axioms rounded_query
#print axioms rounded_empty_query
#print axioms QGap.conversion_operational
#print axioms Grid.fixed_iff_uniform

end QuantumCapacity.Source.Problem
end
