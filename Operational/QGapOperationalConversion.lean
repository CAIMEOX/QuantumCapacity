import QGapOperational
import QGapConversion

/-!
The conversion and its rounded output, stated with the ordinary
operational capacity. This result is semantic. A uniform algorithm
also requires a computable procedure for producing the finite tables.
-/
noncomputable section
namespace QGap
open QGapCompiler QGap.Resampling QGap.Readback QGap.Small
open scoped ComplexOrder

namespace Trial

/-- Both the original and the rounded channels use their actual Choi
tables. The low side holds also at every positive block length. -/
def operational (t : Trial) (yes no : Prop) : Prop :=
  ∃ N : QIT.Channel t.channel.A t.channel.B,
    N.map.choi = t.channel.matrix ∧ Valid N.map.choi ∧
    8 < (t.high:ℝ) - t.low ∧
    (yes → (t.high:ℝ) ≤ N.quantumCapacity) ∧
    (no → N.quantumCapacity ≤ t.low) ∧
    (no → ∀ n : ℕ, 0 < n → (N.tensorPower n).coherentInformation / n ≤ t.low) ∧
    ∀ b : t.channel.B, ∃ K : QIT.Channel t.channel.A t.channel.B,
      K.map.choi = (t.channel.round b).matrix ∧ K.map.choi.PosDef ∧
      (∀ i j, Rational.Pair (K.map.choi i j)) ∧
      |K.quantumCapacity - N.quantumCapacity| < 1 ∧
      (yes → (t.midpoint:ℝ) + 3 < K.quantumCapacity) ∧
      (no → K.quantumCapacity + 3 < t.midpoint) ∧
      ∀ q : ℚ, |(q:ℝ) - K.quantumCapacity| ≤ 1 →
        (yes → t.chooseHigh q = true) ∧ (no → t.chooseHigh q = false)

theorem gap.operational {t : Trial} {yes no : Prop} (h : t.gap yes no) :
    t.operational yes no := by
  have hN := valid_channel h.1
  have hv : hN.toQIT.quantumCapacity = t.channel.value :=
    hN.regularized_eq_quantumCapacity.symm
  obtain ⟨hy,hn⟩ := values h
  refine ⟨hN.toQIT, hN.toQIT_choi, by rw [hN.toQIT_choi]; exact h.1, h.2.1,
    fun y => (hy y).trans_eq hv.symm, fun z => hv.trans_le (hn z), ?_, ?_⟩
  · intro z n hp
    rw [← hN.block_eq]
    exact h.2.2.2 z n hp
  intro b
  obtain ⟨⟨hpos, hrat, hK⟩, hd⟩ := t.channel.rounded h.1 b
  let K : QIT.Channel t.channel.A t.channel.B := hK.toQIT
  have he : K.map.choi = (t.channel.round b).matrix := hK.toQIT_choi
  have hw : K.quantumCapacity = (t.channel.round b).value :=
    hK.regularized_eq_quantumCapacity.symm
  refine ⟨K, he, by rw [he]; exact hpos,
    by rw [he]; exact hrat, by rw [hw,hv]; exact hd, ?_, ?_, ?_⟩
  · intro y
    rw [hw, midpoint]
    push_cast
    linarith only [h.2.1, hy y, (abs_lt.mp hd).1]
  · intro z
    rw [hw, midpoint]
    push_cast
    linarith only [h.2.1, hn z, (abs_lt.mp hd).2]
  rw [hw]
  exact (robust h b).2

end Trial

variable {G I T : Type} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [Fintype T]
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T) (g : ℚ) (hg : 0 < g)

/-- The original finite certificate suffices for separation by the
operational capacity, uniformly for arbitrary finite permutation tests. -/
theorem conversion_operational (M : (plan W g hg).Code (plan W g hg).packing)
    (hm : QGapHash.certificate (plan W g hg).u (γ (plan W g hg).x) M <
      ((plan W g hg).v (plan W g hg).packing)^2) :
    (convert W test μ g hg M).operational
      (PerfectCase W test μ) (NegativeCase W test μ g) :=
  (conversion W test μ g hg M hm).1.operational

#print axioms Trial.gap.operational
#print axioms conversion_operational

end QGap
end
