import QuantumCapacity.Source.Interval
import QuantumCapacity.Computability.Table

/-! The only unbounded input of the construction is the finite test and
a positive gap denominator. In the nonempty branch a query must be the
serialization of the ordinary device. No capacity or action is part of
the data used to specify that query. -/
noncomputable section
namespace QuantumCapacity.Source
open SubgroupTestValue QGap.Small
open scoped Classical
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 1000000

abbrev Raw := SubgroupTestData × ℕ
abbrev Problem := {p : Raw // 0 < p.1.totalWeight ∧ 1 ≤ p.2}

namespace Problem
variable (p : Problem)
abbrev T := p.val.1
abbrev K := p.val.2
abbrev G := Gen p.T
abbrev I := Index p.T
abbrev R := Row p.T
abbrev W := words p.T
abbrev checks := test p.T
abbrev weights := law p.T p.property.1

def gap : ℚ := 1 / (2 * (p.K : ℚ))
theorem gap_pos : 0 < p.gap := by
  have h : 0 < p.K := p.property.2
  unfold gap
  positivity

def plan := Plan.fromWords p.W p.gap p.gap_pos
theorem fits : p.plan.Fits p.W := Plan.fromWords_fits p.W p.gap p.gap_pos

abbrev H := p.plan.packing
instance packNonzero : NeZero p.H := ⟨(p.plan.positive_pack le_rfl).ne'⟩

abbrev Alphabet := p.plan.Alpha p.H p.W p.checks p.weights
abbrev Rank := Coordinates p.plan p.H p.W
abbrev Bases := Orders p.plan p.H p.W p.checks p.weights
abbrev Hash := p.plan.Code p.H

def cut := threshold p.plan p.H p.W p.checks p.weights
def capacity [Nonempty p.Alphabet] (r : p.Rank) (m : p.Hash) (b : p.Bases) : ℝ :=
  value p.checks p.weights r m b

theorem nonempty (h : Perfect p.T) : Nonempty p.Alphabet := by
  obtain ⟨n,hn,π,he⟩ := perfect_action p.property.1 h
  exact nonempty_of_zero p.plan p.H p.W p.checks p.weights hn π he

theorem high_value [Nonempty p.Alphabet] (r : p.Rank) (m : p.Hash) (b : p.Bases)
    (hm : p.plan.HashOK m) (h : Perfect p.T) :
    (p.cut : ℝ) + 2 ≤ p.capacity r m b := by
  obtain ⟨n,hn,π,he⟩ := perfect_action p.property.1 h
  exact high p.checks p.weights r m b le_rfl p.fits hm hn π he

theorem low_value [Nonempty p.Alphabet] (r : p.Rank) (m : p.Hash) (b : p.Bases)
    (h : Sound p.T p.K) : p.capacity r m b + 2 < (p.cut : ℝ) := by
  apply low p.checks p.weights r m b le_rfl p.fits
  intro n hn π
  let : NeZero n := ⟨hn.ne'⟩
  change (p.gap : ℝ) ≤ _
  rw [gap]
  push_cast
  exact sound_rejection p.property.1 h π

theorem query [Nonempty p.Alphabet] (r : p.Rank) (m : p.Hash) (b : p.Bases)
    (hm : p.plan.HashOK m) {x : ChoiCode} (hx : Supplies x (p.capacity r m b))
    {t : Fraction} (ht : t.value = (p.cut : ℝ)) :
    Separates p.T p.K ((x,0),t) := by
  obtain ⟨N,hN,hv⟩ := hx
  refine ⟨N,hN,?_,?_⟩
  · intro h
    have hh := p.high_value r m b hm h
    change t.value + tolerance 0 ≤ N.quantumCapacity
    rw [ht, hv]
    norm_num [tolerance]
    linarith
  · intro h
    have hh := p.low_value r m b h
    change N.quantumCapacity + tolerance 0 < t.value
    rw [ht, hv]
    norm_num [tolerance]
    linarith

/-- Empty alphabet. The one-dimensional channel has capacity at most zero. -/
def trivial : Query := (((0,0,[ScalarCode.node 0 1 0]),0),(2,0,0))

theorem empty_query (h : ¬ Nonempty p.Alphabet) : Separates p.T p.K trivial := by
  let N := QIT.Channel.idChannel (Fin 1)
  have hx : ChoiCode.Presents (0,0,[ScalarCode.node 0 1 0]) N := by
    refine ⟨rfl, ?_⟩
    ext ⟨i,k⟩ ⟨j,l⟩
    change Fin 1 at i j k l
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    have hl : l = 0 := Subsingleton.elim _ _
    subst i j k l
    change N.map (Matrix.single 0 0 1) 0 0 = ScalarCode.value (ScalarCode.node 0 1 0)
    simp [N, QIT.Channel.idChannel_map_eq_linearMap_id, ScalarCode.value_node, ScalarCode.applyOp]
  refine ⟨N,hx,fun hp => False.elim (h (p.nonempty hp)),fun _ => ?_⟩
  have hu := (Coding.weak_converse N).trans N.regularizedCoherentInformation_le_log_card
  simp [QIT.log2] at hu
  change N.quantumCapacity + tolerance 0 < Fraction.value (2,0,0)
  norm_num [tolerance,Fraction.value]
  linarith

#print axioms high_value
#print axioms low_value
#print axioms empty_query
end Problem
end QuantumCapacity.Source
end
