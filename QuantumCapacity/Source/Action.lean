import QuantumCapacity.Reduction
import QGapPerfectPacking

/-! The weighted DNF presentation of finite subgroup tests as a family
of Boolean checks of one common action. The extra generator has no queried
occurrences. Retaining duplicate, empty and zero-weight entries makes the
translation total, including tests on zero source generators. -/
noncomputable section
namespace QuantumCapacity.Source
open SubgroupTestValue QGap.Readback

abbrev Challenge := ℕ × List SubgroupTestValue.Word × List (List (ℕ × Bool))
abbrev Gen (T : SubgroupTestData) := Fin (T.nGen + 1)
abbrev Row (T : SubgroupTestData) := Fin T.challenges.length
def row (T : SubgroupTestData) (i : Row T) : Challenge := T.challenges.get i
abbrev Index (T : SubgroupTestData) := Σ i : Row T, Fin (row T i).2.1.length

def extend {s : ℕ} (w : QGap.Readback.Word (Fin s)) :
    QGap.Readback.Word (Fin (s+1)) :=
  w.map fun p => (p.1.castSucc,p.2)

def words (T : SubgroupTestData) (a : Index T) : QGap.Readback.Word (Gen T) :=
  extend (Words.normalize T.nGen ((row T a.1).2.1.get a.2))

def test (T : SubgroupTestData) (i : Row T) (b : Index T → Bool) : Prop :=
  ∃ c ∈ (row T i).2.2, ∀ lit ∈ c, ∃ h : lit.1 < (row T i).2.1.length,
    b ⟨i,⟨lit.1,h⟩⟩ = lit.2

theorem list_sum {A B : Type} [AddCommMonoid B] (L : List A) (f : A → B) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  have h : List.ofFn (fun i => f (L.get i)) = L.map f := by
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [← h, List.sum_ofFn]

theorem sum_weights (T : SubgroupTestData) :
    ∑ i : Row T, ((row T i).1 : ℝ) = T.totalWeight := by
  rw [SubgroupTestData.totalWeight, list_sum, Nat.cast_sum]
  rfl

def law (T : SubgroupTestData) (h : 0 < T.totalWeight) : QGap.Resampling.Law (Row T) where
  mass i := (row T i).1 / (T.totalWeight : ℝ)
  nonneg _ := by positivity
  total := by
    rw [← Finset.sum_div, sum_weights]
    exact div_self (by exact_mod_cast h.ne')

variable {V : Type} {s : ℕ}

theorem walk_conjugate (π : Action V (Fin (s+1))) (a : FiniteAction s)
    (e : V ≃ Fin a.N) (he : ∀ g : Fin s, ∀ v, e (π g.castSucc v) = a.σ g (e v))
    (w : QGap.Readback.Word (Fin s)) (v : V) :
    e (walk π (extend w) v) = walk a.σ w (e v) := by
  have hs (g : Fin s) (v : V) : e ((π g.castSucc).symm v) = (a.σ g).symm (e v) := by
    apply (a.σ g).injective
    rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨g,b⟩ := p
    cases b <;> simp [extend, walk, step, hs, he] at ih ⊢ <;> exact ih

theorem answer_conjugate (π : Action V (Fin (s+1))) (a : FiniteAction s)
    (e : V ≃ Fin a.N) (he : ∀ g : Fin s, ∀ v, e (π g.castSucc v) = a.σ g (e v))
    (w : SubgroupTestValue.Word) (v : V) :
    bit (walk π (extend (Words.normalize s w)) v = v) =
      bit (walk a.σ (Words.normalize s w) (e v) = e v) := by
  apply congrArg bit
  rw [← walk_conjugate π a e he, e.injective.eq_iff]

theorem test_conjugate (T : SubgroupTestData) (π : Action V (Gen T)) (a : FiniteAction T.nGen)
    (e : V ≃ Fin a.N) (he : ∀ g : Fin T.nGen, ∀ v, e (π g.castSucc v) = a.σ g (e v))
    (i : Row T) (v : V) :
    test T i (actual (words T) π v) ↔ a.Passes (row T i).2.1 (row T i).2.2 (e v) := by
  rw [Words.passes_iff_readback]
  simp only [test, actual, words, answer_conjugate π a e he]


theorem pointwise_value (a : FiniteAction s) (c : Challenge) :
    (∑ y, bad (a.Passes c.2.1 c.2.2 y)) / (a.N : ℝ) =
      1 - a.passProb c.2.1 c.2.2 := by
  have he (y : Fin a.N) : bad (a.Passes c.2.1 c.2.2 y) =
      1 - (if a.Passes c.2.1 c.2.2 y then (1:ℝ) else 0) := by
    by_cases h : a.Passes c.2.1 c.2.2 y
    · simp [h]
    · simp [h]
  have hn : (a.N:ℝ) ≠ 0 := by exact_mod_cast a.N_pos.ne'
  simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole, sub_div, div_self hn,
    FiniteAction.passProb]

theorem rejection_eq [Fintype V] (T : SubgroupTestData) (hw : 0 < T.totalWeight)
    (π : Action V (Gen T)) (a : FiniteAction T.nGen) (e : V ≃ Fin a.N)
    (he : ∀ g : Fin T.nGen, ∀ v, e (π g.castSucc v) = a.σ g (e v)) :
    rejection (words T) (test T) (law T hw) π = 1 - T.value a := by
  let P := law T hw
  let f (i : Row T) := a.passProb (row T i).2.1 (row T i).2.2
  have hg : QGap.Resampling.E P f = T.value a := by
    rw [SubgroupTestData.value, list_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact div_mul_eq_mul_div _ _ _
  have hi (i : Row T) :
      (∑ v, bad (test T i (actual (words T) π v))) / (Fintype.card V:ℝ) = 1 - f i := by
    have hx : (∑ v, bad (test T i (actual (words T) π v))) =
        ∑ y, bad (a.Passes (row T i).2.1 (row T i).2.2 y) :=
      Fintype.sum_equiv e _ _ (fun v => congrArg bad (propext (test_conjugate T π a e he i v)))
    rw [hx, Fintype.card_congr e, Fintype.card_fin]
    exact pointwise_value a _
  have hr := QGap.Resampling.E_sub P (fun _ => 1) f
  rw [QGap.Resampling.E_const, hg] at hr
  refine Eq.trans ?_ hr
  rw [rejection, QGap.Resampling.E, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc, hi]

theorem perfect_action {T : SubgroupTestData} (hw : 0 < T.totalWeight)
    (hp : Perfect T) :
    ∃ n : ℕ, 0 < n ∧ ∃ π : Action (Fin n) (Gen T),
      rejection (words T) (test T) (law T hw) π = 0 := by
  obtain ⟨a,ha⟩ := hp
  let π : Action (Fin a.N) (Gen T) := fun g =>
    if h : g.val < T.nGen then a.σ ⟨g.val,h⟩ else Equiv.refl _
  have he : ∀ g : Fin T.nGen, ∀ v, (Equiv.refl _ : Fin a.N ≃ Fin a.N) (π g.castSucc v) =
      a.σ g ((Equiv.refl _) v) := by
    intro g v
    simp [π,g.isLt]
  refine ⟨a.N,a.N_pos,π,?_⟩
  rw [rejection, QGap.Resampling.E]
  have hz : (∑ i : Row T, (law T hw).mass i * ∑ v,
      bad (test T i (actual (words T) π v))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases Nat.eq_zero_or_pos (row T i).1 with hi | hi
    · simp [law,hi]
    · have h (v : Fin a.N) := (test_conjugate T π a (Equiv.refl _) he i v).mpr
        (ha _ (List.get_mem _ i) hi v)
      simp [fun v => bad_true (h v)]
  rw [hz, zero_div]

theorem sound_rejection [Fintype V] [Nonempty V] {T : SubgroupTestData}
    (hw : 0 < T.totalWeight) {K : ℕ} (hs : Sound T K) (π : Action V (Gen T)) :
    1 / (2 * (K:ℝ)) ≤ rejection (words T) (test T) (law T hw) π := by
  let e := Fintype.equivFin V
  let a : FiniteAction T.nGen :=
    ⟨Fintype.card V, Fintype.card_pos,
      fun g => (e.symm.trans (π g.castSucc)).trans e⟩
  have he (g : Fin T.nGen) (v : V) : e (π g.castSucc v) = a.σ g (e v) := by
    simp [a]
  rw [rejection_eq T hw π a e he]
  linarith [hs a]

#print axioms perfect_action
#print axioms sound_rejection
end QuantumCapacity.Source
end
