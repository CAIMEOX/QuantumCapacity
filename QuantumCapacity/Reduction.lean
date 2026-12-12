import QuantumCapacity.Description
import QuantumCapacity.Sofic

/-! Q17. The input of a capacity algorithm is a finite Choi table and a
precision index. A partial recursive program need only return on valid tables.
The source certificate, block length and finite action are never sent to it. -/

namespace QuantumCapacity

open SubgroupTestValue HaltingGameValue

/-- One action, shared by every positive-weight challenge and every point. -/
def Perfect (T : SubgroupTestData) : Prop :=
  ∃ a : FiniteAction T.nGen,
    ∀ c ∈ T.challenges, 0 < c.1 → ∀ x, a.Passes c.2.1 c.2.2 x

def Sound (T : SubgroupTestData) (K : ℕ) : Prop :=
  ∀ a : FiniteAction T.nGen, T.value a ≤ 1 - 1 / (2 * (K : ℝ))

/-- A single query paired with the rational cut used to interpret its answer. -/
abbrev Query := (ChoiCode × ℕ) × Fraction

def Separates (T : SubgroupTestData) (K : ℕ) (q : Query) : Prop :=
  ∃ N : q.1.1.System, q.1.1.Presents N ∧
    (Perfect T → q.2.value + tolerance q.1.2 ≤ N.quantumCapacity) ∧
    (Sound T K → N.quantumCapacity + tolerance q.1.2 < q.2.value)

/-- The transformation must terminate on every positive-weight test and
positive denominator, without any bound on the size of a perfect action. -/
def GapCompiler : Prop :=
  ∃ compile : (SubgroupTestData × ℕ) →. Query, Partrec compile ∧
    ∀ T K, 0 < T.totalWeight → 1 ≤ K →
      ∃ q ∈ compile (T, K), Separates T K q

/-- A uniform capacity algorithm gives a computable promise separator on
every computable sequence of positive-weight instances. -/
theorem decide_of_approximation {ι : Type} [Primcodable ι]
    (hcompile : GapCompiler) (happrox : UniformApproximation)
    {T : ι → SubgroupTestData} {K : ι → ℕ} (hT : Computable T) (hK : Computable K)
    (hw : ∀ i, 0 < (T i).totalWeight) (hk : ∀ i, 1 ≤ K i) :
    ∃ f : ι → Bool, Computable f ∧
      ∀ i, (Perfect (T i) → f i = true) ∧ (Sound (T i) (K i) → f i = false) := by
  obtain ⟨compile, hC, hc⟩ := hcompile
  obtain ⟨approx, hA, ha⟩ := happrox
  choose query hquery hsep using fun i => hc (T i) (K i) (hw i) (hk i)
  have hq : Computable query := (hC.comp (hT.pair hK)).of_eq_tot hquery
  choose N hN hhigh hlow using hsep
  choose r hr hacc using fun i => ha _ (N i) (hN i) (query i).1.2
  have hret : Computable r := (hA.comp (Computable.fst.comp hq)).of_eq_tot hr
  refine ⟨fun i => Fraction.compareLE (query i).2 (r i),
    Fraction.computable_compareLE.comp (Computable.snd.comp hq) hret, fun i => ?_⟩
  have h := abs_le.mp (hacc i)
  constructor
  · intro hp
    apply (Fraction.compareLE_iff _ _).mpr
    linarith [hhigh i hp]
  · intro hs
    apply Bool.eq_false_iff.mpr
    intro ht
    have hge := (Fraction.compareLE_iff (query i).2 (r i)).mp ht
    linarith [hlow i hs]

theorem no_approximation_of_gap (source : FiniteActionGap) (compiler : GapCompiler) :
    ¬ UniformApproximation := by
  intro h
  obtain ⟨T, K, hT, hK, spec⟩ := source
  obtain ⟨f, hf, hf_spec⟩ := decide_of_approximation compiler h hT hK
    (fun i => (spec i).1) (fun i => (spec i).2.1)
  refine MIPRE.halting_undecidable (ComputablePred.computable_iff.mpr ⟨f, hf, ?_⟩)
  funext c
  apply propext
  constructor
  · intro hc
    obtain ⟨a, _, ha⟩ := (spec c).2.2.1 hc
    exact (hf_spec c).1 ⟨a, ha⟩
  · intro hfc
    by_contra hn
    have := (hf_spec c).2 ((spec c).2.2.2 hn)
    simp [hfc] at this

end QuantumCapacity
