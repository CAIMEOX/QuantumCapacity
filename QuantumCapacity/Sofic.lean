import MIPRE.Tailored.Sofic.MainII
import QuantumCapacity.Words

/-! Q2. Extract the finite witnesses and the computable denominator actually
used by the capacity reduction. The upstream compression theorem is an
explicit input, never a new axiom of this project. -/
namespace QuantumCapacity

open MIPRE.Tailored.Sofic SubgroupTestValue TailoredGameValue HaltingGameValue

private abbrev Challenge := ℕ × List Word × List (List (ℕ × Bool))

private theorem saturated (l : List Challenge) (p : Challenge → ℝ) (hp : ∀ c, p c ≤ 1)
    (hs : (l.map fun c => (c.1 : ℝ) * p c).sum = ((l.map (·.1)).sum : ℝ)) :
    ∀ c ∈ l, 0 < c.1 → p c = 1 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have h₁ : (c.1 : ℝ) * p c ≤ c.1 := mul_le_of_le_one_right (Nat.cast_nonneg _) (hp c)
    have h₂ := sum_mul_le_sum (l := l) p hp
    intro d hd hdpos
    rcases List.mem_cons.mp hd with rfl | hd
    · have hw : (0 : ℝ) < d.1 := by exact_mod_cast hdpos
      apply mul_left_cancel₀ hw.ne'
      rw [mul_one]
      linarith
    · exact ih (by linarith) d hd hdpos

/-- The perfect side of the gap requires a single action working at every
root of every positive-weight challenge, including repeated entries. -/
theorem passes_of_value_one (T : SubgroupTestData) (a : FiniteAction T.nGen)
    (hw : 0 < T.totalWeight) (hv : T.value a = 1) :
    ∀ c ∈ T.challenges, 0 < c.1 → ∀ x, a.Passes c.2.1 c.2.2 x := by
  unfold SubgroupTestData.value at hv
  rw [div_eq_iff (by exact_mod_cast hw.ne'), one_mul] at hv
  unfold SubgroupTestData.totalWeight at hv
  rw [Nat.cast_list_sum, List.map_map] at hv
  intro c hc hpos x
  have hp := saturated T.challenges (fun d => a.passProb d.2.1 d.2.2)
    (fun d => passProb_le_one a d.2.1 d.2.2) hv c hc hpos
  unfold FiniteAction.passProb at hp
  rw [div_eq_iff (by exact_mod_cast a.N_pos.ne'), one_mul] at hp
  have hall : (Finset.univ.filter (a.Passes c.2.1 c.2.2)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by exact_mod_cast hp.symm)
  exact (Finset.mem_filter.mp (hall.symm ▸ Finset.mem_univ x)).2

/-- Each instance has an effectively specified gap 1 / (2 K).
No computable size bound on the positive witness is required. -/
def FiniteActionGap : Prop :=
  ∃ (T : Nat.Partrec.Code → SubgroupTestData) (K : Nat.Partrec.Code → ℕ),
    Computable T ∧ Computable K ∧ ∀ c,
      0 < (T c).totalWeight ∧ 1 ≤ K c ∧
      (HaltsOnEmptyInput c → ∃ a : FiniteAction (T c).nGen, (T c).value a = 1 ∧
        ∀ d ∈ (T c).challenges, 0 < d.1 → ∀ x, a.Passes d.2.1 d.2.2 x) ∧
      (¬HaltsOnEmptyInput c → ∀ a : FiniteAction (T c).nGen,
        (T c).value a ≤ 1 - 1 / (2 * (K c : ℝ)))

theorem finiteActionGapOf (red : TailoredHaltingReduction) : FiniteActionGap := by
  obtain ⟨g, hg, hgap⟩ := red
  have pos (c) : 0 < (assocTest (g c)).totalWeight := by
    have hw : (0 : ℝ) < (assocTest (g c)).totalWeight := by
      rw [assocTest_totalWeight_eq]
      exact_mod_cast qwTot_pos (g c)
    exact_mod_cast hw
  refine ⟨fun c => assocTest (g c), fun c => gapK (g c).ansLen,
    primrec_assocTest.to_comp.comp hg, (primrec_gapK.comp primrec_ansLen).to_comp.comp hg,
    fun c => ⟨pos c, mainTheoremII.one_le _, ?_, ?_⟩⟩
  · intro hc
    obtain ⟨a, ha⟩ := exists_value_one_of_hasPerfectZPC (g c) ((hgap c).1 hc)
    exact ⟨a, ha, passes_of_value_one (assocTest (g c)) a (pos c) ha⟩
  · intro hc a
    exact (le_ciSup (bddAbove_value (assocTest (g c))) a).trans
      (mainTheoremII.sound _ ((hgap c).2 hc))

end QuantumCapacity
