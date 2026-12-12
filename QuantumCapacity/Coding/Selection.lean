import QuantumCapacity.Coding.Support

/-! Select one unnormalized matrix by averaging. The mean trace-norm
cost of replacing the input by a smoothed state is controlled for every
pair of states, without a pointwise bound on the random operator norm. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT QGapCollision Phases Finset
open scoped ComplexOrder MatrixOrder Matrix Kronecker

variable {R E M : Type*} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
  [Fintype M] [DecidableEq M]

omit [DecidableEq R] in
lemma avg_add (f g : R → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]; rfl

omit [DecidableEq R] in
lemma avg_cauchy (f : R → ℝ) : avg f ^ 2 ≤ avg (fun x => f x ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : R => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  unfold avg
  by_cases hn : (Fintype.card R : ℝ) = 0
  · simp [hn]
  have hp : (0:ℝ) < Fintype.card R := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  exact (mul_le_mul_of_nonneg_right h hp.le).trans_eq (by ring)

omit [DecidableEq R] in
lemma pick_le_avg [Nonempty R] (f : R → ℝ) : ∃ r, f r ≤ avg f := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
  exact ⟨x, (avg_const (R := R) (f x)).symm.le.trans
    (avg_mono fun y => hx y (mem_univ y))⟩

theorem traceNorm_sub_le (X Y : CMatrix E) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg]
  simpa only [traceNorm_neg] using traceNorm_add_le X (-Y)

theorem traceNorm_triangle (X Y Z : CMatrix E) :
    traceNorm (X - Z) ≤ traceNorm (X - Y) + traceNorm (Y - Z) := by
  simpa only [sub_add_sub_cancel] using traceNorm_add_le (X - Y) (Y - Z)

theorem projection_stability (M : Type*) [Fintype M] [DecidableEq M] (ρ σ : State (R × E)) :
    avg (fun t : Draw (M × R) =>
      traceNorm (project (randomMatrix t) ρ.matrix - project (randomMatrix t) σ.matrix)) ≤
        (Fintype.card M : ℝ) * (2 * dist ρ σ) := by
  let X := ρ.matrix - σ.matrix
  have h (F : Matrix M R ℂ) :
      traceNorm (project F ρ.matrix - project F σ.matrix) ≤
        (project F X⁺).trace.re + (project F X⁻).trace.re := by
    rw [← project_sub, State.sub_eq_posPart_sub_negPart ρ σ, project_sub]
    refine (traceNorm_sub_le _ _).trans_eq ?_
    rw [traceNorm_posSemidef_eq_trace_re _ (project_pos F (posPart_posSemidef _)),
        traceNorm_posSemidef_eq_trace_re _ (project_pos F (negPart_posSemidef _))]
  refine (avg_mono fun t => h (randomMatrix t)).trans_eq ?_
  rw [avg_add, project_mean_trace, project_mean_trace]
  unfold X dist
  rw [State.posPart_trace_eq_normalizedTraceDistance, State.negPart_trace_eq_normalizedTraceDistance,
    Complex.ofReal_re]
  ring

theorem select_matrix (M : Type*) [Fintype M] [DecidableEq M] (ρ σ : State (R × E))
    (P : CMatrix E) (hp : P.PosSemidef) (hi : P * P = P) (hx : onEnv R P * σ.matrix = σ.matrix)
    {ε : ℝ} (he : 0 ≤ ε)
    (hsmall : (Fintype.card M : ℝ) * P.trace.re * hilbertSchmidtSq σ.matrix ≤ ε ^ 2) :
    ∃ F : Matrix M R ℂ, traceNorm (project F ρ.matrix - center M σ.matrix) ≤
      Fintype.card M * (2 * dist ρ σ + ε) := by
  let d := (Fintype.card M : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let f := fun t : Draw (M × R) => traceNorm (project (randomMatrix t) σ.matrix - center M σ.matrix)
  have h₂ : avg f ^ 2 ≤ (d * ε) ^ 2 := by
    rw [mul_pow]
    exact (avg_cauchy f).trans ((mean_sq_traceNorm M _ P hp hi hx).trans
      (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)))
  have h₁ : avg f ≤ d * ε := le_of_sq_le_sq h₂ (mul_nonneg hd he)
  obtain ⟨t, ht⟩ := pick_le_avg (fun t : Draw (M × R) =>
    traceNorm (project (randomMatrix t) ρ.matrix - center M σ.matrix))
  refine ⟨randomMatrix t, ht.trans ?_⟩
  refine (avg_mono fun t => traceNorm_triangle _ (project (randomMatrix t) σ.matrix) _).trans ?_
  rw [avg_add, mul_add]
  exact add_le_add (projection_stability M ρ σ) h₁

end QuantumCapacity.Coding
end
