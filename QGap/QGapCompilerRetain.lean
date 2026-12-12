import QGapCompilerMeasured

/-! Q16 applies when the *input* on K is independent and maximally mixed.
The hypothesis MixedPort is a matrix identity, without any restrictions
on the dimensions or correlations of the other systems. -/
noncomputable section
open Matrix Finset QGapProjection QGapDesign
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Mixed
variable {I O H K Y R T P J : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype T] [Fintype P]
    [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]

def packHK (I H K : Type*) : (I → H) × (I → K) ≃ (I → H × K) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i => (x i).1, fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def MixedPort (v : R → (I → H × K) → P → ℂ) (u : R → (I → H) → T → ℂ) :=
  ∀ (i j : R) (x y : (I → H) × (I → K)),
    entry v i j (packHK I H K x) (packHK I H K y) = mixed (inputB u i j) (x,y)

variable {v : R → (I → H × K) → P → ℂ} {u : R → (I → H) → T → ℂ}

omit [Fintype H] [DecidableEq H] [DecidableEq R] in
lemma MixedPort.basis (hm : MixedPort v u) (V : Matrix R R ℂ) :
    MixedPort (QGapCompiler.basis V v) (QGapCompiler.basis V u) := by
  unfold MixedPort at hm
  intro i j x y
  simp only [basis_entry, hm, mixed, inputB]
  by_cases he : x.2 = y.2
  · simp only [he, ite_true, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · simp [he]

omit [DecidableEq H] [Fintype R] [DecidableEq R] in
lemma MixedPort.before [Nonempty K] (hm : MixedPort v u) :
    QGapCompiler.before v = QGapCompiler.before u := by
  unfold MixedPort at hm
  ext i j
  rw [before_apply, before_apply, ← Equiv.sum_comp (packHK I H K)]
  change ∑ x, entry v i j (packHK I H K x) (packHK I H K x) = _
  simp only [hm, mixed_trace]
  rfl

omit [DecidableEq H] [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] in
lemma MixedPort.output (hm : MixedPort v u) (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (o : I → O) (i j : R × (I → Y)) :
    retain w W L v o i j =
      QGapRetain.retainedN w W L u o o i.1 j.1 i.2 j.2 := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  rw [retain_apply, QGapRetain.retainedN]
  unfold MixedPort at hm
  rw [sum_eq_single o]
  · rw [← Equiv.sum_comp (packHK I H K)]
    refine sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (packHK I H K)]
    refine sum_congr rfl fun y _ => ?_
    rw [hm]
    rfl
  · intro x _ hx
    simp [copies_factor, Ne.symm hx]
  · simp

attribute [local instance] outcomeDecidableEq

/-- (40) after the spectral Jensen step, with actual outcome
probabilities, for any number of uses in arbitrary coordinates. -/
theorem q16_any [Nonempty Y] [Nonempty J] [Nonempty K]
    (f : H × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    (hm : MixedPort v u) (ht : (before v).trace = 1) :
    vn (before v) + Fintype.card I * Real.log (Fintype.card Y) -
      actual (retain weight (QGapDesign.rows f) (Fintype.card J) v) ≤
      Fintype.card I * Real.log (1 + (Fintype.card H : ℝ)^2 / Fintype.card J) := by
  rw [hm.before] at ht ⊢
  obtain ⟨V,p,hv,hs,heq⟩ := diagonalize u ht
  obtain ⟨s,U,hb,_,_,h⟩ := QGapRetain.physical_q16_all f hL hs
  let A := retain weight (QGapDesign.rows f) (Fintype.card J) (basis V v)
  have eq : A = fun o => Matrix.of fun i j =>
      QGapRetain.retainedN weight (QGapDesign.rows f) (Fintype.card J)
        (basis V u) o o i.1 j.1 i.2 j.2 := by
    funext o
    ext i j
    exact (hm.basis V).output _ _ _ o i j
  unfold A at eq
  rw [heq, ← retain_actual_basis _ _ _ V hv, eq]
  rw [← actual_eq hb] at h
  exact h

#print axioms q16_any
end Mixed
end QGapCompiler
