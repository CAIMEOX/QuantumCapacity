import QGapFlagBridgeFrame

/-!
# Positive posterior fibers for the single-site estimate

On each positive fiber the state with a new site is an isometric
embedding of the posterior qubit. The state without the site is the
same embedding of the vacuum. Averaging these conditional ensembles
gives the original matrix entry by entry.
-/
open Finset Real QGapSignals QGapNoise
open scoped Classical
noncomputable section
namespace QGap.Activity

variable {I W : Type} [DecidableEq I] [Fintype I] [Fintype W]
  (P : QGapNoise.Law W) (Z : Obs W)

def restrict (w : W) : QGapNoise.Law W :=
  if h : 0 < P.mass (Z.cell w) then {
    p := fun u => if u ∈ Z.cell w then P.p u / P.mass (Z.cell w) else 0
    nn := fun u => by split; exact div_nonneg (P.nn u) h.le; exact le_rfl
    total := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
      exact div_self h.ne'
  } else P

lemma restrict_E {w : W} (hw : 0 < P.p w) (g : W → ℝ) :
    (restrict P Z w).E g = P.μ (Z.cell w) g := by
  rw [restrict,dite_eq_left (P.pos_cell Z hw)]
  simp only [Law.E,Law.raw,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    div_mul_eq_mul_div,← sum_div]
  rfl

lemma restrict_support {w u : W} (hw : 0 < P.p w) (hu : 0 < (restrict P Z w).p u) :
    u ∈ Z.cell w := by
  by_contra h
  rw [restrict,dite_eq_left (P.pos_cell Z hw)] at hu
  simp [h] at hu

def average (M : W → State I) : State I :=
  Matrix.of fun r c => P.E (fun w => M w r c)

omit [DecidableEq I] in
theorem recover (t : I → ℝ) (X : I → W → Bool) :
    average P (fun w => ensemble (restrict P Z w) t X) = ensemble P t X := by
  ext r c
  simp only [average,ensemble,Matrix.of_apply]
  rw [← P.tower Z (fun w => pure t (fun i => X i w) r c)]
  exact P.E_congr fun _ hw => restrict_E P Z hw _

omit [Fintype W] in
lemma side_congr (A : Finset I) (t : I → ℝ) (X : I → W → Bool) (i : I)
    (w u : W) (hu : ∀ j ∈ A, X j u = X j w) (r c : Basis I) :
    sideEntry A t (fun j => X j u) i r c = sideEntry A t (fun j => X j w) i r c := by
  exact prod_congr rfl fun j _ => by
    by_cases h : j ∈ A
    · simp [h,hu j h]
    simp [h]

variable (t : I → ℝ) (X : I → W → Bool) (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1)
  (A : Finset I) (i : I)
  (hz : ∀ w u, u ∈ Z.cell w → ∀ j ∈ A, X j u = X j w)
include ht hz

theorem add_site {w : W} (hw : 0 < P.p w) :
    reset (insert i A) (ensemble (restrict P Z w) t X) =
      embed (frame A t (fun j => X j w) i)
        (singleDensity (t i) (P.bias (Z.cell w) (X i))) := by
  ext r c
  rw [reset_ensemble _ _ _ ht,embed_entry,Law.bias,← restrict_E P Z hw,
    ← component_affine,← Law.E_mul]
  refine Law.E_congr _ fun u hu => ?_
  rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left (mem_insert_self ..),
    ← side_congr A t X i w u (hz w u (restrict_support P Z hw hu))]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem fixed_side (hi : i ∉ A) {w : W} (hw : 0 < P.p w) :
    reset A (ensemble (restrict P Z w) t X) =
      embed (frame A t (fun j => X j w) i) (singleDensity 0 0) := by
  ext r c
  rw [reset_ensemble _ _ _ ht,embed_entry,zero_qubit]
  apply Eq.trans _ ((restrict P Z w).E_const _)
  refine Law.E_congr _ fun u hu => ?_
  rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_right hi,
    ← side_congr A t X i w u (hz w u (restrict_support P Z hw hu))]
  rfl

#print axioms recover
#print axioms add_site
#print axioms fixed_side
end QGap.Activity
