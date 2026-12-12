import QGapPerfectWinter

/-!
# Classical fibers of a componentwise map of a uniform vector

The uniform vector can be a function of samples from an arbitrary law.
Every positive posterior given a complete vector of observations has
independent components. No surjectivity is needed.
-/
open Finset Real QGap.Activity QGapNoise
open scoped BigOperators
noncomputable section
namespace QGap.Perfect

variable {W C X Z : Type} [Fintype W] [Fintype C] [DecidableEq C]
  [Fintype X] [Nonempty X] [DecidableEq Z]
  (P : Law W) (x : W → C → X) (h : X → Z)

def UniformVector : Prop :=
  ∀ g : (C → X) → ℝ, P.E (fun w => g (x w)) = 𝔼 u, g u

def reportedHash (w : W) (c : C) := h (x w c)

omit [Fintype C] [DecidableEq C] [Fintype W] [Fintype X] [Nonempty X] [DecidableEq Z] in
lemma hashCell (w v : W) : reportedHash x h v = reportedHash x h w ↔
    ∀ i, h (x v i) = h (x w i) := funext_iff

lemma uniform_prod (hx : UniformVector P x) (g : C → X → ℝ) :
    P.E (fun w => ∏ i, g i (x w i)) = ∏ i, (flat X).E (g i) := by
  rw [hx (fun u => ∏ i, g i (u i))]
  simp only [flat_E,Fintype.expect_eq_sum_div_card,prod_div_distrib,
    Fintype.card_fun,Nat.cast_pow,prod_const,card_univ,Fintype.prod_sum]

lemma uniform_project (hx : UniformVector P x) (i : C) (g : X → ℝ) :
    P.E (fun w => g (x w i)) = (flat X).E g := by
  let G : C → X → ℝ := fun j => if j = i then g else fun _ => 1
  have hl (w : W) : ∏ j, G j (x w j) = g (x w i) := by
    rw [prod_eq_single i] <;> simp +contextual [G]
  have hr : ∏ j, (flat X).E (G j) = (flat X).E g := by
    rw [prod_eq_single i] <;> simp +contextual [G,Law.E_const]
  simpa only [hl,hr] using uniform_prod P x hx G

lemma raw_hash (hx : UniformVector P x) (w : W) (g : C → X → ℝ) :
    P.raw ((symbolCell (reportedHash x h)).cell w) (fun v => ∏ i, g i (x v i)) =
      ∏ i, (flat X).raw ((symbolCell h).cell (x w i)) (g i) := by
  let G : C → X → ℝ := fun i t => (if h t = h (x w i) then 1 else 0) * g i t
  calc
    _ = P.E (fun v => ∏ i, G i (x v i)) := by
      simp only [Law.E,Law.raw,symbolCell,sum_filter,G,hashCell,prod_mul_distrib,
        prod_boole,mem_univ,true_implies]
      simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
    _ = _ := by
      rw [uniform_prod P x hx G]
      simp only [Law.E,Law.raw,symbolCell,sum_filter,G,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]

lemma mass_hash (hx : UniformVector P x) (w : W) :
    P.mass ((symbolCell (reportedHash x h)).cell w) =
      ∏ i, (flat X).mass ((symbolCell h).cell (x w i)) := by
  simpa only [Law.raw,Law.mass,prod_const_one,mul_one] using raw_hash P x h hx w (fun _ _ => 1)

lemma product_given (hx : UniformVector P x) (w : W) (hw : 0 < P.p w) (g : C → X → ℝ) :
    (restrict P (symbolCell (reportedHash x h)) w).E (fun v => ∏ i, g i (x v i)) =
      ∏ i, (restrict (flat X) (symbolCell h) (x w i)).E (g i) := by
  simp only [restrict_E _ _ hw,restrict_E _ _ (flat_pos _),Law.μ,raw_hash P x h hx w g,
    mass_hash P x h hx w,prod_div_distrib]

lemma log_mass_hash (hx : UniformVector P x) (w : W) :
    -log (P.mass ((symbolCell (reportedHash x h)).cell w)) / log 2 =
      ∑ i, -log ((flat X).mass ((symbolCell h).cell (x w i))) / log 2 := by
  rw [mass_hash P x h hx w,log_prod (fun i _ => ((flat X).pos_cell (symbolCell h)
     (flat_pos (x w i))).ne'),← sum_div,sum_neg_distrib]

#print axioms uniform_project
#print axioms product_given
#print axioms log_mass_hash
end QGap.Perfect
