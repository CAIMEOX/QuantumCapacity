import QCCutAnalysis
import QGapCompilerTransfer

/-! An explicit finite mesh for normalized reference-input vectors.
The mesh covers the entire complex unit sphere. Its accuracy is measured
after normalization, including the change in the squared norm. -/
noncomputable section
namespace QuantumCapacity.Blocks
open QGapCompiler QCut Finset
open scoped ComplexOrder
set_option maxHeartbeats 500000

abbrev Axis (d : ℕ) := Fin (2*d+1)
abbrev Point (d : ℕ) := Axis d × Axis d

def coord {d : ℕ} (u : Axis d) : ℝ := ((u.val:ℝ)-d)/d
def val {d : ℕ} (z : Point d) : ℂ := ⟨coord z.1,coord z.2⟩

theorem axis_cover {d : ℕ} (hd : 0 < d) (x : ℝ) (hx : |x| ≤ 1) :
    ∃ u : Axis d, |coord u - x| ≤ (d:ℝ)⁻¹ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hd'.le
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hd'.le
  let y := x * d + d
  have hy : 0 ≤ y := by unfold y; linarith
  have he : ⌊y⌋₊ < 2*d+1 := by
    rw [Nat.floor_lt hy]
    push_cast
    unfold y
    linarith
  refine ⟨⟨⌊y⌋₊,he⟩,?_⟩
  have ha := Nat.floor_le hy
  have hb := Nat.lt_floor_add_one y
  unfold y at ha hb
  simp only [coord,abs_le]
  constructor <;> field_simp <;> linarith

theorem point_cover {d : ℕ} (hd : 0 < d) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∃ w : Point d, ‖val w - z‖ ≤ 2 / (d:ℝ) := by
  obtain ⟨a,ha⟩ := axis_cover hd _ ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨b,hb⟩ := axis_cover hd _ ((Complex.abs_im_le_norm z).trans hz)
  refine ⟨(a,b),(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [div_eq_mul_inv,two_mul]
  exact add_le_add ha hb

private theorem outer_error {d : ℕ} (hd : 2 ≤ d) {x y z w : ℂ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z-x‖ ≤ 2/(d:ℝ)) (hw : ‖w-y‖ ≤ 2/(d:ℝ)) :
    ‖z * star w - x * star y‖ ≤ 6/(d:ℝ) := by
  have hn : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ht : 2/(d:ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hn
  have hw' : ‖w‖ ≤ 2 := by linarith [norm_le_norm_sub_add w y]
  rw [show z * star w - x * star y = (z-x) * star w + x * star (w-y) by
    rw [star_sub]; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_star,norm_star]
  refine (add_le_add (mul_le_mul hz hw' (norm_nonneg _) (by positivity))
    (mul_le_mul hx hw (norm_nonneg _) zero_le_one)).trans_eq ?_
  ring

section Mesh
variable {I : Type} [Fintype I] [DecidableEq I]

theorem unit_vector (M : Tests I) : ∃ u : I → ℂ, mass u = 1 ∧
    (∀ i, ‖u i‖ ≤ 1) ∧ ∀ i j, M.val i j = u i * star (u j) := by
  obtain ⟨u,hu⟩ := M.property.2
  refine ⟨u,?_,?_,hu⟩
  · have ht := congrArg Complex.re M.property.1.total
    simpa only [mass,Matrix.trace,Matrix.diag_apply,hu,Complex.re_sum,Complex.one_re] using ht
  · intro i
    have h := Rational.entry_bound M.property.1.positive i i
    rw [M.property.1.total,Complex.one_re,hu,norm_mul,norm_star] at h
    nlinarith

theorem mesh (M : Tests I) {d : ℕ} (hd : 12*(Fintype.card I + 1) ≤ d) :
    ∃ w : I → Point d, 0 < mass (val ∘ w) ∧
      ∀ i j, ‖pureM (val ∘ w) i j - M.val i j‖ ≤ (6*(Fintype.card I + 1:ℝ))/d := by
  obtain ⟨u,hu,he,e⟩ := unit_vector M
  choose w hw using fun i => point_cover (d := d) (by omega) _ (he i)
  let v := val ∘ w
  have hv (i j) : ‖v i * star (v j) - u i * star (u j)‖ ≤ 6 / (d:ℝ) :=
    outer_error (by omega) (he i) (he j) (hw i) (hw j)
  have hb : |mass v - 1| ≤ (Fintype.card I:ℝ) * (6 / d) := by
    rw [← hu,mass,mass,← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    have h := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
      (Complex.abs_re_le_norm _).trans (hv i i))
    simpa only [Complex.sub_re,sum_const,card_univ,nsmul_eq_mul] using h
  have hdp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsmall : (Fintype.card I:ℝ)*(6/d) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ hdp,one_mul]
    exact_mod_cast (show Fintype.card I * 6 < d by omega)
  have hm : 0 < mass v := by linarith [(abs_le.mp hb).1]
  refine ⟨w,hm,fun i j => ?_⟩
  have hnorm := Rational.entry_bound (pureM_valid v hm).1.positive i j
  rw [(pureM_valid v hm).1.total,Complex.one_re] at hnorm
  have hmul : pureM v i j * (mass v:ℂ) = v i * star (v j) :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')
  change ‖pureM v i j - M.val i j‖ ≤ _
  rw [e,show pureM v i j - u i * star (u j) =
      (v i * star (v j) - u i * star (u j)) - pureM v i j * ((mass v:ℂ) - 1) by
    rw [mul_sub,hmul]; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (hv i j) (mul_le_mul hnorm hb (abs_nonneg _) zero_le_one)).trans_eq ?_
  ring

end Mesh
end QuantumCapacity.Blocks
end
