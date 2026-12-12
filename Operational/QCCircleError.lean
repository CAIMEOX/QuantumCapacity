import QCCircleReal

/-! Propagation of certified error bounds at one scalar node.
The height controls possible nonzero inputs on the inverse branch. -/
namespace QuantumCapacity.CircleApprox

noncomputable def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  rw [eps, div_le_iff₀ (by positivity)]
  simp

theorem eps_anti {m n : ℕ} (h : m ≤ n) : eps n ≤ eps m := by
  unfold eps
  gcongr

theorem linear_budget (H n : ℕ) :
    4 * ((H:ℝ)+1)^2 * eps (refine H n) ≤ eps n := by
  unfold eps refine
  push_cast
  field_simp
  have hs : (n:ℝ)+1 ≤ ((n:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]
  calc
    _ ≤ 4 * ((H:ℝ)+1)^2 * ((n:ℝ)+1)^2 := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ ((H:ℝ)+1)^2*((n:ℝ)+1)^2 by positivity]

theorem square_budget (H n : ℕ) : eps (refine H n) ≤ (eps n / 2)^2 := by
  unfold eps refine
  push_cast
  field_simp
  have hs : 1 ≤ ((H:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) H)]
  calc
    _ ≤ 4 * ((H:ℝ)+1)^2 * ((n:ℝ)+1)^2 := by
      rw [mul_assoc 4]
      nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg ((n:ℝ)+1))]
    _ ≤ _ := by nlinarith [show 0 ≤ ((H:ℝ)+1)^2*((n:ℝ)+1)^2 by positivity]

theorem double_budget (H n : ℕ) : eps (refine H n) + eps (refine H n) ≤ eps n := by
  rw [← two_mul]
  apply le_trans _ (linear_budget H n)
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) H)]) (eps_pos _).le

theorem product_bound {H n : ℕ} {x y u v : ℂ}
    (hx : ‖x‖ ≤ (H:ℝ)) (hy : ‖y‖ ≤ (H:ℝ))
    (hu : ‖u - x‖ ≤ eps (refine H n)) (hv : ‖v - y‖ ≤ eps (refine H n)) :
    ‖u*v - x*y‖ ≤ eps n := by
  have hv' : ‖v‖ ≤ (H:ℝ)+1 := by linarith [norm_le_norm_sub_add v y,eps_le_one (refine H n)]
  have he := (eps_pos (refine H n)).le
  calc
    _ = ‖(u-x)*v + x*(v-y)‖ := by congr 1; ring
    _ ≤ ‖(u-x)*v‖ + ‖x*(v-y)‖ := norm_add_le _ _
    _ ≤ eps (refine H n) * ((H:ℝ)+1) + H * eps (refine H n) := by
      rw [norm_mul, norm_mul]
      gcongr
    _ = (2 * (H:ℝ)+1) * eps (refine H n) := by ring
    _ ≤ 4 * ((H:ℝ)+1)^2 * eps (refine H n) :=
      mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α:=ℝ) H)]) he
    _ ≤ _ := linear_budget H n

theorem inverse_bound {H n : ℕ} {x : ℂ} {u : C}
    (hx : x ≠ 0 → 1 ≤ (H:ℝ) * ‖x‖) (hu : ‖cval u - x‖ ≤ eps (refine H n)) :
    ‖cval (guardedInv H u) - x⁻¹‖ ≤ eps n := by
  have hH : 0 ≤ (H:ℝ) := Nat.cast_nonneg _
  have he := (eps_pos (refine H n)).le
  have hb : 4*(H:ℝ)*‖cval u - x‖ ≤ 1 := calc
    _ ≤ 4*(H:ℝ)*eps (refine H n) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ 4*((H:ℝ)+1)^2*eps (refine H n) :=
      mul_le_mul_of_nonneg_right (by nlinarith) he
    _ ≤ _ := (linear_budget H n).trans (eps_le_one _)
  by_cases hx0 : x = 0
  · rw [hx0,sub_zero] at hb
    rw [cval_guardedInv_zero (by linarith : 2 * (H:ℝ) * ‖cval u‖ ≤ 1), hx0]
    simpa using (eps_pos n).le
  · have hs : 1 < 2 * (H:ℝ) * ‖cval u‖ := by
      have h := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add x (cval u)) hH
      rw [norm_sub_rev] at h
      linarith [hx hx0]
    have hu0 : cval u ≠ 0 := by intro e; norm_num [e] at hs
    have hix := (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hx0)).mpr (hx hx0)
    have hiu := (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hu0)).mpr hs.le
    rw [cval_guardedInv_pos hs, inv_sub_inv' hu0 hx0, norm_mul, norm_mul, norm_inv,
      norm_inv, norm_sub_rev]
    calc
      _ ≤ 2 * (H:ℝ) * eps (refine H n) * H := by gcongr
      _ = 2 * (H:ℝ)^2 * eps (refine H n) := by ring
      _ ≤ 4 * ((H:ℝ)+1)^2 * eps (refine H n) :=
        mul_le_mul_of_nonneg_right (by nlinarith) he
      _ ≤ _ := linear_budget H n

private theorem sqrt_one_side {a b δ : ℝ} (hδ : 0 ≤ δ) (h : a-b ≤ δ^2) :
    Real.sqrt a - Real.sqrt b ≤ δ := by
  have hsq : b ≤ (Real.sqrt b)^2 := by
    by_cases hb : 0 ≤ b
    · exact (Real.sq_sqrt hb).ge
    · exact (le_of_not_ge hb).trans (sq_nonneg _)
  rw [sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg hδ (Real.sqrt_nonneg b)]

theorem sqrt_bound {H n : ℕ} {x : ℂ} {u : C}
    (hu : ‖cval u - x‖ ≤ eps (refine H n)) :
    ‖cval (creal (grid u.1 (2*n+1))) - (Real.sqrt x.re : ℂ)‖ ≤ eps n := by
  have h₁ : |rval u.1 - x.re| ≤ (eps n / 2)^2 :=
    (Complex.abs_re_le_norm (cval u - x)).trans (hu.trans (square_budget H n))
  have h₂ : |Real.sqrt (rval u.1) - Real.sqrt x.re| ≤ eps n / 2 := by
    have hδ : 0 ≤ eps n / 2 := by linarith [eps_pos n]
    rw [abs_le] at h₁ ⊢
    exact ⟨by linarith [sqrt_one_side (a:=x.re) (b:=rval u.1) hδ (by linarith)],
      sqrt_one_side hδ h₁.2⟩
  have h₃ : |rval (grid u.1 (2*n+1)) - Real.sqrt (rval u.1)| ≤ eps n / 2 := by
    refine (grid_bound _ _).trans_eq ?_
    unfold eps
    push_cast
    field_simp
    ring
  rw [cval_creal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |rval (grid u.1 (2*n+1)) - Real.sqrt (rval u.1)| +
        |Real.sqrt (rval u.1) - Real.sqrt x.re| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

end QuantumCapacity.CircleApprox
