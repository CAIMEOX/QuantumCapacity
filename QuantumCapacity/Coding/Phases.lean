import QGapCollision

/-! A finite family of independent fourth roots of unity. Distinct ordered
pairs have orthogonal nonconstant characters, including a pair and its
reverse. This will be used to construct a code, with no shared randomness. -/
noncomputable section
namespace QuantumCapacity.Coding.Phases
open QGapCollision Finset
open scoped ComplexConjugate

variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]

abbrev Draw (A : Type*) := A → ZMod 4

def key (t : Draw A) (a : A) : ℂ := ZMod.stdAddChar (t a)
def charge (a b x : A) : ZMod 4 := (if x = a then 1 else 0) - (if x = b then 1 else 0)
def mode (t : Draw A) (g : Draw A) := ∏ x, ZMod.stdAddChar (t x * g x)

theorem key_pair (t : Draw A) (a b : A) :
    key t a * conj (key t b) = mode t (charge a b) := by
  simp only [mode, charge, mul_sub, ← character_mul, prod_mul_distrib, ← map_prod]
  simp [key, mul_ite, apply_ite ZMod.stdAddChar]

theorem mode_orthogonal (g h : Draw A) :
    cav (fun t => mode t g * conj (mode t h)) = if g = h then 1 else 0 := by
  simp only [mode, map_prod, ← prod_mul_distrib]
  rw [cav_prod (fun x k => ZMod.stdAddChar (k * g x) * conj (ZMod.stdAddChar (k * h x)))]
  simp only [character_orth, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, ← funext_iff]

omit [Fintype A] in
theorem charge_zero_iff {a b : A} : charge a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    have := congrFun h a
    simp [charge, hab, show (1 : ZMod 4) ≠ 0 by decide] at this
  · rintro rfl
    ext x
    simp [charge]

omit [Fintype A] in
theorem charge_identifies {a b c d : A} (hab : a ≠ b) (h : charge a b = charge c d) :
    a = c ∧ b = d := by
  have ha := congrFun h a
  have hb := congrFun h b
  constructor
  · by_contra hac
    simp only [charge, ite_true, eq_self, ite_eq_right hab, ite_eq_right hac] at ha
    split at ha <;> revert ha <;> decide
  · by_contra hbd
    simp only [charge, ite_true, eq_self, ite_eq_right (Ne.symm hab), ite_eq_right hbd] at hb
    split at hb <;> revert hb <;> decide

theorem pairing_mean (a b : A) :
    cav (fun t => key t a * conj (key t b)) = if a = b then 1 else 0 := by
  have h := mode_orthogonal (charge a b) 0
  have hz (t : Draw A) : mode t 0 = 1 := by simp [mode]
  simp only [hz, map_one, mul_one, charge_zero_iff] at h
  simpa only [key_pair] using h

def centered (t : Draw A) (a b : A) := if a = b then 0 else key t a * conj (key t b)

omit [Fintype A] in
theorem centered_eq (t : Draw A) (a b : A) :
    centered t a b = key t a * conj (key t b) - (if a = b then 1 else 0) := by
  by_cases h : a = b
  · simp [centered, h, key, character_mul]
  · simp [centered, h]

theorem centered_orthogonal (a b c d : A) :
    cav (fun t => centered t a b * conj (centered t c d)) =
      if a ≠ b ∧ a = c ∧ b = d then 1 else 0 := by
  by_cases h : a = b
  · simp [h, centered, cav_const]
  by_cases h' : c = d
  · have hn : ¬(a = c ∧ b = d) := fun ⟨h₁, h₂⟩ => h (h₁.trans (h'.trans h₂.symm))
    simp [centered, h, h', cav_const, h' ▸ hn]
  have he : charge a b = charge c d ↔ a = c ∧ b = d :=
    ⟨charge_identifies h, fun ⟨h₁,h₂⟩ => by rw [h₁, h₂]⟩
  simp only [centered, ite_eq_right h, ite_eq_right h', key_pair, mode_orthogonal, he]
  simp [h]

/-- Dropping the deterministic diagonal can only decrease the variance. -/
theorem variance (f g : I → A)
    (hinj : ∀ i j, f i = f j → g i = g j → i = j) (x : I → ℂ) :
    avg (fun t => ‖∑ i, centered t (f i) (g i) * x i‖ ^ 2) ≤ ∑ i, ‖x i‖ ^ 2 := by
  classical
  have hn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, Complex.mul_conj]
  let a (i : I) : ℝ := if f i ≠ g i then ‖x i‖ ^ 2 else 0
  have he : avg (fun t => ‖∑ i, centered t (f i) (g i) * x i‖ ^ 2) = ∑ i, a i := by
    apply Complex.ofReal_injective
    simp only [cav_real, hn, Complex.ofReal_sum, map_sum, map_mul, sum_mul_sum, cav_sum]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [mul_mul_mul_comm (centered _ (f i) (g i)) (x i), cav_mul, centered_orthogonal]
    rw [sum_eq_single i]
    · by_cases h : f i = g i <;> simp [a, h, hn]
    · intro j _ hj
      rw [ite_eq_right (fun h => hj (hinj i j h.2.1 h.2.2).symm), zero_mul]
    · simp
  rw [he]
  exact sum_le_sum fun i _ => by unfold a; split <;> [exact le_rfl; exact sq_nonneg _]

end QuantumCapacity.Coding.Phases
end
