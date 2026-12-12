import QuantumCapacity.Compiler.TensorPower

/-! Both diagonal flag sums are marginals of one pure output matrix. The
auxiliary column index is allowed to purify an arbitrary joint input. -/
noncomputable section
namespace QuantumCapacity.Compiler
open QIT Matrix Finset
open scoped Matrix
variable {B E P F I J T : Type} [Fintype B] [Fintype E] [Fintype P]
  [Fintype F] [DecidableEq F] [Fintype I] [Fintype J] [Fintype T]

omit [Fintype B] [Fintype I] in
theorem trace_flagged (b : I × F ≃ B) (e : J × F ≃ E) (c : J × P ≃ T)
    (Z : Matrix (B × E) P ℂ) (M : F → Matrix I T ℂ)
    (h : ∀ i j s t p, Z (b (i,s), e (j,t)) p = if s = t then M s i (c (j,p)) else 0) :
    (partialTraceB (Z * Zᴴ)).submatrix b b = blockDiagonal (fun s => M s * (M s)ᴴ) := by
  ext ⟨i,s⟩ ⟨k,t⟩
  rw [submatrix_apply, partialTraceB, ← e.sum_comp, Fintype.sum_prod_type,
    blockDiagonal_apply]
  by_cases he : s = t
  · subst t
    rw [ite_eq_left rfl, Matrix.mul_apply]
    conv_rhs => rw [← c.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single s]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h, ite_true]
    · intro u _ hu
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h, ite_eq_right (Ne.symm hu),
        zero_mul, sum_const_zero]
    · simp
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro u _
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro p _
    rw [Matrix.conjTranspose_apply,h,h]
    by_cases hu : s = u
    · subst u
      simp [Ne.symm he]
    · simp [hu]

omit [Fintype E] [Fintype J] in
theorem trace_flagged_other (b : I × F ≃ B) (e : J × F ≃ E) (c : I × P ≃ T)
    (Z : Matrix (B × E) P ℂ) (M : F → Matrix J T ℂ)
    (h : ∀ i j s t p, Z (b (i,s), e (j,t)) p = if s = t then M s j (c (i,p)) else 0) :
    (partialTraceA (Z * Zᴴ)).submatrix e e = blockDiagonal (fun s => M s * (M s)ᴴ) := by
  let Z' : Matrix (E × B) P ℂ := Matrix.of fun ij p => Z (ij.2,ij.1) p
  have h' (j i t s p) :
      Z' (e (j,t),b (i,s)) p = if t = s then M t j (c (i,p)) else 0 := by
    change Z (b (i,s),e (j,t)) p = _
    rw [h]
    by_cases he : s = t
    · simp [he]
    · simp [he,Ne.symm he]
  exact trace_flagged e b c Z' M h'

end QuantumCapacity.Compiler
end
