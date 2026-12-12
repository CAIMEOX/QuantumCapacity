import QGapCompilerComparison

/-! A quantitative, trace-preserving rational approximation. The
rounding is entrywise and uses only floors. The imaginary part is
rounded by an odd function to preserve Hermitian symmetry exactly. -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler
namespace Rational

def Pair (z : ℂ) := (∃ q : ℚ, z.re = (q : ℝ)) ∧ (∃ q : ℚ, z.im = (q : ℝ))

lemma zero : Pair 0 := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
lemma one : Pair 1 := ⟨⟨1,by simp⟩,⟨0,by simp⟩⟩

lemma Pair.add {z w : ℂ} (h : Pair z) (k : Pair w) : Pair (z+w) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := k
  exact ⟨⟨a+c,by simp [ha,hc]⟩,⟨b+d,by simp [hb,hd]⟩⟩

lemma Pair.sub {z w : ℂ} (h : Pair z) (k : Pair w) : Pair (z-w) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := k
  exact ⟨⟨a-c,by simp [ha,hc]⟩,⟨b-d,by simp [hb,hd]⟩⟩

lemma Pair.scale {z : ℂ} (h : Pair z) (q : ℚ) : Pair ((q : ℂ) * z) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  exact ⟨⟨q*a,by simp [ha]⟩,⟨q*b,by simp [hb]⟩⟩

lemma pair_sum {I : Type*} (s : Finset I) (f : I → ℂ) (h : ∀ i, Pair (f i)) :
    Pair (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

def cut (N : ℕ) (x : ℝ) : ℚ := (⌊x * N⌋:ℚ) / N

def nearby (N : ℕ) (z : ℂ) : ℂ :=
  ⟨cut N z.re, ((cut N z.im - cut N (-z.im))/2 : ℚ)⟩

lemma pair_nearby (N : ℕ) (z : ℂ) : Pair (nearby N z) :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

lemma nearby_star (N : ℕ) (z : ℂ) : star (nearby N z) = nearby N (star z) := by
  apply Complex.ext <;> simp [nearby]
  ring

lemma cut_bound {N : ℕ} (h : 0 < N) (x : ℝ) :
    |(cut N x : ℝ) - x| ≤ (N:ℝ)⁻¹ := by
  have hn : (0:ℝ) < N := by positivity
  unfold cut
  push_cast
  rw [abs_le]
  have h0 := Int.lt_floor_add_one (x*(N:ℝ))
  have h1 := Int.floor_le (x*(N:ℝ))
  generalize ⌊x * (N:ℝ)⌋ = z at h0 h1 ⊢
  constructor <;> field_simp <;> linarith

lemma nearby_bound {N : ℕ} (h : 0 < N) (z : ℂ) : ‖nearby N z - z‖ ≤ 2 * (N:ℝ)⁻¹ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  refine add_le_add (cut_bound h z.re) ?_
  simp only [nearby, Complex.sub_im, Rat.cast_div, Rat.cast_ofNat, Rat.cast_sub]
  obtain ⟨a,b⟩ := abs_le.mp (cut_bound h z.im)
  obtain ⟨c,d⟩ := abs_le.mp (cut_bound h (-z.im))
  exact abs_le.mpr ⟨by linarith only [a,d], by linarith only [b,c]⟩

section TP
variable {A B : Type*} [DecidableEq A] [Fintype B] [DecidableEq B]

def repair (Y : Choi A B) (b : B) : Choi A B := Matrix.of fun i j =>
  Y i j + if i.2 = b ∧ j.2 = b then
    (1 : Square A) i.1 j.1 - part Y i.1 j.1 else 0

def rounded (M : Choi A B) (b : B) (N : ℕ) := repair (M.map (nearby N)) b

lemma repaired_tp (Y : Choi A B) (b : B) : part (repair Y b) = 1 := by
  ext i j
  simp only [part, repair, Matrix.of_apply, sum_add_distrib, and_self, sum_ite_eq',
    mem_univ, ite_true, add_sub_cancel]

lemma rounded_pair (M : Choi A B) (b : B) (N : ℕ) (i j : A × B) :
    Pair (rounded M b N i j) := by
  rw [rounded, repair, Matrix.of_apply, Matrix.map_apply]
  refine (pair_nearby _ _).add ?_
  split
  · refine Pair.sub ?_ (pair_sum _ _ fun t => pair_nearby N (M (i.1,t) (j.1,t)))
    rw [Matrix.one_apply]
    split
    · exact one
    · exact zero
  · exact zero

lemma rounded_adj {M : Choi A B} (hm : M.IsHermitian) (b : B) (N : ℕ) :
    (rounded M b N).IsHermitian := by
  ext i j
  simp only [rounded, repair, part, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.map_apply,
    star_add, apply_ite star, star_sub, star_sum, nearby_star, hm.apply, Matrix.one_apply,
    star_one, star_zero]
  simp only [and_comm, eq_comm]

lemma rounded_bound {M : Choi A B} (hm : Channel M) (b : B) {N : ℕ} (h : 0 < N) (i j : A × B) :
    ‖rounded M b N i j - M i j‖ ≤ 2 * (1 + Fintype.card B : ℝ) * (N:ℝ)⁻¹ := by
  let Y := M.map (nearby N)
  have hY (i j : A × B) : ‖Y i j - M i j‖ ≤ 2 * (N:ℝ)⁻¹ := nearby_bound h _
  have ht : part M = 1 := by
    ext x y
    rw [part, Matrix.of_apply, hm.tp, Matrix.one_apply]
  rw [rounded, repair, Matrix.of_apply, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (hY i j)
    (show _ ≤ (Fintype.card B:ℝ) * (2 * (N:ℝ)⁻¹) from ?_)).trans_eq ?_)
  · split
    · rw [← ht, part, part, Matrix.of_apply, Matrix.of_apply, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun t _ => by rw [norm_sub_rev]; exact hY _ _
    · rw [norm_zero]; positivity
  · ring

end TP
end Rational
end QGapCompiler

#print axioms QGapCompiler.Rational.repaired_tp
#print axioms QGapCompiler.Rational.rounded_bound
