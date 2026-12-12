import QGapLetterStates

/-! Exact entropy of the classical label plus the quantum register.
The conditional law on a null label is never used with positive weight. -/
open Matrix Finset QGapCompiler QGap.Activity QGapNoise
open scoped ComplexOrder
noncomputable section
namespace QGap.Letter

section
variable {B L Ω : Type} [Fintype Ω] (P : Law Ω)

def mean (A : Ω → Mat B) := ∑ w, (P.p w : ℂ) • A w

lemma mean_complex {I : Type} (A : Ω → State I) :
    mean P (fun w => complexify (A w)) = complexify (average P A) := by
  ext i j
  simp only [mean,complexify,average,Law.E,Law.raw,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.map_apply,Matrix.of_apply,Complex.ofReal_sum,Complex.ofReal_mul]

lemma mean_pos {A : Ω → Mat B} (h : ∀ w, (A w).PosSemidef) :
    (mean P A).PosSemidef :=
  QGapFee.sum_pos _ (fun w => (h w).smul (Complex.nonneg_iff.mpr ⟨P.nn w,rfl⟩)) _

lemma mean_trace [Fintype B] {A : Ω → Mat B} (h : ∀ w, (A w).trace = 1) :
    (mean P A).trace = 1 := by
  simp only [mean,Matrix.trace_sum,Matrix.trace_smul,h,smul_eq_mul,mul_one,
    ← Complex.ofReal_sum,P.total,Complex.ofReal_one]

variable [DecidableEq L] (Y : Ω → L) (A : Ω → Mat B)

def fiber (l : L) := univ.filter (fun w => Y w = l)
def part (l : L) := ∑ w ∈ fiber Y l, (P.p w : ℂ) • A w

lemma mean_tag : mean P (fun w => tag (Y w) (A w)) = blockDiagonal (part P Y A) := by
  ext ⟨i,l⟩ ⟨j,m⟩
  simp only [mean,part,tag,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,blockDiagonal_apply]
  by_cases h : l = m
  · subst m
    simp only [ite_true,fiber,sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split <;> simp
  simp [h]

lemma part_pos (h : ∀ w, (A w).PosSemidef) (l : L) :
    (part P Y A l).PosSemidef :=
  QGapFee.sum_pos _ (fun w => (h w).smul (Complex.nonneg_iff.mpr ⟨P.nn w,rfl⟩)) _

lemma part_given (w : Ω) (hw : 0 < P.p w) :
    part P Y A (Y w) = ((P.mass ((symbolCell Y).cell w) : ℝ):ℂ) •
      mean (restrict P (symbolCell Y) w) A := by
  classical
  have hm := P.pos_cell (symbolCell Y) hw
  rw [mean,QGap.Activity.restrict,dite_eq_left hm,smul_sum]
  change (∑ u ∈ (symbolCell Y).cell w, (P.p u : ℂ) • A u) =
    ∑ u, ((P.mass ((symbolCell Y).cell w):ℝ):ℂ) • (((if u ∈ (symbolCell Y).cell w then P.p u / P.mass ((symbolCell Y).cell w)
      else 0 : ℝ) : ℂ) • A u)
  conv_lhs =>
    rw [← univ_inter ((symbolCell Y).cell w),← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split
  · rw [smul_smul,← Complex.ofReal_mul,mul_div_cancel₀ _ hm.ne']
  simp

variable [Fintype B] [DecidableEq B] [Fintype L]

lemma part_sum :
    ∑ l, vn (part P Y A l) =
      P.E (fun w => vn (part P Y A (Y w)) / P.mass ((symbolCell Y).cell w)) := by
  let g := fun l => vn (part P Y A l) / P.mass (fiber Y l)
  have one (l : L) : vn (part P Y A l) = ∑ w ∈ fiber Y l, P.p w * g l := by
    rw [← sum_mul]
    change _ = P.mass (fiber Y l) * (_ / P.mass (fiber Y l))
    by_cases h : P.mass (fiber Y l) = 0
    · have he : part P Y A l = 0 := by
        refine sum_eq_zero fun w hw => ?_
        have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => P.nn i)).mp h w hw
        rw [hz,Complex.ofReal_zero,zero_smul]
      rw [he,h,QGapFee.vn_zero,zero_mul]
    exact (mul_div_cancel₀ _ h).symm
  rw [sum_congr rfl (fun l _ => one l)]
  change _ = ∑ w, P.p w * g (Y w)
  simp only [fiber,sum_filter]
  rw [sum_comm]
  simp

theorem cq_entropy (h : ∀ w, Valid (A w)) :
    vn (mean P (fun w => tag (Y w) (A w))) =
      P.E (fun w => vn (mean (restrict P (symbolCell Y) w) A)) -
        P.E (fun w => Real.log (P.mass ((symbolCell Y).cell w))) := by
  rw [mean_tag,vn_blocks _ (part_pos P Y A (fun w => (h w).1)),part_sum,← P.E_sub]
  refine P.E_congr fun w hw => ?_
  have hm := P.pos_cell (symbolCell Y) hw
  rw [part_given P Y A w hw,vn_scale _ (mean_pos _ (fun i => (h i).1)) hm,
    mean_trace _ (fun i => (h i).2.1),Complex.one_re]
  field_simp

omit [Fintype L] [DecidableEq L] in
theorem cq_unit (h : ∀ w, Valid (A w)) :
    vn (mean P (fun w => tag () (A w))) = vn (mean P A) := by
  rw [mean_tag P (fun _ => ()) A,vn_blocks _ (part_pos _ _ _ (fun w => (h w).1))]
  simp [part,fiber,mean]

end
#print axioms cq_entropy
#print axioms cq_unit
end QGap.Letter
