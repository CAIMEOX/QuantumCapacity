import QGapReset

/-!
# The two entropy rules used for the weak quantum signals

The first register of the three-factor SSA calculation is A without B,
the middle is the intersection, and the last is B without A. Padding a
partial trace by vacuum has no effect on its nonzero spectrum.
-/
open Matrix Finset QGap.Activity QGapRel QGapNoise
open QGapCompiler (vn bits)
open scoped ComplexOrder
noncomputable section
namespace QGap.Reset

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W]

section Parts
variable (A B : Finset I)
abbrev L := A \ B
abbrev K := A ∩ B
abbrev F := B \ A

omit [Fintype I] in
lemma lak : L A B ∪ K A B = A := by ext; simp [L,K]; tauto
omit [Fintype I] in
lemma kbf : K A B ∪ F A B = B := by ext; simp [F,K]; tauto
omit [Fintype I] in
lemma lu : L A B ∪ B = A ∪ B := by ext; simp [L]
omit [Fintype I] in
lemma fu : F A B ∪ A = A ∪ B := by ext; simp [F]; tauto
omit [Fintype I] in
lemma dl : Disjoint (L A B) B := by
  exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 t
omit [Fintype I] in
lemma df : Disjoint (F A B) A := by
  exact disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 t
omit [Fintype I] in
lemma dlk : Disjoint (L A B) (K A B) :=
  (dl A B).mono_right inter_subset_right
omit [Fintype I] in
lemma dkf : Disjoint (K A B) (F A B) :=
  (df A B).symm.mono_left inter_subset_left

def forA := split (lak A B) (dlk A B)
def forB := split (kbf A B) (dkf A B)

def whole : At (L A B) × At (K A B) × At (F A B) ≃ At (A ∪ B) :=
  ((Equiv.refl _) |>.prodCongr (forB A B)).trans (split (lu A B) (dl A B))

omit [Fintype I] in
lemma whole_left (l : At (L A B)) (r : At (K A B) × At (F A B)) :
    whole A B (l,r) = glue (lu A B) l (forB A B r) := rfl

omit [Fintype I] in
lemma whole_right (l : At (L A B)) (k : At (K A B)) (f : At (F A B)) :
    whole A B (l,k,f) = glue (fu A B) f (forA A B (l,k)) := by
  rw [whole_left]
  apply Subtype.ext
  funext i
  change (if i ∈ L A B then l.1 i else
    if i ∈ K A B then k.1 i else f.1 i) =
      if i ∈ F A B then f.1 i else
        if i ∈ L A B then l.1 i else k.1 i
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
    simp [L,F,K,hA,hB]
  rw [k.2 i (by simp [K,hA]), f.2 i (by simp [F,hB])]

def state3 (M : State I) := (red (A ∪ B) M).submatrix (whole A B) (whole A B)
def stateA (M : State I) := (red A M).submatrix (forA A B) (forA A B)
def stateB (M : State I) := (red B M).submatrix (forB A B) (forB A B)

lemma state3_left (M : State I) : trL (state3 A B M) = stateB A B M := by
  ext r c
  exact (trace_of_more (lu A B) (dl A B) M (forB A B r) (forB A B c)).symm

lemma state3_right (M : State I) : trF (state3 A B M) = stateA A B M := by
  ext r c
  simp only [trF,state3,stateA,Matrix.submatrix_apply,Matrix.of_apply, whole_right]
  rw [trace_of_more (fu A B) (df A B) M]

lemma stateA_left (M : State I) : trL (stateA A B M) = red (K A B) M := by
  ext r c
  exact (trace_of_more (lak A B) (dlk A B) M r c).symm

lemma drop_eq (P : Law W) (M : W → State I) :
    dropMean P.p (fun w => state3 A B (M w)) = stateA A B (average P M) := by
  ext r c
  simp only [dropMean,state3_right,stateA,Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,red_mean]

end Parts

theorem vn_parts {X : Type} [Fintype X] [DecidableEq X]
    (A : Finset I) (M : State I) (f : X ≃ At A) (h : Admissible M) :
    vn ((red A M).submatrix f f) = vn (complexify (reset A M)) := by
  have he := QGapFee.vn_reindex f.symm (red A M) (red_pos A h)
  rw [Matrix.reindex_apply,Equiv.symm_symm] at he
  exact he.trans (red_vn A h)

/-- Specialization of the matrix SSA theorem to the registers in Q4.
This is the labelled inequality in bits, including the empty masks. -/
theorem monotone (P : Law W) (M : W → State I)
    (ha : ∀ w, Admissible (M w)) (ht : Admissible (average P M)) (A B : Finset I) :
    P.E (fun w => bits (vn (complexify (reset (A ∪ B) (M w))))) +
      bits (vn (complexify (reset (A ∩ B) (average P M)))) ≤
    bits (vn (complexify (reset A (average P M)))) +
      P.E (fun w => bits (vn (complexify (reset B (M w))))) := by
  have hs := labelled P.p (fun i => state3 A B (M i)) P.nn
    (fun i => (red_pos (A ∪ B) (ha i)).submatrix (whole A B))
  have h3 (i : W) : vn (state3 A B (M i)) = vn (complexify (reset (A ∪ B) (M i))) :=
    vn_parts _ _ _ (ha i)
  have hB (i : W) : vn (stateB A B (M i)) = vn (complexify (reset B (M i))) :=
    vn_parts _ _ _ (ha i)
  have hA : vn (stateA A B (average P M)) = vn (complexify (reset A (average P M))) :=
    vn_parts _ _ _ ht
  rw [drop_eq A B P M,stateA_left,hA,red_vn _ ht] at hs
  simp only [state3_left,h3,hB,mul_sub,sum_sub_distrib,K] at hs
  simp only [bits,Law.E,Law.raw,← mul_div_assoc,← sum_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [hs]

/-- Concrete entropy function used by both sides of the gap reduction. -/
def quantum (I : Type) [Fintype I] [DecidableEq I] : MatrixEntropy I where
  bits A := bits (vn A)
  qubit := QGapCompiler.qubit
  labelled := monotone

#print axioms monotone
#print axioms quantum
end QGap.Reset
