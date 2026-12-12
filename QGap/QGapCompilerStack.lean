import QGapCompilerReplacement

/-! Tensor powers of arbitrary unnormalized Choi matrices. Changing
one coordinate is factored as processing all the other coordinates
first and then applying one_replacement to the same remaining input. -/
noncomputable section
open Matrix Finset
open scoped ComplexConjugate ComplexOrder
namespace QGapCompiler

section Stack
variable {N A B : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

def stack (J : N → Choi A B) : Choi (N → A) (N → B) :=
  Matrix.of fun x y => ∏ i, J i (x.1 i,x.2 i) (y.1 i,y.2 i)

lemma stack_channel {J : N → Choi A B} (h : ∀ i, Channel (J i)) : Channel (stack J) := by
  constructor
  · choose G hg using fun i => QGapFee.factor _ (h i).positive
    let V : Matrix ((N → A) × (N → B)) (N → A × B) ℂ :=
      Matrix.of fun i j => ∏ n, G n (i.1 n,i.2 n) (j n)
    have he : stack J = V * Vᴴ := by
      ext x y
      simp only [stack, Matrix.of_apply, hg, Matrix.mul_apply, Matrix.conjTranspose_apply,
        V, star_prod, ← prod_mul_distrib]
      rw [Fintype.prod_sum]
    rw [he]
    exact posSemidef_self_mul_conjTranspose _
  · intro x y
    simp only [stack, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun i b => J i (x i,b) (y i,b))]
    simp only [fun i => (h i).tp, prod_ite_zero, prod_const_one, mem_univ, forall_const,
      ← funext_iff]

abbrev Rest (i : N) := {j // j ≠ i}

def cutWord (i : N) (A : Type*) : (N → A) ≃ A × (Rest i → A) where
  toFun x := (x i,fun j => x j)
  invFun x j := if h : j = i then x.1 else x.2 ⟨j,h⟩
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.property]

omit [Fintype N] [Fintype A] [DecidableEq A] in
lemma join_here (i : N) (x : A) (u : Rest i → A) : (cutWord i A).symm (x,u) i = x := by
  simp [cutWord]

omit [Fintype N] [Fintype A] [DecidableEq A] in
lemma join_there (i : N) (x : A) (u : Rest i → A) (j : Rest i) :
    (cutWord i A).symm (x,u) j = u j := by
  simp [cutWord, j.property]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma stack_split (J : N → Choi A B) (i : N) (x y : A) (u v : Rest i → A) (b c : B)
    (s t : Rest i → B) :
    stack J ((cutWord i A).symm (x,u),(cutWord i B).symm (b,s))
      ((cutWord i A).symm (y,v),(cutWord i B).symm (c,t)) =
      stack (fun j : Rest i => J j) (u,s) (v,t) * J i (x,b) (y,c) := by
  simp only [stack, Matrix.of_apply]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  simp only [join_here]
  congr 1
  rw [Finset.prod_subtype (p := fun j => j ≠ i) (F := inferInstance) (univ.erase i) (by simp)]
  simp only [join_there]

end Stack

section Cut
variable {R N A B : Type*} [Fintype R] [DecidableEq R] [Fintype N] [DecidableEq N]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def cutInput (i : N) (R A : Type*) :
    (R × A) × (Rest i → A) ≃ R × (N → A) where
  toFun x := (x.1.1, (cutWord i A).symm (x.1.2,x.2))
  invFun x := ((x.1, (cutWord i A x.2).1), (cutWord i A x.2).2)
  left_inv x := by simp
  right_inv x := by simp

def cutOutput (i : N) (R B : Type*) :
    (R × (Rest i → B)) × B ≃ R × (N → B) where
  toFun x := (x.1.1, (cutWord i B).symm (x.2,x.1.2))
  invFun x := ((x.1, (cutWord i B x.2).2), (cutWord i B x.2).1)
  left_inv x := by simp
  right_inv x := by simp

def switch (R A T : Type*) : (R × T) × A ≃ (R × A) × T where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq R] [DecidableEq N] in
lemma Density.permute {M : Square R} (h : Density M) (e : N ≃ R) :
    Density (M.submatrix e e) := by
  refine ⟨h.positive.submatrix _,?_⟩
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    (Equiv.sum_comp e (fun i => M i i)).trans h.total

def pending (i : N) (J : Rest i → Choi A B) (M : Square (R × (N → A))) :=
  let U := M.submatrix (cutInput i R A) (cutInput i R A)
  let e := switch R A (Rest i → B)
  (act (stack J) U).submatrix e e

lemma pending_density (i : N) {J : Rest i → Choi A B} (hj : ∀ j, Channel (J j))
    {M : Square (R × (N → A))} (hm : Density M) :
    Density (pending i J M) :=
  ((stack_channel hj).output (hm.permute (cutInput i R A))).permute _

omit [Fintype R] [DecidableEq R] [DecidableEq B] [DecidableEq A] [Fintype B] in
lemma act_stack_split (i : N) (J : N → Choi A B) (M : Square (R × (N → A)))
    (r s : (R × (Rest i → B)) × B) :
    act (stack J) M (cutOutput i R B r) (cutOutput i R B s) =
      act (J i) (pending i (fun j => J j) M) r s := by
  rcases r with ⟨⟨r,u⟩,b⟩
  rcases s with ⟨⟨s,v⟩,c⟩
  have hc (r : R) (u : Rest i → B) (b : B) :
      cutOutput i R B ((r,u),b) = (r,(cutWord i B).symm (b,u)) := rfl
  have ht (f : (N → A) → ℂ) : (∑ x, f x) =
      ∑ a, ∑ t, f ((cutWord i A).symm (a,t)) := by
    rw [← Equiv.sum_comp (cutWord i A).symm, Fintype.sum_prod_type]
  rw [hc,hc, act, Matrix.of_apply, ht]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => enter [2,m]; rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [stack_split, pending, Matrix.submatrix_apply, act, Matrix.of_apply, sum_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [← mul_assoc]
  rfl

lemma stack_vn (i : N) {J : N → Choi A B} (hj : ∀ i, Channel (J i))
    {M : Square (R × (N → A))} (hm : Density M) :
    vn (act (stack J) M) = vn (act (J i) (pending i (fun j => J j) M)) := by
  apply vn_reindex _ _ ((stack_channel hj).output hm).positive.isHermitian
    ((hj i).output (pending_density i (fun j => hj j) hm)).positive.isHermitian
    (cutOutput i R B)
  exact act_stack_split i J M

#print axioms stack_channel
#print axioms stack_vn
end Cut
end QGapCompiler
