import QGapLetterStates

/-!
# Rearrangement of a block of independent conditional outputs

The site order is arbitrary. The map on the private classical labels is
separate from the site order, so a repeated hash can be kept intact.
-/
open Matrix Finset QGapCompiler
open QGap.Small (Plan)
open QGap.Resampling (Flags pmass coin)
open QGap.FlagBridge (rateOf weightOf)
noncomputable section
namespace QGap.Letter
set_option synthInstance.maxSize 8192

variable {N I T L D : Type} (f : N × T ≃ I)

def pairVec {A B : Type} : ((N → A) × (N → B)) ≃ (N → A × B) where
  toFun z n := (z.1 n,z.2 n)
  invFun z := (fun n => (z n).1,fun n => (z n).2)
  left_inv _ := rfl
  right_inv _ := rfl

def splitReg : Reg I ≃ (N → Reg T) where
  toFun r n := Sum.elim (fun i => r (.inl (f (n,i)))) (fun i => r (.inr (f (n,i))))
  invFun u := Sum.elim (fun i => u (f.symm i).1 (.inl (f.symm i).2))
    (fun i => u (f.symm i).1 (.inr (f.symm i).2))
  left_inv r := by funext i; cases i <;> simp
  right_inv u := by funext n i; cases i <;> simp

def splitFlags : Flags I ≃ (N → Flags T) where
  toFun r n i := r (i.1,f (n,i.2))
  invFun u i := u (f.symm i.2).1 (i.1,(f.symm i.2).2)
  left_inv r := by funext i; simp
  right_inv u := by funext n i; simp

variable [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

def splitSet : Finset I ≃ (N → Finset T) where
  toFun r n := univ.filter fun i => f (n,i) ∈ r
  invFun u := univ.filter fun i => (f.symm i).2 ∈ u (f.symm i).1
  left_inv r := by ext i; simp
  right_inv u := by funext n; ext i; simp

@[simp] lemma split_mem (s : Finset I) (n : N) (i : T) :
    i ∈ splitSet f s n ↔ f (n,i) ∈ s := by simp [splitSet]

def splitPublic : Public I ≃ (N → Public T) :=
  ((splitFlags f).prodCongr (((splitSet f).prodCongr (splitSet f)).trans pairVec)).trans pairVec

def splitPacket (l : D ≃ (N → L)) : Packet I D ≃ (N → Packet T L) :=
  ((((splitReg f).prodCongr l).trans pairVec).prodCongr (splitPublic f)).trans pairVec

variable [Fintype N]

omit [DecidableEq I] [DecidableEq T] in
lemma prod_sites {M : Type} [CommMonoid M] (g : I → M) :
    (∏ n, ∏ i, g (f (n,i))) = ∏ i, g i := by
  rw [← Fintype.prod_prod_type (fun z => g (f z)),Equiv.prod_comp]

omit [DecidableEq I] [DecidableEq T] in
lemma prod_flags (u v : I → ℚ) (z : Flags I) :
    (∏ n, pmass (flagProb (fun i => u (f (n,i))) (fun i => v (f (n,i)))) (splitFlags f z n)) =
    pmass (flagProb u v) z := by
  simp only [pmass,Fintype.prod_prod_type]
  rw [prod_comm]
  refine prod_congr rfl fun b _ => ?_
  exact prod_sites f (fun i => coin (flagProb u v (b,i)) (z (b,i)))

lemma prod_mask (p : I → ℝ) (A : Finset I) :
    (∏ n, QGapMasks.wt univ (fun i => p (f (n,i))) (splitSet f A n)) =
      QGapMasks.wt univ p A := by
  simp only [QGapMasks.wt,split_mem]
  exact prod_sites f (fun i => if i ∈ A then p i else 1-p i)

lemma prod_public (a : Plan) (u v : I → ℚ) (z : Public I) :
    (∏ n, publicProb a (fun i => u (f (n,i))) (fun i => v (f (n,i)))
      (splitPublic f z n)) = publicProb a u v z := by
  simp only [publicProb,masks,prod_mul_distrib]
  exact congrArg₂ (· * ·) (prod_flags f u v z.1) (congrArg₂ (· * ·)
    (prod_mask f (rateOf z.1) z.2.1) (prod_mask f (active a z.1) z.2.2))

lemma prod_weak (a : Plan) (x y : I → Bool) (A J : Finset I) (r c : Reg I) :
    (∏ n, weak a (fun i => x (f (n,i))) (fun i => y (f (n,i)))
      (splitSet f A n) (splitSet f J n) (splitReg f r n) (splitReg f c n)) =
    weak a x y A J r c := by
  simp only [weak,product,Matrix.of_apply,Fintype.prod_sum_type,sites,Sum.elim_inl,Sum.elim_inr,
    split_mem,prod_mul_distrib]
  exact congrArg₂ (· * ·)
    (prod_sites f (fun i => oneSite a (if i ∈ A then some (false,x i) else none)
      (r (.inl i)) (c (.inl i))))
    (prod_sites f (fun i => oneSite a (if i ∈ J then some (true,y i) else none)
      (r (.inr i)) (c (.inr i))))

lemma prod_selected (a : Plan) (bob : Bool) (x y : I → Bool) (z : Public I) (r c : Reg I) :
    (∏ n, selected a bob (fun i => x (f (n,i))) (fun i => y (f (n,i)))
      (splitPublic f z n) (splitReg f r n) (splitReg f c n)) =
      selected a bob x y z r c := by
  cases bob
  · exact prod_weak f a x y z.2.2 z.2.1 r c
  have he (n : N) : splitSet f ∅ n = ∅ := by ext i; simp
  have hu (n : N) : splitSet f univ n = univ := by ext i; simp
  simpa only [selected,ite_true,he,hu] using prod_weak f a x y ∅ univ r c

variable [DecidableEq L] [DecidableEq D]

omit [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T] in
lemma prod_tag (l : D ≃ (N → L)) (d : D) (r c : Reg I × D)
    (A : N → Mat (Reg T)) (B : Mat (Reg I))
    (h : (∏ n, A n (splitReg f r.1 n) (splitReg f c.1 n)) = B r.1 c.1) :
    (∏ n, tag (l d n) (A n) (splitReg f r.1 n,l r.2 n) (splitReg f c.1 n,l c.2 n)) =
      tag d B r c := by
  have entry {B L : Type} [DecidableEq L] (A : Mat B) (d : L) (i j : B × L) :
      tag d A i j = if i.2 = j.2 ∧ d = i.2 then A i.1 j.1 else 0 := by
    rw [tag,blockDiagonal_apply]
    split_ifs <;> simp_all
  simp only [entry,Fintype.prod_ite_zero,forall_and,← funext_iff,l.injective.eq_iff,h]

lemma prod_bundle (l : D ≃ (N → L)) (a : Plan) (bob : Bool)
    (u v : I → ℚ) (x y : I → Bool) (d : D) (r c : Packet I D) :
    (∏ n, bundle
      (publicProb a (fun i => u (f (n,i))) (fun i => v (f (n,i))))
      (fun z => tag (l d n) (selected a bob (fun i => x (f (n,i))) (fun i => y (f (n,i))) z))
      (splitPacket f l r n) (splitPacket f l c n)) =
    bundle (publicProb a u v) (fun z => tag d (selected a bob x y z)) r c := by
  change (∏ n, bundle _ _ ((splitReg f r.1.1 n,l r.1.2 n),splitPublic f r.2 n)
        ((splitReg f c.1.1 n,l c.1.2 n),splitPublic f c.2 n)) = _
  simp only [bundle,blockDiagonal_apply,Matrix.smul_apply,smul_eq_mul,
    Fintype.prod_ite_zero,← funext_iff,(splitPublic f).injective.eq_iff,
    prod_mul_distrib,← Complex.ofReal_prod,prod_public]
  split
  · exact congrArg (_ * ·) (prod_tag f l d r.1 c.1 _ _
      (prod_selected f a bob x y r.2 r.1.1 c.1.1))
  rfl

#print axioms prod_bundle
end QGap.Letter
