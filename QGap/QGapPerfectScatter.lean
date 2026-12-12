import QGapPerfectProduct

/-!
# The same binary matrix acts on each input letter

The bijection o numbers all input X positions by call and within-call
coordinate. The right quantum register uses the possibly cross-call
permutation p. The classical hash has no dependence on p or the flags.
-/
open Finset Real QGap.Activity QGap.FlagBridge QGap.FlagBridge.Experiment
open QGap.Resampling (Flags)
open QGapHash (Bit Code applyCode)
open scoped BigOperators
noncomputable section
namespace QGap.Perfect

variable {ι K A C I J : Type} [Fintype ι] [LinearOrder ι] [Fintype K] [Nonempty K]
  [Fintype A] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
  (l : Levels) (p : Equiv.Perm ι) (tag : K → ι → A)
  (o : C × I ≃ ι) (M : Code I J) (q : Probe (experiment l p tag))

def bitRecode : Bool ≃ Bit where
  toFun b := if b then 0 else 1
  invFun b := decide (b = 0)
  left_inv := by decide
  right_inv := by decide

lemma recode_polarity (b : Bool) : QGapHash.polarity (bitRecode b) = QGapNoise.spin b := by
  cases b <;> simp [bitRecode,QGapHash.polarity,QGapNoise.spin]

def scatter (o : C × I ≃ ι) : (ι → Bool) ≃ (C → QGapHash.Bits I) :=
  (Equiv.arrowCongr o.symm bitRecode).trans (Equiv.curry C I Bit)

def hashAll (x : ι → Bool) (v : C) := applyCode M (scatter o x v)

omit [Fintype ι] [LinearOrder ι] [Fintype C] [DecidableEq C] [DecidableEq I]
  [Fintype J] [DecidableEq J] in
lemma hashAll_local (x : ι → Bool) (v : C) :
    hashAll o M x v = applyCode M (fun i => bitRecode (x (o (v,i)))) := rfl

lemma scatter_uniform (f : Flags ι) : UniformVector ((experiment l p tag).given f)
    (fun w => scatter o w.2.1) := by
  intro g
  rw [given_E l p tag f (fun _ b => g (scatter o b)),QGap.Resampling.E_const]
  have h : QGap.Resampling.E (fair ι) (fun x => g (scatter o x)) =
      𝔼 x, g (scatter o x) := by
    simp only [QGap.Resampling.E,fair_mass,Fintype.expect_eq_sum_div_card,← mul_sum,
      prod_const,card_univ,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,
      mul_one,inv_pow,div_eq_inv_mul]
  exact h.trans (Fintype.expect_equiv (scatter o) _ g (fun _ => rfl))

def regroup (p : Equiv.Perm ι) (o : C × I ≃ ι) :
    Basis (ι ⊕ ι) ≃ Basis ι × (C → Basis I) where
  toFun r := (fun j => r (.inl j),fun v i => r (.inr (p (o (v,i)))))
  invFun b := Sum.elim b.1 (fun j => Function.uncurry b.2 (o.symm (p.symm j)))
  left_inv r := by
    funext j
    cases j <;> simp [Function.uncurry]
  right_inv b := by
    refine Prod.ext rfl ?_
    funext v i
    simp

omit [LinearOrder ι] in
lemma vac_prod (r c : Basis ι) :
    ∏ i, vac (r i) (c i) = if r = 0 ∧ c = 0 then 1 else 0 := by
  simp only [vac,prod_boole,mem_univ,true_implies,forall_and,funext_iff,Pi.zero_apply]

omit [DecidableEq I] [DecidableEq C] in
lemma scattered_register (w : Source K ι) (r c : Basis (ι ⊕ ι)) :
    q.perInput ∅ univ w r c =
      (if (regroup p o r).1 = 0 ∧ (regroup p o c).1 = 0 then 1 else 0) *
      ∏ v, wire q.u l.γ (scatter o w.2.1 v) ((regroup p o r).2 v) ((regroup p o c).2 v) := by
  let a := fun j => QGapSignals.singleDensity q.u
    (l.γ * QGapNoise.spin ((experiment l p tag).Y w j)) (r (.inr j)) (c (.inr j))
  have ht : q.u ∈ Set.Icc (0:ℝ) 1 := ⟨q.hu.le,q.hu'.le.trans (by norm_num)⟩
  simp only [Probe.perInput,Matrix.of_apply,notMem_empty,ite_false,mem_univ,ite_true,
    vac_prod (fun i => r (.inl i)) (fun i => c (.inl i))]
  congr 1
  change (∏ j, a j) = _
  rw [← Equiv.prod_comp p a, ← Equiv.prod_comp o (fun i => a (p i)),Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  change (∏ i, a (p (o (v,i)))) = ∏ i, QGapHash.rho q.u l.γ
    (bitRecode (w.2.1 (o (v,i)))) (r (.inr (p (o (v,i))))) (c (.inr (p (o (v,i)))))
  refine prod_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (rho_entry ht l.γ (bitRecode (w.2.1 (o (v,i))))
    (r (.inr (p (o (v,i))))) (c (.inr (p (o (v,i)))))).symm
  rw [recode_polarity]
  simp only [a,Y_matched]
  rfl

omit [DecidableEq J] in
theorem scattered_cq (s : Entropy) (f : Flags ι) :
    cq s ((experiment l p tag).given f) (via (hashAll o M)) (q.perInput ∅ univ) =
      Fintype.card C * oneCall s q.u l.γ M := by
  exact joint_cq s ((experiment l p tag).given f) (fun w => scatter o w.2.1) (applyCode M)
    (regroup p o) 0 (q.perInput ∅ univ) (wire q.u l.γ)
    (scattered_register l p tag o q) (scatter_uniform l p tag o f)
    (state_physical ⟨q.hu.le,q.hu'.le.trans (by norm_num)⟩
      (by rw [abs_of_nonneg l.γ_lo]; exact l.γ_hi.le))

#print axioms scatter_uniform
#print axioms scattered_register
#print axioms scattered_cq
end QGap.Perfect
