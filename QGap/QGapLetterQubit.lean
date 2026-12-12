import QGapLetterData
import QGapFeeProduct

/-!
# Product states for the weak signals

Each coordinate is a vacuum, the pure X state, or the Y density with
noise already averaged out. All parameters come from the single plan.
-/
noncomputable section
open Matrix Finset QGapCompiler QGapSignals QGap.Activity QGap.Small
open scoped ComplexOrder
namespace QGap.Letter

abbrev Mat (B : Type) := Matrix B B ℂ
def Valid {B : Type} [Fintype B] (A : Mat B) :=
  A.PosSemidef ∧ A.trace = 1 ∧ algebraic A

section Algebraic

def Alg (x : ℝ) := IsAlgebraic ℚ (x : ℂ)

lemma alg_rat (r : ℚ) : Alg r := by
  unfold Alg
  rw [Complex.ofReal_ratCast]
  exact isAlgebraic_ratCast ℚ r

lemma alg_zero : Alg 0 := by unfold Alg; rw [Complex.ofReal_zero]; exact isAlgebraic_zero
lemma alg_one : Alg 1 := by unfold Alg; rw [Complex.ofReal_one]; exact isAlgebraic_one

variable {x y : ℝ}
lemma Alg.add (hx : Alg x) (hy : Alg y) : Alg (x+y) := by
  unfold Alg at *
  rw [Complex.ofReal_add]
  exact hx.add hy

lemma Alg.sub (hx : Alg x) (hy : Alg y) : Alg (x-y) := by
  unfold Alg at *
  rw [Complex.ofReal_sub]
  exact hx.sub hy

lemma Alg.mul (hx : Alg x) (hy : Alg y) : Alg (x*y) := by
  unfold Alg at *
  rw [Complex.ofReal_mul]
  exact hx.mul hy

lemma Alg.pow (hx : Alg x) (n : ℕ) : Alg (x^n) := by
  unfold Alg at *
  rw [Complex.ofReal_pow]
  exact hx.pow n

lemma Alg.sqrt (hx : Alg x) (hn : 0 ≤ x) : Alg (Real.sqrt x) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow,Real.sq_sqrt hn]
  exact hx

lemma Alg.half (hx : Alg x) : Alg (x/2) := by
  rw [div_eq_mul_inv]
  exact hx.mul (by simpa using alg_rat (2:ℚ)⁻¹)

lemma alg_prod {I : Type} [Fintype I] {f : I → ℂ} (h : ∀ i, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∏ i, f i) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [prod_empty]; exact isAlgebraic_one
  | @insert i s hi ih => rw [prod_insert hi]; exact (h i).mul ih

lemma alg_rprod {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Alg (f i)) :
    Alg (∏ i, f i) := by
  unfold Alg
  rw [Complex.ofReal_prod]
  exact alg_prod h

lemma alg_spin (x : Bool) : Alg (QGapNoise.spin x) := by
  cases x
  · simpa [QGapNoise.spin] using alg_rat (-1)
  simpa [QGapNoise.spin] using alg_one

end Algebraic

section Qubits

def pureQ (t : ℝ) (b : Bool) : Mat (Fin 2) :=
  Matrix.of fun r c => (component t b r c : ℂ)

def mixedQ (t x : ℝ) : Mat (Fin 2) :=
  Matrix.of fun r c => (singleDensity t x r c : ℂ)

lemma pureQ_valid {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : Alg t) (b : Bool) :
    Valid (pureQ t b) := by
  let v : Fin 2 → ℂ := fun i => ket t (QGapNoise.spin b) i
  have eq : pureQ t b = vecMulVec v (star v) := by
    ext i j
    simp [pureQ,component,v,vecMulVec]
  have hk (i : Fin 2) : Alg (ket t (QGapNoise.spin b) i) := by
    unfold ket
    split
    · exact (alg_one.sub ha).sqrt (sub_nonneg.mpr ht.2)
    exact (alg_spin b).mul (ha.sqrt ht.1)
  refine ⟨eq.symm ▸ posSemidef_vecMulVec_self_star v,?_,?_⟩
  · simp only [pureQ,Matrix.trace,diag_apply,of_apply,← Complex.ofReal_sum,
      component_trace ht,Complex.ofReal_one]
  intro i j
  exact (hk i).mul (hk j)

lemma mixedQ_valid {t x : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : Alg t)
    (hx : |x| ≤ 1) (hb : Alg x) : Valid (mixedQ t x) := by
  have he : mixedQ t x =
      (((1+x)/2:ℝ):ℂ) • pureQ t true + (((1-x)/2:ℝ):ℂ) • pureQ t false := by
    ext i j
    simp [mixedQ,pureQ,component,singleDensity,QGapNoise.spin]
  have hp := pureQ_valid ht ha true
  have hm := pureQ_valid ht ha false
  have hn := abs_le.mp hx
  rw [he]
  refine ⟨(hp.1.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith,rfl⟩)).add
    (hm.1.smul (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; linarith,rfl⟩)),?_,?_⟩
  · rw [trace_add,trace_smul,trace_smul,hp.2.1,hm.2.1]
    simp only [smul_eq_mul,mul_one,← Complex.ofReal_add]
    rw [show (1+x)/2+(1-x)/2 = (1:ℝ) by ring, Complex.ofReal_one]
  intro i j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  exact (IsAlgebraic.mul (alg_one.add hb).half (hp.2.2 i j)).add
    (IsAlgebraic.mul (alg_one.sub hb).half (hm.2.2 i j))

abbrev Symbol := Option (Bool × Bool)

def oneSite (a : Plan) : Symbol → Mat (Fin 2)
  | none => Matrix.of fun i j => (vac i j : ℂ)
  | some (false,x) => pureQ a.t x
  | some (true,y) => mixedQ a.u (γ a.x * QGapNoise.spin y)

theorem oneSite_states (a : Plan) : States (oneSite a) := by
  rintro (_|⟨b,y⟩)
  · have hv : oneSite a none = pureQ 0 true := by
      ext i j
      simp only [oneSite,pureQ,of_apply,component,vac,ket]
      split_ifs <;> simp_all
    rw [hv]
    exact pureQ_valid ⟨le_rfl,zero_le_one⟩ alg_zero true
  obtain ⟨_,ht,htu,hu,_⟩ := a.pair
  cases b
  · exact pureQ_valid ⟨ht.le,by linarith⟩ (alg_rat a.t) y
  have hh : |γ a.x * QGapNoise.spin y| ≤ 1 := by
    have hg : γ a.x ≤ 1 := by nlinarith only [a.tiny.hsmall]
    cases y <;> simp [QGapNoise.spin,abs_of_pos a.tiny.hγ,hg]
  exact mixedQ_valid ⟨(ht.trans htu).le,by linarith⟩ (alg_rat a.u) hh
    (((alg_rat a.base).pow 32).mul (alg_spin y))
end Qubits

section Tensor
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Reg (I : Type) := Basis (I ⊕ I)

def sites (x y : I → Bool) (A J : Finset I) : I ⊕ I → Symbol :=
  Sum.elim (fun i => if i ∈ A then some (false,x i) else none)
    (fun i => if i ∈ J then some (true,y i) else none)

def weak (a : Plan) (x y : I → Bool) (A J : Finset I) : Mat (Reg I) :=
  product (oneSite a) (sites x y A J)

lemma weak_valid (a : Plan) (x y : I → Bool) (A J : Finset I) :
    Valid (weak a x y A J) := by
  refine ⟨QGapFee.product_pos (oneSite_states a) _,QGapFee.product_mass (oneSite_states a) _,?_⟩
  intro i j
  exact alg_prod fun _ => (oneSite_states a _).2.2 _ _

end Tensor

variable {I Ω : Type} [LinearOrder I] [Fintype I] [Fintype Ω]
    (a : Plan) (e : QGap.FlagBridge.Experiment I Ω) (hg : e.γ = γ a.x) (hτ : e.τ = a.τ)
    (H : Principles (I ⊕ I))

include hg in
lemma weak_eq (w : Ω) (A J : Finset I) :
    weak a (e.X w) (e.Y w) A J = complexify ((a.probe e hτ H).perInput A J w) := by
  ext r c
  simp only [weak,product,of_apply,Fintype.prod_sum_type,sites,Sum.elim_inl,Sum.elim_inr,
    complexify,Matrix.map_apply,QGap.FlagBridge.Experiment.Probe.perInput,
    Complex.ofReal_mul,Complex.ofReal_prod, Plan.probe,hg]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> split <;> rfl

#print axioms oneSite_states
#print axioms weak_valid
#print axioms weak_eq
end QGap.Letter
