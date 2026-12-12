import QGapMasks
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Q7–Q8.1. Classical information inequalities at deterministic masks

A record partitions an arbitrary finite probability space into fibers. Its
entropy is the expectation of minus log fiber mass, in bits. All predictors
and covariances below are computed on these same fibers, including when
the input coordinates and the initial record are arbitrarily correlated.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace QGapNoise

/-- Extra curvature of Bernoulli entropy in nats. Closed endpoints matter
because arbitrary input symbols can be deterministic. -/
lemma entropy_curve : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun p => binEntropy p + 2*p^2) := by
  let f' (p : ℝ) := log (1-p) - log p + 4*p
  let f'' (p : ℝ) := -1/(1-p) - 1/p + 4
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) (f' := f') (f'' := f'')
    (by fun_prop) ?_ ?_ ?_
  · intro p hp
    rw [interior_Icc] at hp
    have h := (differentiableAt_binEntropy hp.1.ne' hp.2.ne).hasDerivAt
    rw [deriv_binEntropy] at h
    have hh : HasDerivAt (fun x : ℝ => 2*x^2) (4*p) p := by
      convert ((hasDerivAt_id' p).pow 2).const_mul (2:ℝ) using 1
      norm_num
      ring
    exact (h.add hh).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have h := hasDerivAt_id' p
    have l := ((h.const_sub 1).log (sub_pos.mpr hp.2).ne').sub (h.log hp.1.ne')
    have r := h.const_mul (4:ℝ)
    rw [mul_one] at r
    exact (l.add r).hasDerivWithinAt
  · intro p hp
    rw [interior_Icc] at hp
    have h0 : 0 < p := hp.1
    have h1 : 0 < 1-p := sub_pos.mpr hp.2
    unfold f''
    field_simp
    nlinarith [sq_nonneg (2*p-1)]

def bh (a : ℝ) := binEntropy ((1+a)/2)

lemma strong_mix {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (ha : a ∈ Set.Icc (-1:ℝ) 1) (hb : b ∈ Set.Icc (-1:ℝ) 1) :
    p*a^2 + q*b^2 - (p*a+q*b)^2 ≤ 2*(bh (p*a+q*b) - (p*bh a + q*bh b)) := by
  have h := entropy_curve.2
    (show (1+a)/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [ha.1],by linarith [ha.2]⟩)
    (show (1+b)/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith [hb.1],by linarith [hb.2]⟩)
    hp hq hs
  simp only [smul_eq_mul] at h
  rw [show p*((1+a)/2)+q*((1+b)/2) = (1+(p*a+q*b))/2 by linarith only [hs]] at h
  unfold bh
  linarith only [h,hs]

lemma bit_loss {a : ℝ} (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    a^2 ≤ 2*(log 2 - bh a) := by
  have h := strong_mix (p := 1/2) (q := 1/2) (a := a) (b := -a)
    (by norm_num) (by norm_num) (by norm_num) ha ⟨by linarith [ha.2],by linarith [ha.1]⟩
  rw [show 1/2*a+1/2*(-a) = 0 by ring,show bh 0 = log 2 by simp [bh],
      show bh (-a) = bh a by unfold bh; rw [show (1 + -a)/2 = 1-(1+a)/2 by ring,
        binEntropy_one_sub]] at h
  linarith only [h]

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nn : ∀ w, 0 ≤ p w
  total : ∑ w, p w = 1

@[ext] structure Obs (Ω : Type*) where
  cell : Ω → Finset Ω
  mem : ∀ w, w ∈ cell w
  same : ∀ w u, u ∈ cell w → cell u = cell w

variable {Ω : Type*}

def cut (c : Finset Ω) (y : Ω → Bool) (b : Bool) := c.filter fun u => y u = b

def Obs.add (Z : Obs Ω) (y : Ω → Bool) : Obs Ω where
  cell w := cut (Z.cell w) y (y w)
  mem w := mem_filter.mpr ⟨Z.mem w,rfl⟩
  same w u h := by
    obtain ⟨hu,hb⟩ := mem_filter.mp h
    rw [Z.same w u hu,hb]

lemma Obs.symm (Z : Obs Ω) (w u : Ω) : u ∈ Z.cell w ↔ w ∈ Z.cell u := by
  constructor
  · intro hu
    rw [Z.same w u hu]
    exact Z.mem w
  · intro hw
    rw [Z.same u w hw]
    exact Z.mem u

def spin (b : Bool) : ℝ := if b then 1 else -1
def val (x : Ω → Bool) (w : Ω) := spin (x w)

namespace Law

variable [Fintype Ω] (P : Law Ω)

def raw (c : Finset Ω) (f : Ω → ℝ) := ∑ w ∈ c, P.p w * f w
def E (f : Ω → ℝ) := P.raw univ f
def mass (c : Finset Ω) := ∑ w ∈ c, P.p w
def μ (c : Finset Ω) (f : Ω → ℝ) := P.raw c f / P.mass c
def bias (c : Finset Ω) (x : Ω → Bool) := P.μ c (val x)
def cov (c : Finset Ω) (x y : Ω → Bool) :=
  P.μ c (fun w => val x w * val y w) - P.bias c x * P.bias c y

lemma mass_nn (c : Finset Ω) : 0 ≤ P.mass c := sum_nonneg fun w _ => P.nn w

lemma weight_μ (c : Finset Ω) (f : Ω → ℝ) :
    P.mass c * P.μ c f = P.raw c f := by
  by_cases h : P.mass c = 0
  · rw [h,zero_mul]
    exact (sum_eq_zero fun w hw => by
      have hh := single_le_sum (f := P.p) (fun u _ => P.nn u) hw
      rw [show P.p w = 0 by exact le_antisymm (hh.trans h.le) (P.nn w),zero_mul]).symm
  exact mul_div_cancel₀ _ h

lemma E_mono {f g : Ω → ℝ} (h : ∀ w, 0 < P.p w → f w ≤ g w) :
    P.E f ≤ P.E g := by
  apply sum_le_sum
  intro w _
  rcases (P.nn w).eq_or_lt with hw | hw
  · rw [← hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h w hw) hw.le

lemma E_congr {f g : Ω → ℝ} (h : ∀ w, 0 < P.p w → f w = g w) :
    P.E f = P.E g :=
  le_antisymm (P.E_mono fun w hw => (h w hw).le) (P.E_mono fun w hw => (h w hw).ge)

lemma E_sub (f g : Ω → ℝ) : P.E (fun w => f w - g w) = P.E f - P.E g := by
  simp only [E,raw,mul_sub,sum_sub_distrib]

lemma E_mul (a : ℝ) (f : Ω → ℝ) : P.E (fun w => a * f w) = a * P.E f := by
  unfold E raw
  rw [mul_sum]
  exact sum_congr rfl fun w _ => by ring

lemma E_const (a : ℝ) : P.E (fun _ => a) = a := by
  rw [E,raw,← sum_mul,P.total,one_mul]

lemma pos_cell (Z : Obs Ω) {w : Ω} (hw : 0 < P.p w) : 0 < P.mass (Z.cell w) :=
  hw.trans_le (single_le_sum (f := P.p) (fun u _ => P.nn u) (Z.mem w))

/-- Finite tower property, with no full-support requirement. -/
lemma tower (Z : Obs Ω) (f : Ω → ℝ) : P.E (fun w => P.μ (Z.cell w) f) = P.E f := by
  unfold E raw μ
  simp only [raw,Finset.sum_div,mul_sum]
  calc
    _ = ∑ w, ∑ u, if w ∈ Z.cell u then P.p w * (P.p u * f u / P.mass (Z.cell u)) else 0 := by
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter,show univ.filter (fun u => w ∈ Z.cell u) = Z.cell w by
        ext u
        simp [Z.symm w u]]
      exact sum_congr rfl fun u hu => by rw [Z.same w u hu]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]
      rcases (P.nn u).eq_or_lt with hu|hu
      · simp [← hu]
      exact mul_div_cancel₀ _ (P.pos_cell Z hu).ne'

def prob (c : Finset Ω) (y : Ω → Bool) (b : Bool) :=
  P.mass (cut c y b) / P.mass c

lemma prob_nn (c : Finset Ω) (y : Ω → Bool) (b : Bool) : 0 ≤ P.prob c y b :=
  div_nonneg (P.mass_nn _) (P.mass_nn _)

omit [Fintype Ω] in
lemma sum_cut (c : Finset Ω) (y : Ω → Bool) (f : Ω → ℝ) :
    ∑ w ∈ c, f w = (∑ w ∈ cut c y true, f w) + ∑ w ∈ cut c y false, f w := by
  simpa [cut] using (sum_filter_add_sum_filter_not c (fun w => y w = true) f).symm

lemma prob_sum {c : Finset Ω} (h : 0 < P.mass c) (y : Ω → Bool) :
    P.prob c y true + P.prob c y false = 1 := by
  rw [prob,prob,← add_div,show P.mass (cut c y true) + P.mass (cut c y false) = P.mass c
    from (sum_cut c y P.p).symm,div_self h.ne']

lemma bias_bound (c : Finset Ω) (x : Ω → Bool) : P.bias c x ∈ Set.Icc (-1:ℝ) 1 := by
  by_cases hz : P.mass c = 0
  · norm_num [bias,μ,hz]
  have h := lt_of_le_of_ne (P.mass_nn c) (Ne.symm hz)
  constructor
  · rw [bias,μ,le_div_iff₀ h,raw,mass,mul_sum]
    refine sum_le_sum fun w _ => ?_
    rw [mul_comm (-1:ℝ)]
    exact mul_le_mul_of_nonneg_left (by simp [val,spin]; split <;> norm_num) (P.nn w)
  · rw [bias,μ,div_le_iff₀ h,raw,mass,one_mul]
    refine sum_le_sum fun w _ => ?_
    have hh : val x w ≤ 1 := by unfold val spin; split <;> norm_num
    exact mul_le_of_le_one_right (P.nn w) hh

lemma μ_split (c : Finset Ω) (y : Ω → Bool) (f : Ω → ℝ) :
    P.μ c f = P.prob c y true * P.μ (cut c y true) f +
      P.prob c y false * P.μ (cut c y false) f := by
  simp only [prob,div_mul_eq_mul_div,P.weight_μ,← add_div]
  unfold μ raw
  rw [sum_cut c y]

lemma μ_branch (c : Finset Ω) (y : Ω → Bool) (f : Ω → ℝ) (b : Bool) (a : ℝ)
    (h : ∀ u ∈ c, y u = b → f u = a) :
    P.prob c y b * P.μ (cut c y b) f = P.prob c y b * a := by
  rw [prob,div_mul_eq_mul_div,P.weight_μ,div_mul_eq_mul_div]
  congr 1
  unfold raw mass
  rw [sum_mul]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hc,hb⟩ := mem_filter.mp hu
  rw [h u hc hb]

lemma bias_eq (c : Finset Ω) (y : Ω → Bool) :
    P.bias c y = P.prob c y true - P.prob c y false := by
  rw [bias,μ_split P c y,P.μ_branch c y (val y) true 1 (by intros u _ hu; simp [val,hu,spin]),
    P.μ_branch c y (val y) false (-1) (by intros u _ hu; simp [val,hu,spin])]
  ring

lemma μ_cross (c : Finset Ω) (x y : Ω → Bool) :
    P.μ c (fun w => val x w * val y w) =
    P.prob c y true * P.bias (cut c y true) x -
    P.prob c y false * P.bias (cut c y false) x := by
  have he (b : Bool) : P.μ (cut c y b) (fun w => val x w * val y w) =
      P.bias (cut c y b) x * spin b := by
    unfold bias μ raw
    rw [div_mul_eq_mul_div,sum_mul]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    dsimp only
    rw [show val y u = spin b by rw [val,(mem_filter.mp hu).2],mul_assoc]
  rw [μ_split P c y,he,he]
  simp [spin,sub_eq_add_neg]

/-- Replace an average over the refined record by the exact two-point
conditional mixture. This includes a branch of probability zero. -/
lemma E_split (Z : Obs Ω) (y : Ω → Bool) (F : Finset Ω → ℝ) :
    P.E (fun w => F ((Z.add y).cell w)) =
    P.E (fun w => P.prob (Z.cell w) y true * F (cut (Z.cell w) y true) +
      P.prob (Z.cell w) y false * F (cut (Z.cell w) y false)) := by
  rw [← P.tower Z (fun w => F ((Z.add y).cell w))]
  refine P.E_congr fun w _ => ?_
  rw [P.μ_split (Z.cell w) y]
  exact congrArg₂ (· + ·)
    (P.μ_branch _ _ _ _ _ fun u hu hb => by simp [Obs.add,Z.same w u hu,hb])
    (P.μ_branch _ _ _ _ _ fun u hu hb => by simp [Obs.add,Z.same w u hu,hb])

/-- Average squared prediction, conditional covariance square, entropy
of the record (bits), and binary conditional entropy (nats). -/
def pred2 (Z : Obs Ω) (x : Ω → Bool) := P.E (fun w => P.bias (Z.cell w) x ^ 2)
def cov2 (Z : Obs Ω) (x y : Ω → Bool) := P.E (fun w => P.cov (Z.cell w) x y ^ 2)
def H (Z : Obs Ω) := P.E (fun w => -log (P.mass (Z.cell w))) / log 2
def cond (Z : Obs Ω) (x : Ω → Bool) := P.E (fun w => bh (P.bias (Z.cell w) x))
def info (Z : Obs Ω) (x y : Ω → Bool) := (P.cond Z x - P.cond (Z.add y) x) / log 2

lemma log_branch {c : Finset Ω} (h : 0 < P.mass c) (y : Ω → Bool) (b : Bool) :
    P.prob c y b * -log (P.mass (cut c y b)) =
    P.prob c y b * (log (P.prob c y b)⁻¹ - log (P.mass c)) := by
  by_cases hb : P.mass (cut c y b) = 0
  · simp [prob,hb]
  rw [log_inv,prob,log_div hb h.ne']
  ring

lemma H_add (Z : Obs Ω) (x : Ω → Bool) :
    P.H (Z.add x) - P.H Z = P.cond Z x / log 2 := by
  rw [H,H,← sub_div,P.E_split Z x (fun c => -log (P.mass c)),← P.E_sub]
  congr 1
  refine P.E_congr fun w hw => ?_
  have h := P.pos_cell Z hw
  have hs := P.prob_sum h x
  have hb : (1 + P.bias (Z.cell w) x)/2 = P.prob (Z.cell w) x true := by
    rw [P.bias_eq]
    linarith only [hs]
  rw [P.log_branch h,P.log_branch h,bh,hb,binEntropy,
    show 1-P.prob (Z.cell w) x true = P.prob (Z.cell w) x false by linarith only [hs]]
  linarith only [congrArg (· * log (P.mass (Z.cell w))) hs]

lemma info_eq (Z : Obs Ω) (x y : Ω → Bool) :
    P.info Z x y = (P.H (Z.add x) - P.H Z) -
      (P.H ((Z.add y).add x) - P.H (Z.add y)) := by
  rw [info,P.H_add,P.H_add,sub_div]

def delta (c : Finset Ω) (x y : Ω → Bool) :=
  P.prob c y true * P.bias (cut c y true) x ^ 2 +
  P.prob c y false * P.bias (cut c y false) x ^ 2 - P.bias c x ^ 2

lemma delta_eq {c : Finset Ω} (h : 0 < P.mass c) (x y : Ω → Bool) :
    P.delta c x y = P.prob c y true * P.prob c y false *
      (P.bias (cut c y true) x - P.bias (cut c y false) x)^2 := by
  have hs := P.prob_sum h y
  have hx := P.μ_split c y (val x)
  unfold delta bias
  rw [hx,show P.prob c y false = 1-P.prob c y true by linarith only [hs]]
  ring

lemma delta_nn {c : Finset Ω} (h : 0 < P.mass c) (x y : Ω → Bool) :
    0 ≤ P.delta c x y := by
  rw [P.delta_eq h]
  exact mul_nonneg (mul_nonneg (P.prob_nn ..) (P.prob_nn ..)) (sq_nonneg _)

lemma regression {c : Finset Ω} (h : 0 < P.mass c) (x y : Ω → Bool) :
    (1 - P.bias c y ^ 2) * P.delta c x y = P.cov c x y ^ 2 := by
  have hs := P.prob_sum h y
  have hx : P.bias c x = P.prob c y true * P.bias (cut c y true) x +
      P.prob c y false * P.bias (cut c y false) x := P.μ_split c y (val x)
  rw [P.delta_eq h,cov,P.μ_cross,hx,P.bias_eq,
    show P.prob c y false = 1-P.prob c y true by linarith only [hs]]
  ring

lemma pred2_diff (Z : Obs Ω) (x y : Ω → Bool) :
    P.pred2 (Z.add y) x - P.pred2 Z x = P.E (fun w => P.delta (Z.cell w) x y) := by
  rw [pred2,pred2,P.E_split Z y (fun c => P.bias c x ^ 2),← P.E_sub]
  rfl

lemma pred2_mono (Z : Obs Ω) (x y : Ω → Bool) :
    P.pred2 Z x ≤ P.pred2 (Z.add y) x := by
  rw [← sub_nonneg,P.pred2_diff]
  exact (P.E_const 0).ge.trans (P.E_mono fun w hw => P.delta_nn (P.pos_cell Z hw) x y)

lemma gain_info (Z : Obs Ω) (x y : Ω → Bool) :
    P.pred2 (Z.add y) x - P.pred2 Z x ≤ 2 * log 2 * P.info Z x y := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [P.pred2_diff,info,mul_assoc,mul_div_cancel₀ _ h2.ne',cond,cond,
    P.E_split Z y (fun c => bh (P.bias c x)),← P.E_sub,← P.E_mul]
  refine P.E_mono fun w hw => ?_
  have hh : P.bias (Z.cell w) x =
      P.prob (Z.cell w) y true * P.bias (cut (Z.cell w) y true) x +
      P.prob (Z.cell w) y false * P.bias (cut (Z.cell w) y false) x :=
    P.μ_split (Z.cell w) y (val x)
  rw [delta,hh]
  exact strong_mix (P.prob_nn ..) (P.prob_nn ..) (P.prob_sum (P.pos_cell Z hw) y)
    (P.bias_bound ..) (P.bias_bound ..)

/-- Conditional covariance squared, averaged over the record. Both symbols
may be deterministic on some or all cells. -/
theorem cov_info (Z : Obs Ω) (x y : Ω → Bool) :
    P.cov2 Z x y ≤ 2 * log 2 * P.info Z x y := by
  apply le_trans _ (P.gain_info Z x y)
  rw [P.pred2_diff]
  refine P.E_mono fun w hw => ?_
  have h := P.pos_cell Z hw
  rw [← P.regression h]
  exact mul_le_of_le_one_left (P.delta_nn h x y) (sub_le_self _ (sq_nonneg _))

lemma info_nn (Z : Obs Ω) (x y : Ω → Bool) : 0 ≤ P.info Z x y := by
  have h := (sub_nonneg.mpr (P.pred2_mono Z x y)).trans (P.gain_info Z x y)
  exact nonneg_of_mul_nonneg_right h (by positivity : 0 < 2 * log 2)

lemma cov_weak (Z : Obs Ω) (x y : Ω → Bool) :
    P.cov2 Z x y ≤ 2 * P.info Z x y := by
  apply (P.cov_info Z x y).trans
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (P.info_nn Z x y)

lemma bit_pred (Z : Obs Ω) (x : Ω → Bool) :
    P.pred2 Z x ≤ 2 * log 2 * (1 - (P.H (Z.add x) - P.H Z)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [P.H_add,mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ h2.ne']
  have h := P.E_mono (f := fun w => P.bias (Z.cell w) x ^ 2)
    (g := fun w => 2*(log 2 - bh (P.bias (Z.cell w) x)))
    fun w _ => bit_loss (P.bias_bound ..)
  rw [P.E_mul,P.E_sub,P.E_const] at h
  exact h

end Law

/-! The input law can include arbitrary internal randomness, flags, and
previously exposed input symbols. We adjoin genuinely independent BSC
noise by an explicit product law. -/

structure Model (ι Ω : Type*) [Fintype Ω] where
  base : Law Ω
  initial : Obs Ω
  X : ι → Ω → Bool
  Y : ι → Ω → Bool
  γ : ℝ
  lo : 0 ≤ γ
  hi : γ < 1

namespace Model

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [Fintype Ω] (D : Model ι Ω)
abbrev Space (ι Ω : Type*) := Ω × (ι → Bool)

def bit (b : Bool) : ℝ := (1 + D.γ * spin b)/2

omit [DecidableEq ι] [Fintype ι] in
lemma bit_nn (b : Bool) : 0 ≤ D.bit b := by
  cases b <;> simp [bit,spin] <;> linarith [D.lo,D.hi]

def P : Law (Space ι Ω) where
  p w := D.base.p w.1 * ∏ i, D.bit (w.2 i)
  nn w := mul_nonneg (D.base.nn _) (prod_nonneg fun _ _ => D.bit_nn _)
  total := by
    have h : ∑ f : ι → Bool, ∏ i, D.bit (f i) = 1 := by
      have he : ∑ b : Bool, D.bit b = 1 := by
        simp [bit,spin]
        ring
      simpa only [Fintype.piFinset_univ,he,prod_const_one] using
        (sum_prod_piFinset (univ : Finset Bool) (fun _ : ι => D.bit))
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,h,mul_one,D.base.total]

def x (i : ι) (w : Space ι Ω) := D.X i w.1
def y (i : ι) (w : Space ι Ω) := D.Y i w.1
def v (i : ι) (w : Space ι Ω) := D.y i w == w.2 i

omit [DecidableEq ι] [Fintype ι] in
lemma v_val (i : ι) (w : Space ι Ω) :
    val (D.v i) w = val (D.y i) w * spin (w.2 i) := by
  unfold val v
  cases D.y i w <;> cases w.2 i <;> norm_num [spin]

def flip (j : ι) (w : Space ι Ω) : Space ι Ω :=
  (w.1,Function.update w.2 j (!(w.2 j)))

omit [Fintype ι] [Fintype Ω] in
lemma flip_flip (j : ι) (w : Space ι Ω) : flip j (flip j w) = w := by
  simp [flip]

omit [Fintype ι] in
lemma v_flip {j k : ι} (hne : k ≠ j) (w : Space ι Ω) : D.v k (flip j w) = D.v k w := by
  simp [flip,v,y,hne]

lemma flip_weight (j : ι) (w : Space ι Ω) :
    D.P.p (flip j w) * (spin ((flip j w).2 j) - D.γ) =
    -(D.P.p w * (spin (w.2 j) - D.γ)) := by
  have hp (u : Space ι Ω) : D.P.p u = D.base.p u.1 *
      (D.bit (u.2 j) * ∏ i ∈ univ.erase j, D.bit (u.2 i)) := by
    rw [mul_prod_erase _ (fun i => D.bit (u.2 i)) (mem_univ j)]
    rfl
  have he : ∏ i ∈ univ.erase j, D.bit ((flip j w).2 i) =
      ∏ i ∈ univ.erase j, D.bit (w.2 i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [flip,(mem_erase.mp hi).1]
  rw [hp,hp,he]
  simp only [flip,Function.update_self]
  cases w.2 j <;> simp [bit,spin] <;> ring

/-- A fresh noise bit has mean γ even within a fiber selected by any
event invariant under toggling this bit. -/
lemma fresh (j : ι) (c : Finset (Space ι Ω)) (f : Space ι Ω → ℝ)
    (hc : ∀ w ∈ c, flip j w ∈ c) (hf : ∀ w, f (flip j w) = f w) :
    D.P.μ c (fun w => f w * spin (w.2 j)) = D.γ * D.P.μ c f := by
  let F (w : Space ι Ω) := D.P.p w * (spin (w.2 j) - D.γ) * f w
  have h : (∑ w ∈ c, F w) = -(∑ w ∈ c, F w) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun w _ => flip j w) hc ?_ ?_ ?_
    · intro w _ u _ he
      simpa only [flip_flip] using congrArg (flip j) he
    · exact fun u hu => ⟨flip j u,hc u hu,flip_flip j u⟩
    · intro w _
      rw [show F (flip j w) = -F w by unfold F; rw [D.flip_weight,hf,neg_mul],neg_neg]
  rw [Law.μ,Law.μ,← mul_div_assoc]
  congr 1
  have hz : (∑ w ∈ c, F w) = 0 := by linarith only [h]
  rw [← sub_eq_zero,← hz,Law.raw,Law.raw,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by dsimp only [F]; ring

/-- Equality of observed data consists precisely of equality of the
initial record and the X- and V-symbols on their respective masks. -/
def Z (a b : Finset ι) : Obs (Space ι Ω) where
  cell w := univ.filter fun u => u.1 ∈ D.initial.cell w.1 ∧
    (∀ i ∈ a, D.x i u = D.x i w) ∧ (∀ j ∈ b, D.v j u = D.v j w)
  mem w := mem_filter.mpr ⟨mem_univ _,D.initial.mem _,fun _ _ => rfl,fun _ _ => rfl⟩
  same w u h := by
    obtain ⟨_,hu,hx,hv⟩ := mem_filter.mp h
    ext z
    simp only [mem_filter,D.initial.same w.1 u.1 hu]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨h1,h2,fun i hi => (h3 i hi).trans (hx i hi),fun j hj => (h4 j hj).trans (hv j hj)⟩
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨h1,h2,fun i hi => (h3 i hi).trans (hx i hi).symm,
        fun j hj => (h4 j hj).trans (hv j hj).symm⟩

lemma Z_flip (a : Finset ι) {b : Finset ι} {j : ι} (hj : j ∉ b)
    (w u : Space ι Ω) (hu : u ∈ (D.Z a b).cell w) : flip j u ∈ (D.Z a b).cell w := by
  obtain ⟨_,h,hx,hv⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_univ _,h,hx,fun k hk => ?_⟩
  exact (D.v_flip (ne_of_mem_of_not_mem hk hj) u).trans (hv k hk)

lemma Z_X (a b : Finset ι) (i : ι) :
    D.Z (insert i a) b = (D.Z a b).add (D.x i) := by
  have eq : ∀ w, (D.Z (insert i a) b).cell w = ((D.Z a b).add (D.x i)).cell w := by
    intro w
    ext u
    simp [Z,Obs.add,cut,and_assoc,and_comm,and_left_comm]
  exact Obs.ext (funext eq)

lemma Z_V (a b : Finset ι) (j : ι) :
    D.Z a (insert j b) = (D.Z a b).add (D.v j) := by
  have eq : ∀ w, (D.Z a (insert j b)).cell w = ((D.Z a b).add (D.v j)).cell w := by
    intro w
    ext u
    simp [Z,Obs.add,cut,and_comm,and_left_comm]
  exact Obs.ext (funext eq)


/-- The matrix identities use the same conditioning cells as H. -/
lemma bias_v (a : Finset ι) {b : Finset ι} {j : ι} (hj : j ∉ b) (w : Space ι Ω) :
    D.P.bias ((D.Z a b).cell w) (D.v j) = D.γ * D.P.bias ((D.Z a b).cell w) (D.y j) := by
  have h := D.fresh j ((D.Z a b).cell w) (val (D.y j)) (D.Z_flip a hj w) (fun _ => rfl)
  simpa only [Law.bias,funext (D.v_val j)] using h

lemma cov_v (a : Finset ι) {b : Finset ι} {j : ι} (hj : j ∉ b) (w : Space ι Ω)
    (x : Space ι Ω → Bool) (hx : ∀ u, x (flip j u) = x u) :
    D.P.cov ((D.Z a b).cell w) x (D.v j) =
    D.γ * D.P.cov ((D.Z a b).cell w) x (D.y j) := by
  have h := D.fresh j ((D.Z a b).cell w) (fun u => val x u * val (D.y j) u)
    (D.Z_flip a hj w) (fun u => by simp only [val,hx]; rfl)
  rw [Law.cov,Law.cov,D.bias_v a hj]
  simp only [D.v_val,← mul_assoc,h]
  ring

lemma cov_symm (a b : Finset ι) (w : Space ι Ω) (x y : Space ι Ω → Bool) :
    D.P.cov ((D.Z a b).cell w) x y = D.P.cov ((D.Z a b).cell w) y x := by
  rw [Law.cov,Law.cov,mul_comm (D.P.bias _ x)]
  simp only [mul_comm (val x _)]

theorem cov_vv (a : Finset ι) {b : Finset ι} {j k : ι}
    (hj : j ∉ b) (hk : k ∉ b) (hne : k ≠ j) (w : Space ι Ω) :
    D.P.cov ((D.Z a b).cell w) (D.v k) (D.v j) =
    D.γ^2 * D.P.cov ((D.Z a b).cell w) (D.y k) (D.y j) := by
  rw [D.cov_v a hj w (D.v k) (D.v_flip hne),D.cov_symm a b w (D.v k),
    D.cov_v a hk w (D.y j) (fun _ => rfl),D.cov_symm a b w (D.y j),sq,mul_assoc]

lemma denom (c : Finset (Space ι Ω)) (j : ι) :
    1 - D.γ^2 ≤ 1 - D.γ^2 * D.P.bias c (D.y j) ^ 2 := by
  have h := D.P.bias_bound c (D.y j)
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _)
    (by nlinarith only [h.1,h.2])) _

omit [DecidableEq ι] [Fintype ι] in
lemma gamma2 : 0 < 1 - D.γ^2 := by
  nlinarith [D.lo,D.hi]

/-- Exact regression within one realized cell. -/
theorem gain_cell (a : Finset ι) {b : Finset ι} (i : ι) {j : ι}
    (hj : j ∉ b) (w : Space ι Ω) (hw : 0 < D.P.p w) :
    let c := (D.Z a b).cell w
    D.P.delta c (D.x i) (D.v j) =
    D.γ^2 * D.P.cov c (D.x i) (D.y j) ^ 2 / (1 - D.γ^2 * D.P.bias c (D.y j) ^ 2) := by
  dsimp only
  have h := D.P.regression (D.P.pos_cell (D.Z a b) hw) (D.x i) (D.v j)
  rw [D.bias_v a hj,D.cov_v a hj w (D.x i) (fun _ => rfl),mul_pow,mul_pow] at h
  apply (eq_div_iff (D.gamma2.trans_le (D.denom _ _)).ne').mpr
  rw [mul_comm]
  exact h

/-- Exact prediction increment averaged over the original finite law. -/
theorem gain_exact (a : Finset ι) {b : Finset ι} (i : ι) {j : ι} (hj : j ∉ b) :
    D.P.pred2 (D.Z a (insert j b)) (D.x i) - D.P.pred2 (D.Z a b) (D.x i) =
    D.P.E (fun w =>
      D.γ^2 * D.P.cov ((D.Z a b).cell w) (D.x i) (D.y j) ^ 2 /
        (1 - D.γ^2 * D.P.bias ((D.Z a b).cell w) (D.y j) ^ 2)) := by
  rw [D.Z_V,D.P.pred2_diff]
  exact D.P.E_congr (D.gain_cell a i hj)

lemma gain_bound (a : Finset ι) {b : Finset ι} (i : ι) {j : ι} (hj : j ∉ b) :
    (1 - D.γ^2) * (D.P.pred2 (D.Z a (insert j b)) (D.x i) - D.P.pred2 (D.Z a b) (D.x i))
    ≤ D.γ^2 * D.P.cov2 (D.Z a b) (D.x i) (D.y j) := by
  rw [D.Z_V,D.P.pred2_diff,Law.cov2,← D.P.E_mul,← D.P.E_mul]
  refine D.P.E_mono fun w hw => ?_
  have h := D.P.regression (D.P.pos_cell (D.Z a b) hw) (D.x i) (D.v j)
  rw [D.bias_v a hj,D.cov_v a hj w (D.x i) (fun _ => rfl),mul_pow,mul_pow] at h
  rw [← h]
  exact mul_le_mul_of_nonneg_right (D.denom _ _) (D.P.delta_nn (D.P.pos_cell _ hw) _ _)


/-! Deterministic-mask quantities, with exactly the normalization of
QGapMasks.mask_transfer. G uses a difference of joint entropies so its
conditioning variable is the initial record. -/
open QGapMasks

def G (s a b : Finset ι) :=
  ((a.card : ℝ) + b.card - (D.P.H (D.Z a b) - D.P.H (D.Z ∅ ∅))) / s.card

def H (s : Finset ι) (i : ι) (a b : Finset ι) := D.P.pred2 (D.Z a b) (D.x i) / s.card

def A (s a b : Finset ι) :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, D.P.cov2 (D.Z a b) (D.x i) (D.x j) / s.card

def B (s a b : Finset ι) :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, if i ∈ b then 0 else if j ∈ b then 0 else
    D.P.cov2 (D.Z a b) (D.y i) (D.y j) / s.card

def L (s a b : Finset ι) :=
  ∑ j ∈ s, if j ∈ b then 0 else
    ∑ i ∈ s, D.P.cov2 (D.Z a b) (D.x i) (D.y j) / s.card

lemma X_read {a : Finset ι} (b : Finset ι) {i : ι} (hi : i ∈ a) (y : Space ι Ω → Bool) :
    D.P.cov2 (D.Z a b) (D.x i) y = 0 := by
  rw [Law.cov2,← D.P.E_const 0]
  refine D.P.E_congr fun w hw => ?_
  let c := (D.Z a b).cell w
  have hp : 0 < D.P.mass c := D.P.pos_cell (D.Z a b) hw
  have hx (u : Space ι Ω) (hu : u ∈ c) : val (D.x i) u = val (D.x i) w :=
    congrArg spin ((mem_filter.mp hu).2.2.1 i hi)
  have hb : D.P.bias c (D.x i) = val (D.x i) w := by
    rw [Law.bias,Law.μ,div_eq_iff hp.ne',Law.raw,Law.mass,mul_sum]
    exact sum_congr rfl fun u hu => by rw [hx u hu,mul_comm]
  change D.P.cov c (D.x i) y ^ 2 = 0
  rw [Law.cov,hb,Law.bias,Law.μ,Law.μ,← mul_div_assoc]
  have he : D.P.raw c (fun u => val (D.x i) u * val y u) =
      val (D.x i) w * D.P.raw c (val y) := by
    rw [Law.raw,Law.raw,mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hx u hu]
    ring
  rw [he,sub_self]
  norm_num

lemma diff_X (s : Finset ι) {a : Finset ι} (b : Finset ι) {i : ι} (hi : i ∉ a) :
    diff (fun c => D.G s c b) i a =
    (1 - (D.P.H ((D.Z a b).add (D.x i)) - D.P.H (D.Z a b))) / s.card := by
  rw [diff,G,G,D.Z_X,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,← sub_div]
  ring

lemma diff_V (s a : Finset ι) {b : Finset ι} {i : ι} (hi : i ∉ b) :
    diff (D.G s a) i b =
    (1 - (D.P.H ((D.Z a b).add (D.v i)) - D.P.H (D.Z a b))) / s.card := by
  rw [diff,G,G,D.Z_V,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,← sub_div]
  ring

lemma diff2_X (s : Finset ι) {a : Finset ι} (b : Finset ι) {i j : ι}
    (hi : i ∉ a) (hij : i ≠ j) :
    diff (diff (fun c => D.G s c b) i) j a =
    D.P.info (D.Z a b) (D.x i) (D.x j) / s.card := by
  have hi' : i ∉ insert j a := by simp [hi,hij]
  rw [diff,D.diff_X s b hi',D.diff_X s b hi,D.Z_X,Law.info_eq,← sub_div]
  ring

lemma diff2_V (s a : Finset ι) {b : Finset ι} {i j : ι}
    (hi : i ∉ b) (hij : i ≠ j) :
    diff (diff (D.G s a) i) j b =
    D.P.info (D.Z a b) (D.v i) (D.v j) / s.card := by
  have hi' : i ∉ insert j b := by simp [hi,hij]
  rw [diff,D.diff_V s a hi',D.diff_V s a hi,D.Z_V,Law.info_eq,← sub_div]
  ring

theorem hA (s : Finset ι) : ∀ a ⊆ s, ∀ b ⊆ s, D.A s a b ≤
    2 * off s (fun a' => D.G s a' b) a := by
  intro a _ b _
  rw [A,off,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases hi : i ∈ a
  · simp [hi,D.X_read b hi]
  by_cases hj' : j ∈ a
  · have he : D.P.cov2 (D.Z a b) (D.x i) (D.x j) = D.P.cov2 (D.Z a b) (D.x j) (D.x i) := by
      unfold Law.cov2
      exact D.P.E_congr fun w _ => by rw [D.cov_symm a b w]
    simp [hi,hj',he,D.X_read b hj']
  rw [ite_eq_right hi,ite_eq_right hj',D.diff2_X s b hi (mem_erase.mp hj).1.symm,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (D.P.cov_weak ..) (by positivity)

theorem hB (s : Finset ι) : ∀ a ⊆ s, ∀ b ⊆ s, (D.γ^2)^2 * D.B s a b ≤
    2 * off s (D.G s a) b := by
  intro a _ b _
  rw [B,off,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  by_cases hi : i ∈ b
  · simp [hi]
  by_cases hj' : j ∈ b
  · simp [hj']
  have hij := (mem_erase.mp hj).1.symm
  have he : D.P.cov2 (D.Z a b) (D.v i) (D.v j) =
      (D.γ^2)^2 * D.P.cov2 (D.Z a b) (D.y i) (D.y j) := by
    rw [Law.cov2,Law.cov2,← D.P.E_mul]
    exact D.P.E_congr fun w _ => by rw [D.cov_vv a hj' hi hij w,mul_pow]
  simp only [ite_eq_right hi,ite_eq_right hj',D.diff2_V s a hi hij,← mul_div_assoc,← he]
  exact div_le_div_of_nonneg_right (D.P.cov_weak ..) (by positivity)

theorem hL (s : Finset ι) : ∀ a ⊆ s, ∀ b ⊆ s, (1 - D.γ^2) * gain s (D.H s) a b ≤
    D.γ^2 * D.L s a b := by
  intro a _ b _
  rw [L,gain,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ b
  · simp [hj]
  rw [ite_eq_right hj,ite_eq_right hj,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ a
  · simp [hi,D.X_read b hi]
  rw [ite_eq_right hi,erase_eq_of_notMem hi,diff,H,H,← sub_div,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (D.gain_bound a i hj) (by positivity)

theorem hmono (s : Finset ι) : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ j ∈ s, ∀ b ⊆ s.erase j,
    0 ≤ diff (D.H s i a) j b := by
  intro i _ a _ j _ b _
  rw [diff,H,H,D.Z_V]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right (D.P.pred2_mono ..) (by positivity))

theorem hcond (s : Finset ι) : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s,
    D.H s i ∅ b ≤ D.H s i a b := by
  intro i _ a ha b _
  clear ha
  induction a using Finset.induction_on with
  | empty => exact le_rfl
  | @insert j c _ ih =>
    apply ih.trans
    rw [H,H,D.Z_X]
    exact div_le_div_of_nonneg_right (D.P.pred2_mono ..) (by positivity)

theorem hbit (s : Finset ι) : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s,
    D.H s i a b ≤ 2*log 2 * (D.G s (insert i a) b - D.G s a b) := by
  intro i _ a ha b _
  have hi : i ∉ a := notMem_mono ha (notMem_erase i s)
  rw [H,← show diff (fun c => D.G s c b) i a =
    D.G s (insert i a) b - D.G s a b from rfl,D.diff_X s b hi,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (D.P.bit_pred ..) (by positivity)


omit [Fintype ι] in
private lemma supermod_of_diff {F : Finset ι → ℝ}
    (h : ∀ i j a, i ≠ j → i ∉ a → 0 ≤ diff (diff F i) j a) : Supermod F := by
  have grow (i : ι) (a c : Finset ι) (hi : i ∉ c ∪ a) :
      diff F i a ≤ diff F i (c ∪ a) := by
    induction c using Finset.induction_on with
    | empty => simp
    | @insert j c _ ih =>
      rw [insert_union] at hi ⊢
      obtain ⟨hij,hi'⟩ := not_or.mp (mt mem_insert.mpr hi)
      exact (ih hi').trans (sub_nonneg.mp (h i j (c ∪ a) hij hi'))
  have mono (i : ι) (a b : Finset ι) (hi : i ∉ b) (hab : a ⊆ b) :
      diff F i a ≤ diff F i b := by
    have hu : b ∪ a = b := union_eq_left.mpr hab
    simpa only [hu] using grow i a b (by rw [hu]; exact hi)
  have lift (a b c : Finset ι) (hab : a ⊆ b) (hc : Disjoint c b) :
      F (c ∪ a) + F b ≤ F (c ∪ b) + F a := by
    induction c using Finset.induction_on with
    | empty => simp [add_comm]
    | @insert i c hi ih =>
      obtain ⟨hb,hd⟩ := disjoint_insert_left.mp hc
      have hinc := mono i (c ∪ a) (c ∪ b) (by simp [hi,hb]) (union_subset_union_right hab)
      rw [insert_union,insert_union]
      unfold diff at hinc
      linarith only [hinc,ih hd]
  intro a b
  have h' := lift (a ∩ b) b (a \ b) inter_subset_right sdiff_disjoint
  rw [sdiff_union_inter,sdiff_union_self_eq_union] at h'
  exact h'

theorem hfX (s : Finset ι) : ∀ b ⊆ s, Supermod (fun a => D.G s a b) := by
  intro b _
  refine supermod_of_diff fun i j a hij hi => ?_
  rw [D.diff2_X s b hi hij]
  exact div_nonneg (D.P.info_nn ..) (by positivity)

theorem hfY (s : Finset ι) : ∀ a ⊆ s, Supermod (D.G s a) := by
  intro a _
  refine supermod_of_diff fun i j b hij hi => ?_
  rw [D.diff2_V s a hi hij]
  exact div_nonneg (D.P.info_nn ..) (by positivity)


/-- BSC capacity in bits, using symmetry of binary entropy. -/
def C := 1 - bh D.γ / log 2

omit [DecidableEq ι] [Fintype ι] in
lemma bh_channel {z : ℝ} (hz : z ∈ Set.Icc (-1:ℝ) 1) : bh D.γ ≤ bh (D.γ*z) := by
  have upper (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ D.γ) : bh D.γ ≤ bh x := by
    exact binEntropy_strictAntiOn.antitoneOn
      (show (1+x)/2 ∈ Set.Icc (2:ℝ)⁻¹ 1 from ⟨by linarith,by linarith [D.hi]⟩)
      (show (1+D.γ)/2 ∈ Set.Icc (2:ℝ)⁻¹ 1 from ⟨by linarith [D.lo],by linarith [D.hi]⟩)
      (by linarith)
  rcases le_total 0 z with hz'|hz'
  · exact upper _ (mul_nonneg D.lo hz') (mul_le_of_le_one_right D.lo hz.2)
  · have he : bh (D.γ*z) = bh (D.γ*(-z)) := by
      unfold bh
      rw [show (1+D.γ*(-z))/2 = 1-(1+D.γ*z)/2 by ring,binEntropy_one_sub]
    rw [he]
    exact upper _ (mul_nonneg D.lo (neg_nonneg.mpr hz'))
      (mul_le_of_le_one_right D.lo (by linarith [hz.1]))

lemma V_budget (a : Finset ι) {b : Finset ι} {j : ι} (hj : j ∉ b) :
    1 - (D.P.H ((D.Z a b).add (D.v j)) - D.P.H (D.Z a b)) ≤ D.C := by
  rw [D.P.H_add,C]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← D.P.E_const (bh D.γ)]
  refine D.P.E_mono fun w _ => ?_
  rw [D.bias_v a hj]
  exact D.bh_channel (D.P.bias_bound ..)

theorem h1 {s : Finset ι} {δ : ℝ} (hx : D.G s s ∅ ≤ δ) :
    ∀ b ⊆ s, D.G s s b ≤ δ + (D.C / s.card) * b.card := by
  intro b hb
  clear hb
  induction b using Finset.induction_on with
  | empty => simpa using hx
  | @insert j b hj ih =>
    have h : diff (D.G s s) j b ≤ D.C / s.card := by
      rw [D.diff_V s s hj]
      exact div_le_div_of_nonneg_right (D.V_budget s hj) (by positivity)
    unfold diff at h
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    linarith only [h,ih]

lemma log_range : 2*log 2 ∈ Set.Icc (1:ℝ) 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h' := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h'
  constructor <;> linarith only [h,h']

/-- Equation (20) from (19), using the actual entropy deficits, predictors,
and averaged covariance matrices of one input distribution. -/
theorem from_curves (s : Finset ι) {ρ K : ℝ}
    (hρ : 0 < ρ) (hs : 3*ρ ≤ 1/2) (hg : 0 < D.γ^2) (hK : 0 ≤ K)
    (h19G : ∀ x ∈ unitI, ∀ y ∈ unitI, |pair s (D.G s) x y - x*y*D.C| ≤ K)
    (h19M : ∀ x ∈ window ρ, ∀ y ∈ window ρ,
      |pair s (pred s (D.H s)) x y - y*D.γ^2| ≤ K) :
    joint s ρ (D.A s) ≤ 8*K/ρ^2 ∧ joint s ρ (D.B s) ≤ 8*K/ρ^2/(D.γ^2)^2 ∧
      1 - (4*ρ+D.γ^2+2*K/(ρ*D.γ^2)) ≤ joint s ρ (D.L s) :=
  simultaneous s hρ hs hg (by linarith only [D.gamma2]) hK (D.G s) (D.H s)
    (D.A s) (D.B s) (D.L s) (D.hfX s) (D.hfY s) h19G h19M
    (D.hmono s) (D.hA s) (D.hB s) (D.hL s)

/-- Instantiate the existing mask transfer theorem. The signal estimates,
the flagged-mask entropy budget and its links at uniform density are
upstream inputs. No assumptions on covariance, regression, supermodularity
of the classical deficit, or derivative signs are used. -/
theorem from_signals {α : Type*} [Fintype α] {s : Finset ι} (hs : s.Nonempty)
    {ρ δ β : ℝ} (hρ : 0 < ρ) (hrho : 3*ρ ≤ 1/2)
    (hg : 0 < D.γ^2) (hsmall : D.γ^2 ≤ 1/12) (hδ : δ ≤ 6*(D.γ^2)^3)
    (hC : 2*log 2*D.C ≤ D.γ^2+(D.γ^2)^2) (hβ : β ∈ Set.Icc 0 (D.γ^2))
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (F : α → Finset ι → ℝ) (hF : ∀ a, Supermod (F a))
    (r : α → ι → ℝ) (hr : ∀ a i, r a i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (M U : (α → ι → ℝ) → ℝ)
    (h9 : ∀ z, (∀ a, Valid (z a)) → signal s w F z ≤ (1+β)*M z)
    (h10 : ∀ z, (∀ a, Valid (z a)) →
      0 ≤ M z ∧ 0 ≤ U z ∧ M z+2*log 2*U z ≤ 2*log 2*δ + 2*log 2*D.C*frac s w z)
    (h15 : D.γ^2*frac s w r - (D.γ^2)^2 ≤ signal s w F r)
    (linkM : ∀ y ∈ unitI, M (fun _ _ => y) = pair s (pred s (D.H s)) 0 y)
    (linkU : ∀ y ∈ unitI, U (fun _ _ => y) = pair s (D.G s) 0 y)
    (hx : D.G s s ∅ ≤ δ) :
    let K := 1024*(D.γ^2)^2
    joint s ρ (D.A s) ≤ 8*K/ρ^2 ∧ joint s ρ (D.B s) ≤ 8*K/ρ^2/(D.γ^2)^2 ∧
      1 - (4*ρ+D.γ^2+2*K/(ρ*D.γ^2)) ≤ joint s ρ (D.L s) :=
  mask_transfer hs hρ hrho (γ := D.γ) rfl hg hsmall log_range hδ hC hβ
    hw hw1 F hF r hr M U h9 h10 h15 (D.G s) (D.H s) (D.A s) (D.B s) (D.L s)
    linkM linkU (D.hfX s) (D.hfY s) (D.h1 hx) (D.hcond s) (D.hbit s)
    (D.hmono s) (D.hA s) (D.hB s) (D.hL s)

end Model

#print axioms Law.cov_info
#print axioms Model.cov_vv
#print axioms Model.gain_exact
#print axioms Model.hA
#print axioms Model.hB
#print axioms Model.hL
#print axioms Model.from_curves
#print axioms Model.from_signals

end QGapNoise
