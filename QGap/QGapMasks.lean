import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset

/-!
Finite mask calculations for ordinary-gap.md, Q7 and Q8.1.
No restriction on the size of the ground set or on the flag distribution.
Use s = univ on a finite coordinate type. On a larger type, extend set
functions by intersection with s, which preserves supermodularity.
The functions of a set can take arbitrary real values. The entropy and
covariance inequalities used to instantiate the numerical hypotheses are
separate mathematical inputs.
-/
noncomputable section
namespace QGapMasks

variable {ι : Type*} [DecidableEq ι]

def wt (s : Finset ι) (p : ι → ℝ) (t : Finset ι) : ℝ :=
  ∏ i ∈ s, if i ∈ t then p i else 1 - p i

def ev (s : Finset ι) (p : ι → ℝ) (F : Finset ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, wt s p t * F t

def Valid (p : ι → ℝ) : Prop := ∀ i, p i ∈ Set.Icc (0 : ℝ) 1

lemma wt_nonneg {p : ι → ℝ} (hp : Valid p) (s t : Finset ι) : 0 ≤ wt s p t := by
  refine prod_nonneg fun i _ ↦ ?_
  split
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2

lemma wt_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (p : ι → ℝ) (t : Finset ι) :
    wt s p (insert i t) = wt s p t := by
  refine prod_congr rfl fun j hj ↦ ?_
  have h : j ≠ i := ne_of_mem_of_not_mem hj hi
  simp [h]

lemma ev_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (p : ι → ℝ) (F : Finset ι → ℝ) :
    ev (insert i s) p F =
      (1-p i) * ev s p F + p i * ev s p (fun t ↦ F (insert i t)) := by
  unfold ev
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hit := notMem_mono (mem_powerset.mp ht) hi
    simp [wt, prod_insert hi, hit, mul_assoc]
  · refine sum_congr rfl fun t _ ↦ ?_
    have hwt := wt_insert hi p t
    unfold wt at *
    simp only [prod_insert hi, mem_insert_self, ite_true, hwt, mul_assoc]

lemma ev_const (s : Finset ι) (p : ι → ℝ) (c : ℝ) : ev s p (fun _ ↦ c) = c := by
  induction s using Finset.induction_on with
  | empty => simp [ev, wt]
  | @insert i s hi ih => rw [ev_insert hi, ih]; ring

lemma wt_sum (s : Finset ι) (p : ι → ℝ) :
    ∑ t ∈ s.powerset, wt s p t = 1 := by
  simpa [ev] using ev_const s p 1

lemma ev_nonneg {p : ι → ℝ} (hp : Valid p) {s : Finset ι} {F : Finset ι → ℝ}
    (h : ∀ t ⊆ s, 0 ≤ F t) : 0 ≤ ev s p F :=
  sum_nonneg fun t ht ↦ mul_nonneg (wt_nonneg hp _ _) (h t (mem_powerset.mp ht))

def diff (F : Finset ι → ℝ) (i : ι) (t : Finset ι) : ℝ := F (insert i t) - F t

/-- Directional first derivative, including on the boundary of the cube. -/
def d1 (s : Finset ι) (p d : ι → ℝ) (F : Finset ι → ℝ) : ℝ :=
  ∑ i ∈ s, d i * ev (s.erase i) p (diff F i)

/-- Ordered pairs of distinct coordinates. -/
def d2 (s : Finset ι) (p d : ι → ℝ) (F : Finset ι → ℝ) : ℝ :=
  ∑ i ∈ s, d i * d1 (s.erase i) p d (diff F i)

def path (p d : ι → ℝ) (x : ℝ) (i : ι) : ℝ := p i + x * d i

lemma wt_deriv (s : Finset ι) (p d : ι → ℝ) (t : Finset ι) (x : ℝ) :
    HasDerivAt (fun y ↦ wt s (path p d y) t)
      (∑ i ∈ s, wt (s.erase i) (path p d x) t * (if i ∈ t then d i else -d i)) x := by
  let A := fun i y ↦ if i ∈ t then path p d y i else 1 - path p d y i
  let b := fun i ↦ if i ∈ t then d i else -d i
  have h (i : ι) (_ : i ∈ s) : HasDerivAt (A i) (b i) x := by
    have hh : HasDerivAt (fun y ↦ path p d y i) (d i) x := by
      simpa [path] using (((hasDerivAt_id' x).mul_const (d i)).const_add (p i))
    by_cases hi : i ∈ t
    · simpa [A, b, hi] using hh
    · simpa [A, b, hi] using hh.const_sub 1
  simpa only [A, b, wt, smul_eq_mul] using HasDerivAt.fun_finsetProd h

lemma ev_deriv (s : Finset ι) (p d : ι → ℝ) (F : Finset ι → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ ev s (path p d y) F) (d1 s (path p d x) d F) x := by
  refine (HasDerivAt.fun_sum (u := s.powerset)
    fun t _ ↦ (wt_deriv s p d t x).mul_const (F t)).congr_deriv ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have splitSum : s.powerset = (insert i (s.erase i)).powerset := by
    rw [insert_erase hi]
  rw [splitSum, sum_powerset_insert (notMem_erase i s), ← sum_add_distrib]
  unfold ev
  rw [mul_sum]
  refine sum_congr rfl fun t ht ↦ ?_
  have hit := notMem_mono (mem_powerset.mp ht) (notMem_erase i s)
  rw [wt_insert (notMem_erase i s)]
  simp only [diff, hit, ite_false, mem_insert_self, ite_true]
  ring

lemma d1_deriv (s : Finset ι) (p d : ι → ℝ) (F : Finset ι → ℝ) (x : ℝ) :
    HasDerivAt (fun y ↦ d1 s (path p d y) d F) (d2 s (path p d x) d F) x :=
  HasDerivAt.fun_sum (u := s) fun i _ ↦
    (ev_deriv (s.erase i) p d (diff F i) x).const_mul (d i)

/-- Strong subadditivity of the underlying state gives this sign for negative entropy. -/
def Supermod (F : Finset ι → ℝ) : Prop :=
  ∀ a b, F a + F b ≤ F (a ∪ b) + F (a ∩ b)

lemma Supermod.four_point {F : Finset ι → ℝ} (hF : Supermod F)
    {i j : ι} {t : Finset ι} (hij : i ≠ j) :
    0 ≤ diff (diff F i) j t := by
  have h := hF (insert i t) (insert j t)
  have hu : insert i t ∪ insert j t = insert i (insert j t) := by
    ext k
    simp only [mem_union, mem_insert]
    tauto
  have hn : insert i t ∩ insert j t = t := by
    ext k
    simp only [mem_inter, mem_insert]
    by_cases hk : k = i
    · subst k
      simp [hij]
    · simp [hk]
      exact fun hk' ↦ Or.inr hk'
  rw [hu, hn] at h
  unfold diff
  linarith

lemma d2_nonneg {p d : ι → ℝ} (s : Finset ι) (hp : Valid p)
    (hd : ∀ i j, 0 ≤ d i * d j) {F : Finset ι → ℝ} (hF : Supermod F) :
    0 ≤ d2 s p d F := by
  refine sum_nonneg fun i _ ↦ ?_
  unfold d1
  rw [mul_sum]
  refine sum_nonneg fun j hj ↦ ?_
  rw [← mul_assoc]
  refine mul_nonneg (hd i j) (ev_nonneg hp fun t _ ↦ ?_)
  exact hF.four_point (mem_erase.mp hj).1.symm

abbrev unitI := Set.Icc (0 : ℝ) 1

def blend (p q : ι → ℝ) (x : ℝ) (i : ι) : ℝ := (1-x)*p i + x*q i

omit [DecidableEq ι] in
lemma blend_path (p q : ι → ℝ) :
    blend p q = path p (fun i ↦ q i - p i) := by
  funext x i
  unfold blend path
  ring

omit [DecidableEq ι] in
lemma valid_blend {p q : ι → ℝ} (hp : Valid p) (hq : Valid q)
    {x : ℝ} (hx : x ∈ unitI) : Valid (blend p q x) := by
  intro i
  have hc := (convex_Icc (0 : ℝ) 1) (hp i) (hq i) (sub_nonneg.mpr hx.2) hx.1
    (show 1 - x + x = 1 by ring)
  simpa [smul_eq_mul, blend] using hc

/-- The two endpoints must be comparable. This is not joint convexity on the cube. -/
theorem ev_convex (s : Finset ι) {F : Finset ι → ℝ} (hF : Supermod F)
    {p q : ι → ℝ} (hp : Valid p) (hq : Valid q) (hcmp : p ≤ q ∨ q ≤ p) :
    ConvexOn ℝ unitI (fun x ↦ ev s (blend p q x) F) := by
  rw [blend_path]
  let d := fun i ↦ q i - p i
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun x ↦ d1 s (path p d x) d F) (f'' := fun x ↦ d2 s (path p d x) d F)
    (fun x _ ↦ (ev_deriv s p d F x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (ev_deriv s p d F x).hasDerivWithinAt)
    (fun x _ ↦ (d1_deriv s p d F x).hasDerivWithinAt) ?_
  intro x hx
  have hv := valid_blend hp hq (interior_subset hx)
  rw [blend_path] at hv
  refine d2_nonneg s hv ?_ hF
  intro i j
  rcases hcmp with h | h
  · exact mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (h j))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h i)) (sub_nonpos.mpr (h j))

lemma chord {g : ℝ → ℝ} (hg : ConvexOn ℝ unitI g) {x : ℝ} (hx : x ∈ unitI) :
    g x ≤ (1-x)*g 0 + x*g 1 := by
  have h := hg.2 (show (0:ℝ) ∈ unitI from ⟨le_rfl, zero_le_one⟩)
    (show (1:ℝ) ∈ unitI from ⟨zero_le_one, le_rfl⟩)
    (sub_nonneg.mpr hx.2) hx.1 (show 1 - x + x = 1 by ring)
  simpa [smul_eq_mul] using h

lemma ev_chord (s : Finset ι) {F : Finset ι → ℝ} (hF : Supermod F)
    {p q : ι → ℝ} (hp : Valid p) (hq : Valid q) (hcmp : p ≤ q ∨ q ≤ p)
    {x : ℝ} (hx : x ∈ unitI) :
    ev s (blend p q x) F ≤ (1-x)*ev s p F + x*ev s q F := by
  have h0 : blend p q 0 = p := by ext; simp [blend]
  have h1 : blend p q 1 = q := by ext; simp [blend]
  simpa [h0,h1] using chord (ev_convex s hF hp hq hcmp) hx

section Flags
variable {α : Type*} [Fintype α]

/-- Average over an arbitrary finite flag. Put c = γ²/N, b = 5γ⁴,
    F a = L_a / N. No positivity is required of each flag's own deficit. -/
def residual (s : Finset ι) (w : α → ℝ) (F : α → Finset ι → ℝ)
    (c b : ℝ) (z : α → ι → ℝ) : ℝ :=
  b + ∑ a, w a * (c * ∑ i ∈ s, z a i - ev s (z a) (F a))

lemma residual_chord (s : Finset ι) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {F : α → Finset ι → ℝ} (hF : ∀ a, Supermod (F a)) (c b : ℝ)
    {p q : α → ι → ℝ} (hp : ∀ a, Valid (p a)) (hq : ∀ a, Valid (q a))
    (hcmp : ∀ a, p a ≤ q a ∨ q a ≤ p a) {x : ℝ} (hx : x ∈ unitI) :
    (1-x)*residual s w F c b p + x*residual s w F c b q ≤
      residual s w F c b (fun a ↦ blend (p a) (q a) x) := by
  unfold residual
  rw [mul_add, mul_add x, add_add_add_comm, ← add_mul, sub_add_cancel, one_mul,
      mul_sum, mul_sum, ← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun a _ ↦ ?_)
  have hev := ev_chord s (hF a) (hp a) (hq a) (hcmp a) hx
  have e : ∑ i ∈ s, blend (p a) (q a) x i =
      (1-x) * ∑ i ∈ s, p a i + x * ∑ i ∈ s, q a i := by
    simp only [blend, sum_add_distrib, mul_sum]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hev (hw a)]

/-- Q7, both interpolation steps. The second uses the auxiliary scalar
    (1-q)/5 in the unit interval to keep *exactly* 1/6 of q.
    This also works at q=0, q=1 and q=1/6, without division by q.
    The input r is allowed to be any flag-dependent point in [1/3,2/3].
    R≥0 is (16); R(r)≤6γ⁴ is (15), with B_* ≤ γ⁴. -/
theorem uniform_residual (s : Finset ι) {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    {F : α → Finset ι → ℝ} (hF : ∀ a, Supermod (F a)) (c γ : ℝ)
    (r : α → ι → ℝ) (hr : ∀ a i, r a i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (h16 : ∀ z, (∀ a, Valid (z a)) → 0 ≤ residual s w F c (5*γ^4) z)
    (h15 : residual s w F c (5*γ^4) r ≤ 6*γ^4) (q : ℝ) (hq : q ∈ unitI) :
    residual s w F c (5*γ^4) (fun _ _ ↦ q) ≤ 216*γ^4 := by
  let p := fun (_ : α) (_ : ι) ↦ (1/6 : ℝ)
  let z := fun a i ↦ (6*r a i - 1/6)/5
  have hp : ∀ a, Valid (p a) := by intro a i; norm_num [p]
  have hz : ∀ a, Valid (z a) := by
    intro a i
    unfold z
    constructor <;> linarith only [(hr a i).1,(hr a i).2]
  have hcmp : ∀ a, p a ≤ z a ∨ z a ≤ p a := by
    intro a
    left
    intro i
    simp only [p,z]
    linarith only [(hr a i).1]
  have hx : (5/6:ℝ) ∈ unitI := by norm_num [unitI]
  have h1 := residual_chord s hw hF c (5*γ^4) hp hz hcmp hx
  have e1 : (fun a ↦ blend (p a) (z a) (5/6)) = r := by
    funext a i
    simp only [p,z,blend]
    ring
  rw [e1] at h1
  have h36 : residual s w F c (5*γ^4) p ≤ 36*γ^4 := by
    linarith only [h1, h16 z hz, h15]
  let v := fun (_ : α) (_ : ι) ↦ q
  let u := fun (_ : α) (_ : ι) ↦ (1-q)/5
  have hv : ∀ a, Valid (v a) := fun _ _ ↦ hq
  have hu : ∀ a, Valid (u a) := by
    intro a i
    unfold u
    constructor <;> linarith only [hq.1,hq.2]
  have hcmp' : ∀ a, v a ≤ u a ∨ u a ≤ v a := by
    intro a
    rcases le_total q ((1-q)/5) with h | h
    · exact .inl (fun _ ↦ h)
    · exact .inr (fun _ ↦ h)
  have h2 := residual_chord s hw hF c (5*γ^4) hv hu hcmp' hx
  have e2 : (fun a ↦ blend (v a) (u a) (5/6)) = p := by
    funext a i
    simp only [v,u,p,blend]
    ring
  rw [e2] at h2
  change residual s w F c (5*γ^4) v ≤ _
  linarith only [h2,h36,h16 u hu]

end Flags

section Constants
/- The variable g in this section is γ², t is 2 ln 2. All information
   quantities are divided by N. The parameter assumptions follow from
   (7), (15), β ≤ γ² and γ² ≤ 1/12. -/

lemma noise_budget {g t δ : ℝ} (hg : g ≤ 1/12) (ht : t ∈ Set.Icc (1:ℝ) 2)
    (hδ : δ ≤ 6*g^3) : t*δ ≤ g^2 ∧ δ ≤ g^2 := by
  have h : 6*g^3 ≤ g^2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg g)]
  have h' := hδ.trans h
  constructor
  · have ht' : 0 ≤ t := le_trans zero_le_one ht.1
    linarith only [mul_le_mul_of_nonneg_left h' ht',
      mul_le_mul_of_nonneg_right ht.2 (sq_nonneg g)]
  · linarith only [h',sq_nonneg g]

/-- Q7, (16) and the two bounds of (18). Here l is the mean mask size
    divided by N, m is its mean squared prediction score and D is its
    retained entropy deficit. R denotes the actual residual. Bound h9 is
    (9), h10 follows by dropping nonnegative higher terms using (7),(10). -/
lemma prediction_bounds {g t δ C β l m D R : ℝ}
    (hg : g ≤ 1/12) (ht : t ∈ Set.Icc (1:ℝ) 2)
    (hδ : δ ≤ 6*g^3) (hC : t*C ≤ g + g^2)
    (hβ : β ∈ Set.Icc 0 g) (hl : l ∈ unitI) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (h9 : g*l + 5*g^2 - R ≤ (1+β)*m) (h10 : m+t*D ≤ t*δ+t*C*l) :
    m ≤ g*l + 2*g^2 ∧ 0 ≤ R ∧
      (R ≤ 216*g^2 → g*l-220*g^2 ≤ m ∧ D ≤ 230*g^2) := by
  have hc : t*C*l ≤ g*l + g^2 := by
    linarith only [mul_le_mul_of_nonneg_right hC hl.1,
      mul_le_mul_of_nonneg_left hl.2 (sq_nonneg g)]
  have hmD : m+D ≤ g*l+2*g^2 := by
    linarith only [h10, hc, (noise_budget hg ht hδ).1,
      mul_le_mul_of_nonneg_right ht.1 hD]
  have hm' : m ≤ g*l+2*g^2 := by linarith only [hmD,hD]
  have hβm : β*m ≤ 2*g^2 := by
    have hg0 := hβ.1.trans hβ.2
    have h1 : m ≤ 2*g := by
      linarith only [hm', mul_le_mul_of_nonneg_left hl.2 hg0,
        mul_le_mul_of_nonneg_left hg hg0, hg0]
    linarith only [mul_le_mul_of_nonneg_right hβ.2 hm,
      mul_le_mul_of_nonneg_left h1 hg0]
  refine ⟨hm', by linarith only [hm', h9, hβm, sq_nonneg g], ?_⟩
  intro hR
  constructor <;> linarith only [h9,hβm,hR,hmD,sq_nonneg g]

lemma secant_left {f : ℝ → ℝ} (hf : ConvexOn ℝ unitI f)
    {x y a : ℝ} (hx : x ∈ unitI) (hy : y ∈ unitI) (hxy : x ≤ y)
    (ha : HasDerivAt f a x) : a*(y-x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with h | h
  · subst y; simp
  have hs := hf.le_slope_of_hasDerivAt hx hy h ha
  rw [slope_def_field] at hs
  exact (le_div_iff₀ (sub_pos.mpr h)).mp hs

lemma secant_right {f : ℝ → ℝ} (hf : ConvexOn ℝ unitI f)
    {x y a : ℝ} (hx : x ∈ unitI) (hy : y ∈ unitI) (hxy : x ≤ y)
    (ha : HasDerivAt f a y) : f y - f x ≤ a*(y-x) := by
  rcases hxy.eq_or_lt with h | h
  · subst y; simp
  have hs := hf.slope_le_of_hasDerivAt hx hy h ha
  rw [slope_def_field] at hs
  exact (div_le_iff₀ (sub_pos.mpr h)).mp hs

/-- Q7, (19) at any one q, from the genuine entropy endpoints, (18),
    monotonicity of conditional prediction and the derivative lower bound.
    hG is discharged by the Bernoulli calculation for a supermodular slice. -/
theorem curve_bounds {g t δ C q : ℝ} {G e M : ℝ → ℝ}
    (hg : g ≤ 1/12) (ht : t ∈ Set.Icc (1:ℝ) 2)
    (hδ : δ ≤ 6*g^3) (hC : t*C ≤ g + g^2) (hq : q ∈ unitI)
    (hG : ConvexOn ℝ unitI G) (he : ∀ s, HasDerivAt G (e s) s)
    (h0 : G 0 ∈ Set.Icc 0 (230*g^2)) (h1 : G 1 ≤ δ+q*C)
    (hm : q*g-220*g^2 ≤ M 0) (hm' : ∀ s ∈ unitI, M 0 ≤ M s)
    (hb : ∀ s ∈ unitI, M s ≤ t*e s) {s : ℝ} (hs : s ∈ unitI) :
    |G s - s*q*C| ≤ 230*g^2 ∧ (s ≤ 1/2 → |M s - q*g| ≤ 1024*g^2) := by
  have u0 : (0:ℝ) ∈ unitI := ⟨le_rfl,zero_le_one⟩
  have u1 : (1:ℝ) ∈ unitI := ⟨zero_le_one,le_rfl⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hδ' := noise_budget hg ht hδ
  have hc : t*C*q ≤ g*q+g^2 := by
    linarith only [mul_le_mul_of_nonneg_right hC hq.1,
      mul_le_mul_of_nonneg_left hq.2 (sq_nonneg g)]
  have htG : t*(s*q*C - G s) ≤ 221*g^2 := by
    have hsl := secant_left hG u0 hs hs.1 (he 0)
    have hsl' : t*(s*q*C - G s) ≤ 221*g^2*s := by
      linarith only [mul_le_mul_of_nonneg_right hc hs.1,
        mul_le_mul_of_nonneg_right (hm.trans (hb 0 u0)) hs.1,
        mul_le_mul_of_nonneg_left hsl ht0.le, mul_nonneg ht0.le h0.1]
    linarith only [hsl', mul_le_mul_of_nonneg_left hs.2 (sq_nonneg g)]
  constructor
  · apply abs_le.mpr
    constructor
    · have haux : t*(s*q*C - G s) ≤ t*(230*g^2) := by
        linarith only [htG,mul_le_mul_of_nonneg_right ht.1 (sq_nonneg g),sq_nonneg g]
      linarith only [le_of_mul_le_mul_left haux ht0]
    · have h1' : G 1 ≤ 230*g^2 + q*C := by
        linarith only [h1,hδ'.2,sq_nonneg g]
      linarith only [chord hG hs,mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.mpr hs.2),
        mul_le_mul_of_nonneg_left h1' hs.1]
  · intro hs'
    apply abs_le.mpr
    constructor
    · linarith only [hm,hm' s hs,sq_nonneg g]
    · have hsl := secant_left hG hs u1 hs.2 (he s)
      have he' : (M s - q*g)*(1-s) ≤ 223*g^2 := by
        linarith only [mul_le_mul_of_nonneg_right (hb s hs) (sub_nonneg.mpr hs.2),
          mul_le_mul_of_nonneg_left hsl ht0.le, mul_le_mul_of_nonneg_left h1 ht0.le,
          hδ'.1,htG,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hs.2),
          mul_nonneg (sq_nonneg g) hs.1]
      apply le_of_mul_le_mul_right _ (show 0 < 1-s by linarith only [hs'])
      linarith only [he', mul_le_mul_of_nonneg_left hs' (sq_nonneg g), sq_nonneg g]

end Constants

section Density

def avg (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) : ℝ := ev s (fun _ ↦ x) F
def first (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) : ℝ :=
  d1 s (fun _ ↦ x) (fun _ ↦ 1) F
def second (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) : ℝ :=
  d2 s (fun _ ↦ x) (fun _ ↦ 1) F

omit [DecidableEq ι] in
lemma density_path (x : ℝ) :
    path (fun (_ : ι) ↦ 0) (fun _ ↦ 1) x = fun _ ↦ x := by
  ext
  simp [path]

lemma avg_deriv (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) :
    HasDerivAt (avg s F) (first s F x) x := by
  have h := ev_deriv s (fun _ ↦ 0) (fun _ ↦ 1) F x
  simp only [density_path] at h
  exact h

lemma first_deriv (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) :
    HasDerivAt (first s F) (second s F x) x := by
  have h := d1_deriv s (fun _ ↦ 0) (fun _ ↦ 1) F x
  simp only [density_path] at h
  exact h

lemma avg_cont (s : Finset ι) (F : Finset ι → ℝ) : Continuous (avg s F) :=
  continuous_iff_continuousAt.mpr fun x ↦ (avg_deriv s F x).continuousAt

lemma first_cont (s : Finset ι) (F : Finset ι → ℝ) : Continuous (first s F) :=
  continuous_iff_continuousAt.mpr fun x ↦ (first_deriv s F x).continuousAt

lemma second_cont (s : Finset ι) (F : Finset ι → ℝ) : Continuous (second s F) := by
  exact continuous_finsetSum s fun i _ ↦
    continuous_const.mul (first_cont (s.erase i) (diff F i))

lemma avg_convex (s : Finset ι) {F : Finset ι → ℝ} (hF : Supermod F) :
    ConvexOn ℝ unitI (avg s F) := by
  have h0 : Valid (fun (_:ι) ↦ (0:ℝ)) := fun _ ↦ ⟨le_rfl,zero_le_one⟩
  have h1 : Valid (fun (_:ι) ↦ (1:ℝ)) := fun _ ↦ ⟨zero_le_one,le_rfl⟩
  refine (ev_convex s hF h0 h1 (.inl fun _ ↦ zero_le_one)).congr ?_
  intro x _
  have h : blend (fun (_:ι) ↦ 0) (fun _ ↦ 1) x = fun _ ↦ x := by
    ext
    simp [blend]
  dsimp only
  rw [h]
  rfl

lemma first_formula (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) :
    first s F x = ∑ i ∈ s, avg (s.erase i) (fun t ↦ F (insert i t) - F t) x := by
  simp [first, d1, avg]
  rfl

lemma second_formula (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) :
    second s F x = ∑ i ∈ s, ∑ j ∈ s.erase i,
      avg ((s.erase i).erase j)
        (fun t ↦ (F (insert i (insert j t)) - F (insert j t)) - (F (insert i t) - F t)) x := by
  simp [second, d2, d1, avg]
  rfl

/-- One uniform real density in [ρ,2ρ], then eliminated exactly. -/
def mean (ρ : ℝ) (f : ℝ → ℝ) := (∫ x in ρ..2*ρ, f x) / ρ

lemma mean_mono {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ Set.Icc ρ (2*ρ), f x ≤ g x) :
    mean ρ f ≤ mean ρ g :=
  div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by linarith) (hf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) h) hρ.le

lemma mean_const {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) : mean ρ (fun _ ↦ c) = c := by
  unfold mean
  rw [intervalIntegral.integral_const,smul_eq_mul,div_eq_iff hρ.ne']
  ring

lemma mean_scale (ρ c : ℝ) (f : ℝ → ℝ) :
    mean ρ (fun x ↦ c*f x) = c * mean ρ f := by
  unfold mean
  rw [intervalIntegral.integral_const_mul,mul_div_assoc]

lemma mean_deriv (ρ : ℝ) {f g : ℝ → ℝ}
    (hg : Continuous g) (he : ∀ x, HasDerivAt f (g x) x) :
    mean ρ g = (f (2*ρ) - f ρ) / ρ := by
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ he x)
    (hg.intervalIntegrable _ _)]

def mixWt (s : Finset ι) (ρ : ℝ) (a : Finset ι) :=
  mean ρ (fun x ↦ wt s (fun _ ↦ x) a)

def mixed (s : Finset ι) (ρ : ℝ) (F : Finset ι → ℝ) :=
  ∑ a ∈ s.powerset, mixWt s ρ a * F a

lemma mixed_eq (s : Finset ι) (ρ : ℝ) (F : Finset ι → ℝ) :
    mixed s ρ F = mean ρ (avg s F) := by
  have hwt (a : Finset ι) : Continuous (fun x ↦ wt s (fun _ ↦ x) a) := by
    exact continuous_iff_continuousAt.mpr fun x ↦ by
      simpa only [density_path] using (wt_deriv s (fun _ ↦ 0) (fun _ ↦ 1) a x).continuousAt
  unfold mixed mixWt avg ev mean
  rw [intervalIntegral.integral_finsetSum
    (f := fun a x ↦ wt s (fun _ ↦ x) a * F a)
    (fun a _ ↦ ((hwt a).mul continuous_const).intervalIntegrable _ _),sum_div]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_mul_const,div_mul_eq_mul_div]

theorem mixWt_distribution (s : Finset ι) {ρ : ℝ} (hρ : 0 < ρ) (hsmall : 2*ρ ≤ 1) :
    (∀ a, 0 ≤ mixWt s ρ a) ∧ ∑ a ∈ s.powerset, mixWt s ρ a = 1 := by
  constructor
  · intro a
    exact div_nonneg (intervalIntegral.integral_nonneg (by linarith)
      fun x hx ↦ wt_nonneg (fun _ ↦ ⟨hρ.le.trans hx.1,hx.2.trans hsmall⟩) s a) hρ.le
  · have h := mixed_eq s ρ (fun _ ↦ 1)
    have e : avg s (fun _ ↦ 1) = fun _ ↦ 1 := by ext; exact ev_const _ _ _
    rw [e,mean_const hρ] at h
    simpa [mixed] using h

def pair (s : Finset ι) (F : Finset ι → Finset ι → ℝ) (x y : ℝ) : ℝ :=
  avg s (fun a ↦ avg s (F a) y) x

/-- Both masks are sampled independently from the same finite mixture. -/
def joint (s : Finset ι) (ρ : ℝ) (F : Finset ι → Finset ι → ℝ) : ℝ :=
  mixed s ρ (fun a ↦ mixed s ρ (F a))

lemma joint_flip (s : Finset ι) (ρ : ℝ) (F : Finset ι → Finset ι → ℝ) :
    joint s ρ F = joint s ρ (Function.swap F) := by
  simp only [joint,mixed,mul_sum,Function.swap]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  ring

lemma pair_flip (s : Finset ι) (F : Finset ι → Finset ι → ℝ) (x y : ℝ) :
    pair s F x y = pair s (Function.swap F) y x := by
  simp only [pair,avg,ev,mul_sum,Function.swap]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  ring

lemma joint_identity (s : Finset ι) (ρ : ℝ) (F : Finset ι → Finset ι → ℝ) :
    joint s ρ F = mean ρ (fun x ↦ mean ρ (pair s F x)) ∧
      Continuous (fun x ↦ mean ρ (pair s F x)) := by
  have e : (fun x ↦ mean ρ (pair s F x)) = avg s (fun a ↦ mixed s ρ (F a)) := by
    funext x
    have h : pair s F x = avg s (fun b ↦ avg s (Function.swap F b) x) := by
      funext y
      exact pair_flip s F x y
    rw [h, ← mixed_eq]
    simp only [mixed,avg,ev,mul_sum,Function.swap]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [e]
  exact ⟨mixed_eq _ _ _,avg_cont _ _⟩

end Density

section Curvature

def window (ρ : ℝ) := Set.Icc ρ (2*ρ)

lemma window_unit {ρ : ℝ} (hρ : 0 < ρ) (hs : 3*ρ ≤ 1) {x : ℝ}
    (hx : x ∈ window ρ) : x ∈ unitI := ⟨hρ.le.trans hx.1, by linarith only [hx.2,hs,hρ]⟩

/-- Secants outside the averaging window, followed by the fundamental theorem
    of calculus, at any one fixed value of the other coordinate. -/
lemma mean_curvature {ρ C K : ℝ} (hρ : 0 < ρ) (hs : 3*ρ ≤ 1)
    {f h k : ℝ → ℝ} (hf : ConvexOn ℝ unitI f) (dh : ∀ x, HasDerivAt f (h x) x)
    (dk : ∀ x, HasDerivAt h (k x) x) (hk : Continuous k)
    (herr : ∀ x ∈ unitI, |f x - x*C| ≤ K) :
    mean ρ k ≤ 4*K/ρ^2 := by
  have u0 : (0:ℝ) ∈ unitI := ⟨le_rfl,zero_le_one⟩
  have u1 : ρ ∈ unitI := ⟨hρ.le,by linarith⟩
  have u2 : 2*ρ ∈ unitI := ⟨by linarith,by linarith⟩
  have u3 : 3*ρ ∈ unitI := ⟨by linarith,hs⟩
  have ha := secant_right hf u0 u1 hρ.le (dh ρ)
  have hb := secant_left hf u2 u3 (by linarith) (dh (2*ρ))
  rw [mean_deriv ρ hk dk,div_le_div_iff₀ hρ (pow_pos hρ 2)]
  have hmain : (h (2*ρ)-h ρ)*ρ ≤ 4*K := by
    linarith only [ha,hb,(abs_le.mp (herr _ u0)).2,(abs_le.mp (herr _ u1)).1,
      (abs_le.mp (herr _ u2)).1,(abs_le.mp (herr _ u3)).2]
  linarith only [mul_le_mul_of_nonneg_right hmain hρ.le]

lemma mean_gain {ρ g K : ℝ} (hρ : 0 < ρ)
    {M D : ℝ → ℝ} (hd : ∀ y, HasDerivAt M (D y) y) (hc : Continuous D)
    (herr : ∀ y ∈ window ρ, |M y - y*g| ≤ K) :
    g - 2*K/ρ ≤ mean ρ D := by
  have u1 : ρ ∈ window ρ := ⟨le_rfl,by linarith⟩
  have u2 : 2*ρ ∈ window ρ := ⟨by linarith,le_rfl⟩
  rw [mean_deriv ρ hc hd,le_div_iff₀ hρ,sub_mul,div_mul_cancel₀ _ hρ.ne']
  linarith only [(abs_le.mp (herr _ u1)).2,(abs_le.mp (herr _ u2)).1]

lemma pair_cont (s : Finset ι) (F : Finset ι → Finset ι → ℝ) (x : ℝ) :
    Continuous (pair s F x) := by
  have e : pair s F x = avg s (fun b ↦ avg s (Function.swap F b) x) :=
    funext fun y ↦ pair_flip s F x y
  rw [e]
  exact avg_cont _ _

lemma joint_upper {s : Finset ι} {ρ C : ℝ} (hρ : 0 < ρ)
    {F : Finset ι → Finset ι → ℝ} (h : ∀ x ∈ window ρ, mean ρ (pair s F x) ≤ C) :
    joint s ρ F ≤ C := by
  obtain ⟨hj,hc⟩ := joint_identity s ρ F
  rw [hj]
  exact (mean_mono hρ hc continuous_const h).trans_eq (mean_const hρ C)

lemma joint_lower {s : Finset ι} {ρ C : ℝ} (hρ : 0 < ρ)
    {F : Finset ι → Finset ι → ℝ} (h : ∀ x ∈ window ρ, C ≤ mean ρ (pair s F x)) :
    C ≤ joint s ρ F := by
  obtain ⟨hj,hc⟩ := joint_identity s ρ F
  rw [hj,← mean_const hρ C]
  exact mean_mono hρ continuous_const hc h

end Curvature

section Missing

lemma avg_mono {s : Finset ι} {x : ℝ} (hx : x ∈ unitI) {F G : Finset ι → ℝ}
    (h : ∀ a ⊆ s, F a ≤ G a) : avg s F x ≤ avg s G x :=
  sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (h a (mem_powerset.mp ha))
    (wt_nonneg (fun _ ↦ hx) _ _)

lemma avg_mul (s : Finset ι) (F : Finset ι → ℝ) (c x : ℝ) :
    avg s (fun a ↦ c * F a) x = c * avg s F x := by
  unfold avg ev
  rw [mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  ring

lemma avg_sum {κ : Type*} (s : Finset ι) (t : Finset κ) (F : κ → Finset ι → ℝ) (x : ℝ) :
    avg s (fun a ↦ ∑ i ∈ t, F i a) x = ∑ i ∈ t, avg s (F i) x := by
  unfold avg ev
  simp only [mul_sum]
  rw [sum_comm]

lemma avg_sub (s : Finset ι) (F G : Finset ι → ℝ) (x : ℝ) :
    avg s (fun a ↦ F a - G a) x = avg s F x - avg s G x := by
  simp only [avg,ev,mul_sub,sum_sub_distrib]

lemma avg_no {s : Finset ι} {i : ι} (hi : i ∈ s) (F : Finset ι → ℝ) (x : ℝ) :
    avg s (fun a ↦ if i ∈ a then 0 else F a) x = (1-x)*avg (s.erase i) F x := by
  set r := s.erase i
  have hn : i ∉ r := notMem_erase _ _
  have e : s = insert i r := (insert_erase hi).symm
  have hz (a : Finset ι) : (if i ∈ insert i a then (0:ℝ) else F (insert i a)) = 0 :=
    ite_eq_left (mem_insert_self _ _)
  nth_rw 1 [e]
  unfold avg
  rw [ev_insert hn]
  simp only [hz, ev_const,mul_zero,add_zero]
  congr 1
  refine sum_congr rfl fun a ha ↦ ?_
  simp [notMem_mono (mem_powerset.mp ha) hn]

lemma avg_independent {s : Finset ι} {i : ι} (hi : i ∈ s)
    (F : Finset ι → ℝ) (x : ℝ) (h : ∀ a, F (insert i a) = F a) :
    avg (s.erase i) F x = avg s F x := by
  have h' := ev_insert (notMem_erase i s) (fun _ ↦ x) F
  rw [insert_erase hi] at h'
  simp only [h] at h'
  unfold avg
  linarith only [h']

def off (s : Finset ι) (F : Finset ι → ℝ) (a : Finset ι) :=
  ∑ i ∈ s, ∑ j ∈ s.erase i,
    if i ∈ a then 0 else if j ∈ a then 0 else diff (diff F i) j a

/-- Both coordinates of an off-diagonal entry have to be unseen. -/
lemma off_identity (s : Finset ι) (F : Finset ι → ℝ) (x : ℝ) :
    avg s (off s F) x = (1-x)^2 * second s F x := by
  unfold off
  rw [avg_sum s s (fun i a ↦ ∑ j ∈ s.erase i,
    if i ∈ a then (0:ℝ) else if j ∈ a then 0 else diff (diff F i) j a),second_formula,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [avg_sum s (s.erase i) (fun j a ↦
    if i ∈ a then (0:ℝ) else if j ∈ a then 0 else diff (diff F i) j a),mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [avg_no hi,avg_no hj,sq,mul_assoc]
  rfl

lemma slice_supermod (s : Finset ι) {x : ℝ} (hx : x ∈ unitI)
    {F : Finset ι → Finset ι → ℝ} (h : ∀ a ⊆ s, Supermod (F a)) :
    Supermod (fun b ↦ avg s (fun a ↦ F a b) x) := by
  intro b c
  simp only [avg,ev,← sum_add_distrib,← mul_add]
  refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (wt_nonneg (fun _ ↦ hx) _ _)
  exact h a (mem_powerset.mp ha) b c

def slice (s : Finset ι) (F : Finset ι → Finset ι → ℝ) (x : ℝ) (b : Finset ι) :=
  avg s (fun a ↦ F a b) x

lemma pair_slice (s : Finset ι) (F : Finset ι → Finset ι → ℝ) (x : ℝ) :
    pair s F x = avg s (slice s F x) := funext fun y ↦ pair_flip s F x y

lemma slice_off (s : Finset ι) (F : Finset ι → Finset ι → ℝ) (x : ℝ) (b : Finset ι) :
    avg s (fun a ↦ off s (F a) b) x = off s (slice s F x) b := by
  unfold off
  rw [avg_sum s s (fun i a ↦ ∑ j ∈ s.erase i,
    if i ∈ b then (0:ℝ) else if j ∈ b then 0 else diff (diff (F a) i) j b)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [avg_sum s (s.erase i) (fun j a ↦
    if i ∈ b then (0:ℝ) else if j ∈ b then 0 else diff (diff (F a) i) j b)]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i ∈ b
  · simp [hi,avg,ev_const]
  by_cases hj : j ∈ b
  · simp [hj,hi,avg,ev_const]
  simp only [hi,hj,ite_false,diff,slice]
  rw [avg_sub,avg_sub,avg_sub]

/-- A fixed-mask Pinsker estimate supplies the hypothesis with k = 1
    for X, k = γ⁴ for unread Y. Here F is the entropy deficit divided by N
    and A the expected squared off-diagonal norm divided by N. -/
lemma curvature_point {s : Finset ι} {k x y : ℝ} {F A : Finset ι → Finset ι → ℝ}
    (hx : x ∈ unitI) (hy : y ∈ unitI) (hf : ∀ a ⊆ s, Supermod (F a))
    (h : ∀ a ⊆ s, ∀ b ⊆ s, k*A a b ≤ 2 * off s (F a) b) :
    k*pair s A x y ≤ 2 * second s (slice s F x) y := by
  have he : 0 ≤ second s (slice s F x) y :=
    d2_nonneg s (fun _ ↦ hy) (fun _ _ ↦ mul_nonneg zero_le_one zero_le_one)
      (slice_supermod s hx hf)
  have hu : (1-y)^2 ≤ 1 := by nlinarith only [hy.1,hy.2]
  rw [pair_slice, ← avg_mul]
  calc
    _ ≤ avg s (fun b ↦ 2*off s (slice s F x) b) y := by
      refine avg_mono hy fun b hb ↦ ?_
      rw [← slice_off]
      unfold slice
      rw [← avg_mul,← avg_mul]
      exact avg_mono hx fun a ha ↦ h a ha b hb
    _ = 2*((1-y)^2*second s (slice s F x) y) := by rw [avg_mul,off_identity]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hu he]

/-- H i a b is the per-site expected squared predictor, divided by N.
    The mask used for prediction excludes the predicted bit. -/
def pred (s : Finset ι) (H : ι → Finset ι → Finset ι → ℝ) (a b : Finset ι) :=
  ∑ i ∈ s, H i (a.erase i) b

def gain (s : Finset ι) (H : ι → Finset ι → Finset ι → ℝ) (a b : Finset ι) :=
  ∑ j ∈ s, if j ∈ b then 0 else
    ∑ i ∈ s, if i ∈ a then 0 else diff (H i (a.erase i)) j b

lemma gain_X (s : Finset ι) (H : ι → Finset ι → Finset ι → ℝ) (b : Finset ι) (j : ι)
    (x : ℝ) :
    avg s (fun a ↦ ∑ i ∈ s, if i ∈ a then 0 else diff (H i (a.erase i)) j b) x =
      (1-x)*diff (slice s (pred s H) x) j b := by
  rw [avg_sum s s (fun i a ↦ if i ∈ a then 0 else diff (H i (a.erase i)) j b)]
  unfold diff slice pred
  rw [avg_sum s s (fun i a ↦ H i (a.erase i) (insert j b)),
      avg_sum s s (fun i a ↦ H i (a.erase i) b),← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [avg_no hi, ← avg_sub]
  congr 1
  apply avg_independent hi
  intro a
  simp

/-- Mixed derivative identity. The factor 1-x is justified by erasing
    the very coordinate being predicted, even when x is not small. -/
lemma gain_identity (s : Finset ι) (H : ι → Finset ι → Finset ι → ℝ) (x y : ℝ) :
    pair s (gain s H) x y = (1-x)*(1-y) * first s (slice s (pred s H) x) y := by
  have e (b : Finset ι) : slice s (gain s H) x b =
      (1-x) * ∑ j ∈ s, if j ∈ b then 0 else diff (slice s (pred s H) x) j b := by
    unfold slice gain
    rw [avg_sum s s (fun j a ↦ if j ∈ b then 0 else
        ∑ i ∈ s, if i ∈ a then 0 else diff (H i (a.erase i)) j b),mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ b
    · simp [hj,avg,ev_const]
    · simp only [hj,ite_false]
      exact gain_X s H b j x
  rw [pair_slice]
  have ee := funext e
  rw [ee,avg_mul,avg_sum s s
    (fun j b ↦ if j ∈ b then 0 else diff (slice s (pred s H) x) j b)]
  rw [mul_assoc,first_formula]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [avg_no hj]
  rfl

/-- Nonnegative information gain, and the fixed-mask binary regression
    estimate after using 1-γ²(b'_j)^2 ≥ 1-γ². -/
lemma gain_point {s : Finset ι} {g x y : ℝ} {L : Finset ι → Finset ι → ℝ}
    {H : ι → Finset ι → Finset ι → ℝ}
    (hx : x ∈ unitI) (hy : y ∈ unitI)
    (hmono : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ j ∈ s, ∀ b ⊆ s.erase j, 0 ≤ diff (H i a) j b)
    (h : ∀ a ⊆ s, ∀ b ⊆ s, (1-g)*gain s H a b ≤ g*L a b) :
    0 ≤ first s (slice s (pred s H) x) y ∧
      (1-g)*((1-x)*(1-y))*first s (slice s (pred s H) x) y ≤ g*pair s L x y := by
  constructor
  · rw [first_formula]
    refine sum_nonneg fun j hj ↦ ?_
    refine ev_nonneg (fun _ ↦ hy) fun b hb ↦ ?_
    unfold slice
    rw [← avg_sub]
    refine ev_nonneg (fun _ ↦ hx) fun a ha ↦ ?_
    unfold pred
    rw [← sum_sub_distrib]
    exact sum_nonneg fun i hi ↦ hmono i hi _ (erase_subset_erase i ha) j hj b hb
  · rw [mul_assoc (1-g),← gain_identity]
    unfold pair
    rw [← avg_mul,← avg_mul]
    refine avg_mono hx fun a ha ↦ ?_
    rw [← avg_mul,← avg_mul]
    exact avg_mono hy fun b hb ↦ h a ha b hb

end Missing

section Q81

lemma joint_curvature {s : Finset ι} {ρ C K k : ℝ}
    (hρ : 0 < ρ) (hs : 3*ρ ≤ 1) (hk : 0 < k)
    {F A : Finset ι → Finset ι → ℝ}
    (hf : ∀ a ⊆ s, Supermod (F a))
    (h : ∀ a ⊆ s, ∀ b ⊆ s, k*A a b ≤ 2 * off s (F a) b)
    (herr : ∀ x ∈ unitI, ∀ y ∈ unitI, |pair s F x y - x*y*C| ≤ K) :
    joint s ρ A ≤ 8*K/ρ^2/k := by
  refine joint_upper hρ fun x hx ↦ ?_
  have hx' := window_unit hρ hs hx
  have hc := avg_convex s (slice_supermod s hx' hf)
  have hb : ∀ y ∈ unitI, |avg s (slice s F x) y - y*(x*C)| ≤ K := by
    intro y hy
    have h' := herr x hx' y hy
    rw [pair_slice,show x*y*C = y*(x*C) by ring] at h'
    exact h'
  have hu := mean_curvature hρ hs hc (avg_deriv s _) (first_deriv s _) (second_cont s _) hb
  have hp := mean_mono hρ ((pair_cont s A x).const_mul k)
    ((second_cont s (slice s F x)).const_mul 2)
    (fun y hy ↦ curvature_point hx' (window_unit hρ hs hy) hf h)
  rw [mean_scale,mean_scale] at hp
  rw [le_div_iff₀ hk]
  change mean ρ (second s (slice s F x)) ≤ _ at hu
  rw [show 8*K/ρ^2 = 2*(4*K/ρ^2) by ring]
  linarith only [hp,hu]

lemma joint_gain {s : Finset ι} {ρ g K : ℝ}
    (hρ : 0 < ρ) (hs : 3*ρ ≤ 1/2) (hg : 0 < g) (hg' : g ≤ 1) (hK : 0 ≤ K)
    {H : ι → Finset ι → Finset ι → ℝ} {L : Finset ι → Finset ι → ℝ}
    (hmono : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ j ∈ s, ∀ b ⊆ s.erase j, 0 ≤ diff (H i a) j b)
    (h : ∀ a ⊆ s, ∀ b ⊆ s, (1-g)*gain s H a b ≤ g*L a b)
    (herr : ∀ x ∈ window ρ, ∀ y ∈ window ρ, |pair s (pred s H) x y - y*g| ≤ K) :
    1 - (4*ρ+g+2*K/(ρ*g)) ≤ joint s ρ L := by
  refine joint_lower hρ fun x hx ↦ ?_
  let W := slice s (pred s H) x
  let c := (1-g)*(1-2*ρ)^2
  have hsmall : 3*ρ ≤ 1 := by linarith
  have hx' := window_unit hρ hsmall hx
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr hg') (sq_nonneg _)
  have hc' : c ≤ 1 := by
    have h1 : (1-2*ρ)^2 ≤ 1 := by nlinarith only [hρ,hs]
    unfold c
    linarith only [h1, mul_nonneg hg.le (sq_nonneg (1-2*ρ))]
  have hlo : 1 - (4*ρ+g) ≤ c := by
    unfold c
    linarith only [mul_nonneg (sub_nonneg.mpr hg') (sq_nonneg ρ),mul_nonneg hg.le hρ.le]
  have hlow : g - 2*K/ρ ≤ mean ρ (first s W) := by
    have e := herr x hx
    rw [pair_slice] at e
    exact mean_gain hρ (avg_deriv s W) (first_cont s W) e
  have hp : mean ρ (fun y ↦ c*first s W y) ≤ mean ρ (fun y ↦ g*pair s L x y) := by
    refine mean_mono hρ ((first_cont s W).const_mul c) ((pair_cont s L x).const_mul g)
      fun y hy ↦ ?_
    have hy' := window_unit hρ hsmall hy
    have hxy : c ≤ (1-g)*((1-x)*(1-y)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hg')
      rw [sq]
      exact mul_le_mul (sub_le_sub_left hx.2 1) (sub_le_sub_left hy.2 1)
        (by linarith) (sub_nonneg.mpr hx'.2)
    have he := gain_point hx' hy' hmono h
    exact (mul_le_mul_of_nonneg_right hxy he.1).trans he.2
  rw [mean_scale,mean_scale] at hp
  apply le_of_mul_le_mul_left _ hg
  rw [mul_sub,mul_add,show g*(2*K/(ρ*g)) = 2*K/ρ by field_simp]
  linarith only [hp,mul_le_mul_of_nonneg_left hlow hc,
    mul_le_mul_of_nonneg_right hlo hg.le,
    mul_le_mul_of_nonneg_right hc' (div_nonneg (mul_nonneg zero_le_two hK) hρ.le)]

/-- Q8.1, (20): the three bounds use the very same explicit product of two
    finite mask laws. G, H, A, B, L are functions on deterministic masks;
    in particular A, B, L are *squared* norms averaged over the remaining
    data and divided by N. The two h19 hypotheses are supplied by Q7.
    hA,hB are per-mask Pinsker; hL is per-mask binary regression.
    g = γ². -/
theorem simultaneous (s : Finset ι) {ρ g C K : ℝ}
    (hρ : 0 < ρ) (hs : 3*ρ ≤ 1/2) (hg : 0 < g) (hg' : g ≤ 1) (hK : 0 ≤ K)
    (G : Finset ι → Finset ι → ℝ) (H : ι → Finset ι → Finset ι → ℝ)
    (A B L : Finset ι → Finset ι → ℝ)
    (hfX : ∀ b ⊆ s, Supermod (fun a ↦ G a b))
    (hfY : ∀ a ⊆ s, Supermod (G a))
    (h19G : ∀ x ∈ unitI, ∀ y ∈ unitI, |pair s G x y - x*y*C| ≤ K)
    (h19M : ∀ x ∈ window ρ, ∀ y ∈ window ρ, |pair s (pred s H) x y - y*g| ≤ K)
    (hmono : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ j ∈ s, ∀ b ⊆ s.erase j, 0 ≤ diff (H i a) j b)
    (hA : ∀ a ⊆ s, ∀ b ⊆ s, A a b ≤ 2 * off s (fun a' ↦ G a' b) a)
    (hB : ∀ a ⊆ s, ∀ b ⊆ s, g^2*B a b ≤ 2 * off s (G a) b)
    (hL : ∀ a ⊆ s, ∀ b ⊆ s, (1-g)*gain s H a b ≤ g*L a b) :
    joint s ρ A ≤ 8*K/ρ^2 ∧ joint s ρ B ≤ 8*K/ρ^2/g^2 ∧
      1 - (4*ρ+g+2*K/(ρ*g)) ≤ joint s ρ L := by
  have hs' : 3*ρ ≤ 1 := by linarith
  refine ⟨?_,joint_curvature hρ hs' (pow_pos hg 2) hfY hB h19G,
    joint_gain hρ hs hg hg' hK hmono hL h19M⟩
  rw [joint_flip]
  have hswap : ∀ x ∈ unitI, ∀ y ∈ unitI, |pair s (Function.swap G) x y - x*y*C| ≤ K := by
    intro x hx y hy
    rw [← pair_flip,mul_comm x y]
    exact h19G y hy x hx
  have hbound := joint_curvature (F := Function.swap G) (A := Function.swap A)
    hρ hs' zero_lt_one hfX
    (fun b hb a ha ↦ by rw [one_mul]; exact hA a ha b hb) hswap
  simpa only [div_one] using hbound

end Q81

section Bridge

lemma avg_zero (s : Finset ι) (F : Finset ι → ℝ) : avg s F 0 = F ∅ := by
  unfold avg
  induction s using Finset.induction_on with
  | empty => simp [ev,wt]
  | @insert i s hi ih => rw [ev_insert hi]; simp [ih]

lemma avg_one (s : Finset ι) (F : Finset ι → ℝ) : avg s F 1 = F s := by
  unfold avg
  induction s using Finset.induction_on generalizing F with
  | empty => simp [ev,wt]
  | @insert i s hi ih => rw [ev_insert hi]; simp [ih]

lemma avg_card (s : Finset ι) (x : ℝ) :
    avg s (fun a ↦ (a.card : ℝ)) x = (s.card : ℝ)*x := by
  unfold avg
  induction s using Finset.induction_on with
  | empty => simp [ev,wt]
  | @insert i s hi ih =>
    rw [ev_insert hi,ih,card_insert_of_notMem hi]
    have e : ev s (fun _ ↦ x) (fun a ↦ ((insert i a).card : ℝ)) =
        ev s (fun _ ↦ x) (fun a ↦ (a.card : ℝ)) + ev s (fun _ ↦ x) (fun _ ↦ 1) := by
      unfold ev
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a ha ↦ ?_
      simp [card_insert_of_notMem (notMem_mono (mem_powerset.mp ha) hi),mul_add]
    rw [e,ih,ev_const]
    push_cast
    ring

lemma avg_add (s : Finset ι) (F G : Finset ι → ℝ) (x : ℝ) :
    avg s (fun a ↦ F a + G a) x = avg s F x + avg s G x := by
  simp only [avg,ev,mul_add,sum_add_distrib]

lemma G_right {s : Finset ι} (hs : s.Nonempty) {y δ C : ℝ}
    {G : Finset ι → Finset ι → ℝ} (hy : y ∈ unitI)
    (h : ∀ b ⊆ s, G s b ≤ δ + (C / s.card) * b.card) :
    pair s G 1 y ≤ δ + y*C := by
  unfold pair
  rw [avg_one]
  apply (avg_mono hy h).trans
  rw [avg_add,avg_mul,avg_card]
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have he : avg s (fun _ ↦ δ) y = δ := ev_const _ _ _
  rw [he]
  apply le_of_eq
  field_simp

lemma pred_cond {s : Finset ι} {x y : ℝ} (hx : x ∈ unitI) (hy : y ∈ unitI)
    {H : ι → Finset ι → Finset ι → ℝ}
    (h : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s, H i ∅ b ≤ H i a b) :
    pair s (pred s H) 0 y ≤ pair s (pred s H) x y := by
  unfold pair
  rw [avg_zero]
  have e : avg s (fun _ ↦ avg s (pred s H ∅) y) x = avg s (pred s H ∅) y :=
    ev_const _ _ _
  apply e.ge.trans
  refine avg_mono hx fun a ha ↦ avg_mono hy fun b hb ↦ sum_le_sum fun i hi ↦ ?_
  simp only [erase_empty]
  exact h i hi _ (erase_subset_erase i ha) b hb

/-- The derivative bound follows by conditioning on both masks and summing
    the per-bit entropy inequality. -/
lemma pred_entropy {s : Finset ι} {x y t : ℝ} (hx : x ∈ unitI) (hy : y ∈ unitI)
    {H : ι → Finset ι → Finset ι → ℝ} {G : Finset ι → Finset ι → ℝ}
    (h : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s, H i a b ≤ t*(G (insert i a) b - G a b)) :
    pair s (pred s H) x y ≤ t * first s (slice s (Function.swap G) y) x := by
  unfold pair pred
  have e (a : Finset ι) :
      avg s (fun b ↦ ∑ i ∈ s, H i (a.erase i) b) y =
        ∑ i ∈ s, avg s (H i (a.erase i)) y :=
    avg_sum s s (fun i b ↦ H i (a.erase i) b) y
  simp_rw [e]
  rw [avg_sum s s (fun i a ↦ avg s (H i (a.erase i)) y),first_formula,mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have he : ∀ a : Finset ι, avg s (H i ((insert i a).erase i)) y =
      avg s (H i (a.erase i)) y := by intro a; simp
  rw [← avg_independent hi (fun a ↦ avg s (H i (a.erase i)) y) x he, ← avg_mul]
  refine avg_mono (s := s.erase i) hx fun a ha ↦ ?_
  rw [erase_eq_of_notMem (notMem_mono ha (notMem_erase _ _))]
  unfold slice
  rw [← avg_sub,← avg_mul]
  exact avg_mono hy fun b hb ↦ h i hi a ha b hb

end Bridge

section Full
variable {α : Type*} [Fintype α]

def frac (s : Finset ι) (w : α → ℝ) (z : α → ι → ℝ) :=
  ∑ a, w a * ((∑ i ∈ s, z a i) / s.card)

def signal (s : Finset ι) (w : α → ℝ) (F : α → Finset ι → ℝ) (z : α → ι → ℝ) :=
  ∑ a, w a * ev s (z a) (F a)

omit [DecidableEq ι] in
lemma frac_valid {s : Finset ι} (hs : s.Nonempty) {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {z : α → ι → ℝ}
    (hz : ∀ a, Valid (z a)) : frac s w z ∈ unitI := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  constructor
  · exact sum_nonneg fun a _ ↦ mul_nonneg (hw a)
      (div_nonneg (sum_nonneg fun i _ ↦ (hz a i).1) hc.le)
  · apply le_trans _ hw1.le
    refine sum_le_sum fun a _ ↦ mul_le_of_le_one_right (hw a) ?_
    rw [div_le_iff₀ hc,one_mul]
    have h := sum_le_sum (s := s) (fun i _ ↦ (hz a i).2)
    simpa using h

omit [DecidableEq ι] in
lemma frac_uniform {s : Finset ι} (hs : s.Nonempty) {w : α → ℝ}
    (hw : ∑ a, w a = 1) (q : ℝ) : frac s w (fun _ _ ↦ q) = q := by
  have hc : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have e : (∑ _ ∈ s, q) / s.card = q := by
    simp only [sum_const,nsmul_eq_mul]
    field_simp
  simp only [frac,e,← sum_mul,hw,one_mul]

lemma residual_eq (s : Finset ι) (w : α → ℝ) (F : α → Finset ι → ℝ)
    (g b : ℝ) (z : α → ι → ℝ) :
    residual s w F (g/s.card) b z = g*frac s w z + b - signal s w F z := by
  unfold residual frac signal
  rw [add_comm _ b,add_sub_assoc,mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  ring

/-- End-to-end Q7–Q8.1 mask transfer.
  * `s` is the nonempty finite ground set; `w` the probability law of F.
  * `F a b` is L_a(b)/N. `signal` is its average over flags and masks,
    and `frac` is the expected sampled fraction.
  * `M z` and `D z` are the prediction and the bracketed deficit of (10),
    divided by N. The two links at uniform z identify them with (17).
  * `G a b` is the classical deterministic-mask deficit divided by N;
    `H i a b` is the expected squared predictor given those two masks,
    divided by N. `A B L` are as in simultaneous.
  * `t` is 2 ln 2, and `g = γ²`. The physical entropy hypotheses are (9),
    (10) with higher terms dropped, (15), strong subadditivity, conditional
    projection monotonicity, the deterministic noise budget, the per-bit
    entropy bound, and fixed-mask Pinsker and regression. No interpolation,
    differentiability, or averaged curvature assumptions are made. -/
theorem mask_transfer {s : Finset ι} (hs : s.Nonempty)
    {ρ γ g t δ C β : ℝ} (hρ : 0 < ρ) (hrho : 3*ρ ≤ 1/2)
    (hγ : γ^2 = g) (hg : 0 < g) (hsmall : g ≤ 1/12)
    (ht : t ∈ Set.Icc (1:ℝ) 2) (hδ : δ ≤ 6*g^3) (hC : t*C ≤ g+g^2)
    (hβ : β ∈ Set.Icc 0 g)
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (F : α → Finset ι → ℝ) (hF : ∀ a, Supermod (F a))
    (r : α → ι → ℝ) (hr : ∀ a i, r a i ∈ Set.Icc (1/3 : ℝ) (2/3))
    (M D : (α → ι → ℝ) → ℝ)
    (h9 : ∀ z, (∀ a, Valid (z a)) → signal s w F z ≤ (1+β)*M z)
    (h10 : ∀ z, (∀ a, Valid (z a)) →
      0 ≤ M z ∧ 0 ≤ D z ∧ M z+t*D z ≤ t*δ + t*C*frac s w z)
    (h15 : g*frac s w r - g^2 ≤ signal s w F r)
    (G : Finset ι → Finset ι → ℝ) (H : ι → Finset ι → Finset ι → ℝ)
    (A B L : Finset ι → Finset ι → ℝ)
    (linkM : ∀ y ∈ unitI, M (fun _ _ ↦ y) = pair s (pred s H) 0 y)
    (linkD : ∀ y ∈ unitI, D (fun _ _ ↦ y) = pair s G 0 y)
    (hfX : ∀ b ⊆ s, Supermod (fun a ↦ G a b))
    (hfY : ∀ a ⊆ s, Supermod (G a))
    (h1 : ∀ b ⊆ s, G s b ≤ δ + (C / s.card) * b.card)
    (hcond : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s, H i ∅ b ≤ H i a b)
    (hbit : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ b ⊆ s, H i a b ≤ t*(G (insert i a) b - G a b))
    (hmono : ∀ i ∈ s, ∀ a ⊆ s.erase i, ∀ j ∈ s, ∀ b ⊆ s.erase j, 0 ≤ diff (H i a) j b)
    (hA : ∀ a ⊆ s, ∀ b ⊆ s, A a b ≤ 2 * off s (fun a' ↦ G a' b) a)
    (hB : ∀ a ⊆ s, ∀ b ⊆ s, g^2*B a b ≤ 2 * off s (G a) b)
    (hL : ∀ a ⊆ s, ∀ b ⊆ s, (1-g)*gain s H a b ≤ g*L a b) :
    let K := 1024*g^2
    joint s ρ A ≤ 8*K/ρ^2 ∧ joint s ρ B ≤ 8*K/ρ^2/g^2 ∧
      1 - (4*ρ+g+2*K/(ρ*g)) ≤ joint s ρ L := by
  let R := residual s w F (g/s.card) (5*g^2)
  have he4 : γ^4 = g^2 := by rw [← hγ]; ring
  have hb (z : α → ι → ℝ) (hz : ∀ a, Valid (z a)) :
      M z ≤ g*frac s w z+2*g^2 ∧ 0 ≤ R z ∧
        (R z ≤ 216*g^2 → g*frac s w z - 220*g^2 ≤ M z ∧ D z ≤ 230*g^2) := by
    obtain ⟨hm,hd,hupper⟩ := h10 z hz
    apply prediction_bounds hsmall ht hδ hC hβ (frac_valid hs hw hw1 hz) hm hd _ hupper
    unfold R
    rw [residual_eq]
    linarith only [h9 z hz]
  have h16 : ∀ z, (∀ a, Valid (z a)) → 0 ≤ residual s w F (g/s.card) (5*γ^4) z := by
    rw [he4]
    exact fun z hz ↦ (hb z hz).2.1
  have hr' : residual s w F (g/s.card) (5*γ^4) r ≤ 6*γ^4 := by
    rw [residual_eq,he4]
    linarith only [h15]
  have h18 (y : ℝ) (hy : y ∈ unitI) :
      y*g - 220*g^2 ≤ pair s (pred s H) 0 y ∧ pair s G 0 y ∈ Set.Icc 0 (230*g^2) := by
    have hy' : ∀ _ : α, Valid (fun _ : ι ↦ y) := fun _ _ ↦ hy
    have hd := uniform_residual s hw hF (g/s.card) γ r hr h16 hr' y hy
    rw [he4] at hd
    have hbd := (hb (fun _ _ ↦ y) hy').2.2 hd
    rw [frac_uniform hs hw1, mul_comm g y] at hbd
    rw [← linkM y hy, ← linkD y hy]
    exact ⟨hbd.1,(h10 (fun _ _ ↦ y) hy').2.1,hbd.2⟩
  have h19 (x : ℝ) (hx : x ∈ unitI) (y : ℝ) (hy : y ∈ unitI) :
      |pair s G x y-x*y*C| ≤ 230*g^2 ∧
      (x ≤ 1/2 → |pair s (pred s H) x y-y*g| ≤ 1024*g^2) := by
    have hc : Supermod (slice s (Function.swap G) y) :=
      slice_supermod s (F := Function.swap G) hy hfX
    exact curve_bounds hsmall ht hδ hC hy (avg_convex s hc)
      (avg_deriv s _) (h18 y hy).2 (G_right hs hy h1)
      (h18 y hy).1 (fun _ hx' ↦ pred_cond hx' hy hcond)
      (fun _ hx' ↦ pred_entropy hx' hy hbit) hx
  refine simultaneous s (K := 1024*g^2) (C := C) hρ hrho hg (by linarith) (by positivity)
    G H A B L hfX hfY ?_ ?_ hmono hA hB hL
  · exact fun x hx y hy ↦ (h19 x hx y hy).1.trans (by linarith only [sq_nonneg g])
  · intro x hx y hy
    have hsmall' : 3*ρ ≤ 1 := by linarith
    exact (h19 x (window_unit hρ hsmall' hx) y (window_unit hρ hsmall' hy)).2
      (by linarith only [hx.2,hrho,hρ])

end Full

#print axioms ev_deriv
#print axioms d1_deriv
#print axioms ev_convex
#print axioms uniform_residual
#print axioms mixWt_distribution
#print axioms gain_identity
#print axioms simultaneous
#print axioms mask_transfer

end QGapMasks

