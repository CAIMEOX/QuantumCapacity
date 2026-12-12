import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite sign prediction lemma for Q8.3

There is a single weighted finite sample space. The sign vector has uniform
marginal law on the Boolean cube. The target may have arbitrary additional
randomness on the same space. Our proof uses the original predictor throughout,
so that its own coefficients control the multiplicity after rounding.
-/

noncomputable section
namespace QGapPredictor
open Finset

structure Law (Ω : Type*) [Fintype Ω] where
  wt : Ω → ℝ
  nonneg : ∀ w, 0 ≤ wt w
  mass : ∑ w, wt w = 1

variable {Ω I J : Type*} [Fintype Ω]

namespace Law

def avg (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ w, μ.wt w * f w

variable (μ : Law Ω)

theorem avg_const (a : ℝ) : μ.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, μ.mass, one_mul]

theorem avg_add (f g : Ω → ℝ) :
    μ.avg (fun w => f w + g w) = μ.avg f + μ.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Ω → ℝ) :
    μ.avg (fun w => f w - g w) = μ.avg f - μ.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : Ω → ℝ) :
    μ.avg (fun w => a * f w) = a * μ.avg f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_sum [Fintype J] (f : J → Ω → ℝ) :
    μ.avg (fun w => ∑ j, f j w) = ∑ j, μ.avg (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (μ.nonneg w)

theorem avg_nonneg {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ μ.avg f :=
  sum_nonneg fun w _ => mul_nonneg (μ.nonneg w) (h w)

theorem cs (f g : Ω → ℝ) :
    μ.avg (fun w => f w * g w) ^ 2 ≤
      μ.avg (fun w => f w ^ 2) * μ.avg (fun w => g w ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun w => √(μ.wt w) * f w)
    (fun w => √(μ.wt w) * g w)
  have eq : ∀ w, √(μ.wt w) * f w * (√(μ.wt w) * g w) = μ.wt w * (f w * g w) := by
    intro w
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (μ.nonneg w)]
  simpa only [eq, mul_pow, Real.sq_sqrt (μ.nonneg _), avg] using h

/-- Equal masses of all sign strings, with no restriction on the other variables. -/
def Uniform [Fintype I] [DecidableEq I] (X : Ω → I → Bool) : Prop :=
  ∀ b, ∑ w with X w = b, μ.wt w = (Fintype.card (I → Bool) : ℝ)⁻¹

end Law

variable [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1

def linear (s : Finset I) (c : I → ℝ) (b : I → Bool) : ℝ :=
  ∑ i ∈ s, c i * sign (b i)

private def swapBit (i : I) (b : I → Bool) : I → Bool :=
  fun j => if j = i then !(b j) else b j

private theorem swapBit_inv (i : I) : Function.Involutive (swapBit i) := by
  intro b
  funext j
  by_cases h : j = i <;> simp [swapBit, h]

private theorem linear_swap {i : I} {s : Finset I} (hi : i ∉ s)
    (c : I → ℝ) (b : I → Bool) : linear s c (swapBit i b) = linear s c b := by
  refine sum_congr rfl fun j hj => ?_
  have h : j ≠ i := by rintro rfl; contradiction
  simp [swapBit, h]

variable [Fintype I] {μ : Law Ω} {X : Ω → I → Bool}

private theorem uniform_avg (hu : μ.Uniform X) (g : (I → Bool) → ℝ) :
    μ.avg (fun w => g (X w)) =
      ∑ b, (Fintype.card (I → Bool) : ℝ)⁻¹ * g b := by
  rw [Law.avg, ← sum_fiberwise univ X]
  refine sum_congr rfl fun b _ => ?_
  rw [← hu b, sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

private theorem symmetrize (hu : μ.Uniform X) (i : I) (g : (I → Bool) → ℝ) :
    2 * μ.avg (fun w => g (X w)) =
      μ.avg (fun w => g (X w) + g (swapBit i (X w))) := by
  rw [two_mul, μ.avg_add]
  congr 1
  rw [uniform_avg hu g, uniform_avg hu (fun b => g (swapBit i b))]
  exact (Fintype.sum_equiv ((swapBit_inv i).toPerm _) _ _ (fun _ => rfl)).symm

private theorem add_bit (hu : μ.Uniform X) {i : I} {s : Finset I} (hi : i ∉ s)
    (c : I → ℝ) (g : ℝ → ℝ) :
    2 * μ.avg (fun w => g (linear (insert i s) c (X w))) =
      μ.avg (fun w => g (linear s c (X w) + c i) + g (linear s c (X w) - c i)) := by
  rw [symmetrize hu i (fun b => g (linear (insert i s) c b))]
  congr 1
  funext w
  have ins : ∀ b, linear (insert i s) c b = linear s c b + c i * sign (b i) :=
    fun b => (sum_insert (f := fun j => c j * sign (b j)) hi).trans (add_comm ..)
  rw [ins, ins, linear_swap hi]
  cases h : X w i <;> simp [swapBit, h, sign, sub_eq_add_neg, add_comm]

/-- Even moments. All three estimates follow from single-coordinate flips. -/
theorem moments (hu : μ.Uniform X) (c : I → ℝ) (s : Finset I) :
    μ.avg (fun w => linear s c (X w) ^ 2) = ∑ i ∈ s, c i ^ 2 ∧
    μ.avg (fun w => linear s c (X w) ^ 4) =
      3 * (∑ i ∈ s, c i ^ 2) ^ 2 - 2 * ∑ i ∈ s, c i ^ 4 ∧
    μ.avg (fun w => linear s c (X w) ^ 6) ≤ 15 * (∑ i ∈ s, c i ^ 2) ^ 3 := by
  induction s using Finset.induction_on with
  | empty => simp [linear, μ.avg_const]
  | @insert i s hi ih =>
    have p2 (x y : ℝ) : (x+y)^2 + (x-y)^2 = 2*x^2 + 2*y^2 := by ring
    have p4 (x y : ℝ) : (x+y)^4 + (x-y)^4 = 2*x^4 + 12*y^2*x^2 + 2*y^4 := by ring
    have p6 (x y : ℝ) : (x+y)^6 + (x-y)^6 =
        2*x^6 + 30*y^2*x^4 + 30*y^4*x^2 + 2*y^6 := by ring
    have m2 := add_bit hu hi c (fun x => x^2)
    have m4 := add_bit hu hi c (fun x => x^4)
    have m6 := add_bit hu hi c (fun x => x^6)
    simp only [p2, p4, p6, μ.avg_add, μ.avg_const, μ.avg_mul, ih.1, ih.2.1] at m2 m4 m6
    simp only [sum_insert hi]
    refine ⟨by linarith only [m2], by linarith only [m4], ?_⟩
    have u : 0 ≤ c i ^ 2 * ∑ j ∈ s, c j ^ 4 := by positivity
    have v : 0 ≤ c i ^ 4 * ∑ j ∈ s, c j ^ 2 := by positivity
    have a : 0 ≤ c i ^ 6 := by positivity
    linarith only [m6, ih.2.2, u, v, a]

private theorem correlation (hu : μ.Uniform X) (c : I → ℝ) (i : I) (a : ℝ) :
    μ.avg (fun w => linear univ c (X w) * (a * sign (X w i))) = a * c i := by
  suffices 2 * μ.avg (fun w => linear univ c (X w) * (a * sign (X w i))) =
      2 * (a * c i) by linarith
  rw [symmetrize hu i (fun b => linear univ c b * (a * sign (b i)))]
  conv => rhs; rw [← μ.avg_const (2 * (a * c i))]
  congr 1
  funext w
  have ins (b : I → Bool) :
      linear univ c b = c i * sign (b i) + linear (univ.erase i) c b :=
    (add_sum_erase _ _ (mem_univ i)).symm
  rw [ins, ins, linear_swap (notMem_erase i univ)]
  cases h : X w i <;> simp [swapBit, h, sign] <;> ring

private theorem corr_bound {f Y g : Ω → ℝ} {h : ℝ}
    (herr : μ.avg (fun w => (f w - Y w)^2) ≤ h) (hg : ∀ w, g w ^ 2 = 1) :
    -√h ≤ μ.avg (fun w => (f w - Y w) * g w) ∧
      μ.avg (fun w => (f w - Y w) * g w) ≤ √h := by
  have hh := (μ.avg_nonneg (f := fun w => (f w - Y w)^2) (fun _ => sq_nonneg _)).trans herr
  have hs := μ.cs (fun w => f w - Y w) g
  simp only [hg, μ.avg_const, mul_one] at hs
  exact abs_le_of_sq_le_sq' ((hs.trans herr).trans_eq (Real.sq_sqrt hh).symm) (Real.sqrt_nonneg _)

private theorem moment_bounds {f Y : Ω → ℝ} {h s : ℝ}
    (hy : ∀ w, Y w ^ 2 = 1) (herr : μ.avg (fun w => (f w - Y w)^2) ≤ h)
    (hsmall : h ≤ 1/10000) (h2 : μ.avg (fun w => f w^2) = s)
    (h4 : μ.avg (fun w => f w^4) ≤ 3*s^2)
    (h6 : μ.avg (fun w => f w^6) ≤ 15*s^3) :
    1 - 2*√h ≤ s ∧ μ.avg (fun w => f w^4) ≤ s + 7*√h := by
  have hn := μ.avg_nonneg (f := fun w => (f w - Y w)^2) (fun _ => sq_nonneg _)
  have hh := hn.trans herr
  have he := Real.sqrt_nonneg h
  have he2 := Real.sq_sqrt hh
  have he1 : √h ≤ 1/100 := by nlinarith
  have v := corr_bound herr hy
  have split (w : Ω) : f w^2 =
      (f w - Y w)^2 + 2 * ((f w - Y w) * Y w) + 1 := by
    linarith only [hy w]
  have eq := h2
  simp only [split, μ.avg_add, μ.avg_const, μ.avg_mul] at eq
  have hlo : 1 - 2*√h ≤ s := by linarith only [v.1, hn, eq]
  have hhi : s ≤ 103/100 := by linarith only [v.2, herr, he1, hsmall, eq]
  have hs : 0 ≤ s := by linarith
  refine ⟨hlo, ?_⟩
  let g := fun w => f w^2 * (f w + Y w)
  have hg : μ.avg (fun w => g w ^ 2) ≤ 7^2 := by
    have pt (w : Ω) : g w ^ 2 ≤ 2 * (f w^6 + f w^4) := by
      dsimp [g]
      linarith only [sq_nonneg (f w^2 * (f w - Y w)),
        congrArg (fun a => f w^4 * a) (hy w)]
    have hpt := μ.avg_mono pt
    rw [μ.avg_mul, μ.avg_add] at hpt
    linarith only [hpt, h4, h6, pow_le_pow_left₀ hs hhi 2, pow_le_pow_left₀ hs hhi 3]
  have hsq := (μ.cs (fun w => f w - Y w) g).trans
    (mul_le_mul herr hg (μ.avg_nonneg (fun _ => sq_nonneg _)) hh)
  have eq4 (w : Ω) : (f w - Y w) * g w = f w^4 - f w^2 := by
    dsimp [g]
    linarith only [congrArg (fun a => f w^2 * a) (hy w)]
  simp only [eq4, μ.avg_sub, h2] at hsq
  have hu : (μ.avg (fun w => f w^4) - s)^2 ≤ (7 * √h)^2 := by
    rw [mul_pow, he2, mul_comm (7^2 : ℝ)]
    exact hsq
  exact sub_le_iff_le_add'.mp (abs_le_of_sq_le_sq' hu (by positivity)).2

omit [DecidableEq I] in
private theorem large_coeff (c : I → ℝ) {s h : ℝ}
    (hs : s = ∑ i, c i^2) (he : √h ≤ 1/100)
    (hlo : 1 - 2*√h ≤ s)
    (hfour : 3*s^2 - 2 * ∑ i, c i^4 ≤ s + 7*√h) :
    ∃ i, 1 - 7*√h ≤ c i^2 := by
  have hs0 : 0 < s := by linarith
  have hne : (univ : Finset I).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hs
    linarith
  obtain ⟨i, _, him⟩ := exists_max_image univ (fun j => c j^2) hne
  have ht : ∑ j, c j^4 ≤ c i^2 * s := by
    rw [hs, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have a := mul_le_mul_of_nonneg_right (him j hj) (sq_nonneg (c j))
    linarith only [a]
  refine ⟨i, ?_⟩
  have hv : 0 ≤ √h * (8*s - 7) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  apply le_of_mul_le_mul_right _ hs0
  linarith only [mul_le_mul_of_nonneg_right hlo hs0.le, hv, ht, hfour]

/-- The indicator of disagreement. -/
def loss (x y : ℝ) : ℝ := if x = y then 0 else 1

private theorem loss_id {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x*y = 1 - 2 * loss x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [loss]

/-- A low-error linear prediction of an arbitrary sign target can be replaced by
one signed coordinate. The bound is on the original coefficient with that sign.
The coordinate type need not be assumed nonempty. -/
theorem round_one (hu : μ.Uniform X) (Y : Ω → ℝ) (hy : ∀ w, Y w = 1 ∨ Y w = -1)
    (c : I → ℝ) {h : ℝ}
    (herr : μ.avg (fun w => (linear univ c (X w) - Y w)^2) ≤ h)
    (hsmall : h ≤ 1/10000) :
    ∃ i a, (a = 1 ∨ a = -1) ∧ 1/2 ≤ a * c i ∧
      μ.avg (fun w => loss (Y w) (a * sign (X w i))) ≤ 4*√h := by
  have hh := (μ.avg_nonneg (f := fun w => (linear univ c (X w) - Y w)^2)
    (fun _ => sq_nonneg _)).trans herr
  have he : √h ≤ 1/100 := by nlinarith [Real.sq_sqrt hh]
  have hy2 (w : Ω) : Y w ^ 2 = 1 := by rcases hy w with h | h <;> rw [h] <;> norm_num
  obtain ⟨h2, h4, h6⟩ := moments hu c univ
  have hv : 0 ≤ ∑ i, c i^4 := by positivity
  obtain ⟨hlo, hhi⟩ := moment_bounds hy2 herr hsmall h2 (by linarith only [h4, hv]) h6
  rw [h4] at hhi
  obtain ⟨i, hi⟩ := large_coeff c rfl he hlo hhi
  obtain ⟨a, ha, hpos⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ 0 ≤ a * c i := by
    rcases le_total 0 (c i) with hs | hs
    · exact ⟨1, Or.inl rfl, by simpa⟩
    · exact ⟨-1, Or.inr rfl, by simpa⟩
  have ha2 : a^2 = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hc : 1 - 7*√h ≤ a * c i := by
    apply (sq_le_sq₀ (by linarith) hpos).mp
    rw [mul_pow, ha2, one_mul]
    nlinarith [Real.sqrt_nonneg h]
  refine ⟨i, a, ha, by linarith, ?_⟩
  have gs (w : Ω) : a * sign (X w i) = 1 ∨ a * sign (X w i) = -1 := by
    rcases ha with rfl | rfl <;> cases X w i <;> norm_num [sign]
  have gs2 (w : Ω) : (a * sign (X w i))^2 = 1 := by
    rcases gs w with g | g <;> rw [g] <;> norm_num
  have v := (corr_bound herr gs2).2
  simp only [sub_mul, μ.avg_sub, correlation hu c i a, loss_id (hy _) (gs _),
    μ.avg_const, μ.avg_mul] at v
  linarith only [v, hc]

omit [Fintype I] in
/-- A row-square bound (in Q8.3 this follows from the squared operator norm)
bounds the number of selected columns in every row. -/
theorem multiplicity [Fintype J] (c : J → I → ℝ) (pick : J → I) (a : J → ℝ)
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hbig : ∀ j, 1/2 ≤ a j * c j (pick j))
    {K : ℝ} (hrow : ∀ i, ∑ j, c j i ^ 2 ≤ K) (i : I) :
    ((univ.filter (fun j => pick j = i)).card : ℝ) ≤ 4*K := by
  let s := univ.filter (fun j => pick j = i)
  have hsub : (∑ j ∈ s, c j i ^ 2) ≤ K :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans (hrow i)
  have hi : (∑ _j ∈ s, (1:ℝ)/4) ≤ ∑ j ∈ s, c j i ^ 2 := by
    refine sum_le_sum fun j hj => ?_
    have hb := hbig j
    rw [(mem_filter.mp hj).2] at hb
    rcases ha j with he | he <;> rw [he] at hb <;> nlinarith only [hb]
  rw [sum_const, nsmul_eq_mul] at hi
  change (s.card : ℝ) ≤ 4*K
  linarith only [hi, hsub]

/-- Simultaneous rounding for any finite family of targets using the same X.
The choices are fixed across all samples, including any hidden randomness. -/
theorem round_family [Fintype J] (hu : μ.Uniform X)
    (Y : J → Ω → ℝ) (hy : ∀ j w, Y j w = 1 ∨ Y j w = -1)
    (c : J → I → ℝ) (h : J → ℝ)
    (herr : ∀ j, μ.avg (fun w => (linear univ (c j) (X w) - Y j w)^2) ≤ h j)
    (hsmall : ∀ j, h j ≤ 1/10000)
    {K : ℝ} (hrow : ∀ i, ∑ j, c j i ^ 2 ≤ K) :
    ∃ (pick : J → I) (a : J → ℝ), (∀ j, a j = 1 ∨ a j = -1) ∧
      (∀ j, 1/2 ≤ a j * c j (pick j)) ∧
      (∀ j, μ.avg (fun w => loss (Y j w) (a j * sign (X w (pick j)))) ≤ 4*√(h j)) ∧
      (∀ i, ((univ.filter (fun j => pick j = i)).card : ℝ) ≤ 4*K) := by
  choose pick a ha hc he using
    fun j => round_one hu (Y j) (hy j) (c j) (herr j) (hsmall j)
  exact ⟨pick, a, ha, hc, he, multiplicity c pick a ha hc hrow⟩

/-!
## Returning to the original signs and averaging over the record

A slice is the conditional law at a fixed record z. Its row set I omits S
and its column set J omits T. Both may vary with z. The star coordinates are
the independent signs in the coupling. The original coordinates need no
independence hypothesis. The final theorem uses only *averaged* costs for the
coupling and prediction, plus the per-record row-square bound.
-/

structure Slice (Ω I J : Type*) [Fintype Ω] [Fintype I] [DecidableEq I] where
  μ : Law Ω
  star : Ω → I → Bool
  uniform : μ.Uniform star
  original : Ω → I → ℝ
  Y : J → Ω → ℝ
  hy : ∀ j w, Y j w = 1 ∨ Y j w = -1
  c : J → I → ℝ

namespace Slice
variable (p : Slice Ω I J)

def mse (j : J) : ℝ :=
  p.μ.avg (fun w => (linear univ (p.c j) (p.star w) - p.Y j w)^2)

theorem mse_nonneg (j : J) : 0 ≤ p.mse j := p.μ.avg_nonneg fun _ => sq_nonneg _

def gap (i : I) : ℝ :=
  p.μ.avg (fun w => loss (p.original w i) (sign (p.star w i)))

def coupling : ℝ := ∑ i, p.gap i

abbrev Keep := {j // p.mse j ≤ 1/10000}

variable [Fintype J]

def cost : ℝ := ∑ j, p.mse j

def roots : ℝ := ∑ j, √(p.mse j)

structure Assignment (K : ℝ) where
  pick : p.Keep → I
  a : p.Keep → ℝ
  ha : ∀ j, a j = 1 ∨ a j = -1
  big : ∀ j, 1/2 ≤ a j * p.c j (pick j)
  good : ∀ j : p.Keep, p.μ.avg (fun w => loss (p.Y j w) (a j * sign (p.star w (pick j)))) ≤
    4*√(p.mse j)
  count : ∀ i, ((univ.filter (fun j => pick j = i)).card : ℝ) ≤ 4*K

variable {K : ℝ}

private theorem subsum (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j : p.Keep, f j ≤ ∑ j, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => p.mse j ≤ 1/10000) f]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)

theorem assign (hrow : ∀ i, ∑ j, p.c j i ^ 2 ≤ K) : Nonempty (p.Assignment K) := by
  have hsub (i : I) : ∑ j : p.Keep, p.c j i ^ 2 ≤ K :=
    (p.subsum (fun j => p.c j i ^ 2) (fun _ => sq_nonneg _)).trans (hrow i)
  obtain ⟨pick, a, ha, hc, he, hn⟩ := round_family p.uniform
    (fun j : p.Keep => p.Y j) (fun j => p.hy j) (fun j => p.c j) (fun j => p.mse j)
    (fun _ => le_rfl) (fun j => j.prop) hsub
  exact ⟨⟨pick, a, ha, hc, he, hn⟩⟩

private theorem erased :
    (Fintype.card J : ℝ) - Fintype.card p.Keep ≤ 10000*p.cost := by
  let q := fun j => p.mse j ≤ 1/10000
  have hc := Fintype.sum_subtype_add_sum_subtype q (fun _ => (1:ℝ))
  have ht := Fintype.sum_subtype_add_sum_subtype q p.mse
  have hpos : 0 ≤ ∑ j : Subtype q, p.mse j := sum_nonneg fun j _ => p.mse_nonneg j
  have hbad : ∑ _j : {j // ¬ q j}, (1:ℝ) ≤
      10000 * ∑ j : {j // ¬ q j}, p.mse j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hj : 1/10000 < p.mse j := lt_of_not_ge j.prop
    linarith
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hc hbad
  change (Fintype.card J : ℝ) - Fintype.card (Subtype q) ≤ 10000 * ∑ j, p.mse j
  linarith only [hc, hbad, ht, hpos]

private theorem loss_triangle (x y a b : ℝ) : loss y (a*x) ≤ loss y (a*b) + loss x b := by
  by_cases h : x = b
  · simp [h, loss]
  · simp only [loss, ite_eq_right h]
    split_ifs <;> norm_num

/-- Number of omitted columns plus expected errors on retained columns,
now evaluated against the original (possibly highly correlated) coordinates. -/
def total (t : p.Assignment K) (N : ℝ) : ℝ :=
  N - Fintype.card p.Keep +
    ∑ j : p.Keep, p.μ.avg (fun w => loss (p.Y j w) (t.a j * p.original w (t.pick j)))

theorem total_le (t : p.Assignment K) (N : ℝ) :
    p.total t N ≤ N - Fintype.card J + 10000*p.cost + 4*p.roots + 4*K*p.coupling := by
  have g (i : I) : 0 ≤ p.gap i :=
    p.μ.avg_nonneg fun _ => by unfold loss; split <;> norm_num
  have charges : ∑ j : p.Keep, p.gap (t.pick j) ≤ 4*K*p.coupling := by
    rw [← sum_fiberwise' univ t.pick p.gap, coupling, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (t.count i) (g i)
  have hs (j : p.Keep) :
      p.μ.avg (fun w => loss (p.Y j w) (t.a j * p.original w (t.pick j))) ≤
        4*√(p.mse j) + p.gap (t.pick j) := by
    have ht := p.μ.avg_mono fun w => loss_triangle (p.original w (t.pick j))
      (p.Y j w) (t.a j) (sign (p.star w (t.pick j)))
    rw [p.μ.avg_add] at ht
    exact ht.trans (add_le_add_left (t.good j) _)
  have hall := sum_le_sum (s := univ) (fun j _ => hs j)
  rw [sum_add_distrib, ← mul_sum] at hall
  have hroot : ∑ j : p.Keep, √(p.mse j) ≤ p.roots :=
    p.subsum (fun j => √(p.mse j)) (fun _ => Real.sqrt_nonneg _)
  unfold total
  linarith only [p.erased, charges, hall, hroot]

theorem roots_sq {N : ℝ} (hsize : (Fintype.card J : ℝ) ≤ N) :
    p.roots^2 ≤ N*p.cost := by
  have hv := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (fun j => √(p.mse j))
  simp only [one_mul, one_pow, Real.sq_sqrt (p.mse_nonneg _), sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hsize (sum_nonneg fun j _ => p.mse_nonneg j))

end Slice

/-- Equation (21), given the pre-rounding budgets in Q8.3. The choice of
assignment depends only on the record z. No conditional upper bound is assumed
for either the total prediction error or the total coupling cost. -/
theorem round_conditional {Z : Type*} [Fintype Z]
    {O A B : Z → Type*} [∀ z, Fintype (O z)] [∀ z, Fintype (A z)]
    [∀ z, DecidableEq (A z)] [∀ z, Fintype (B z)]
    (ν : Law Z) (p : ∀ z, Slice (O z) (A z) (B z))
    {N K ρ D w₀ : ℝ} (hn : 0 < N) (hk : 0 ≤ K)
    (hsize : ∀ z, (Fintype.card (B z) : ℝ) ≤ N)
    (hrow : ∀ z i, ∑ j, (p z).c j i ^ 2 ≤ K)
    (hmask : ν.avg (fun z => N - Fintype.card (B z)) ≤ 2*ρ*N)
    (hcost : ν.avg (fun z => (p z).cost) ≤ D*N)
    (hcoup : ν.avg (fun z => (p z).coupling) ≤ w₀*N) :
    ∃ t : ∀ z, (p z).Assignment K,
      ν.avg (fun z => (p z).total (t z) N) / N ≤ 2*ρ + 10000*D + 4*√D + 4*K*w₀ := by
  have hd : 0 ≤ D := nonneg_of_mul_nonneg_left
    (le_trans (ν.avg_nonneg (fun z => sum_nonneg fun j _ => (p z).mse_nonneg j)) hcost) hn
  let t := fun z => Classical.choice ((p z).assign (hrow z))
  refine ⟨t, (div_le_iff₀ hn).mpr ?_⟩
  have hmean : ν.avg (fun z => (p z).roots) ≤ N * √D := by
    have hs := ν.cs (fun _ => 1) (fun z => (p z).roots)
    simp only [one_mul, one_pow, ν.avg_const] at hs
    have he := ν.avg_mono (fun z => (p z).roots_sq (hsize z))
    rw [ν.avg_mul] at he
    have ht := hs.trans (he.trans (mul_le_mul_of_nonneg_left hcost hn.le))
    have hg : N * (D*N) = (N * √D)^2 := by rw [mul_pow, Real.sq_sqrt hd]; ring
    exact (abs_le_of_sq_le_sq' (ht.trans_eq hg) (by positivity)).2
  have bound := ν.avg_mono (fun z => (p z).total_le (t z) N)
  simp only [ν.avg_add, ν.avg_mul] at bound
  linarith only [bound, hmask, hcost, hmean, mul_le_mul_of_nonneg_left hcoup hk]

namespace Slice
variable [Fintype J] (p : Slice Ω I J)

/-- Squared operator norm of the matrix sending row vectors to predictions. -/
def OpBound (K : ℝ) : Prop :=
  ∀ x : I → ℝ, ∑ j, (∑ i, p.c j i * x i)^2 ≤ K * ∑ i, x i^2

def centeredCost (a : I → ℝ) : ℝ :=
  p.μ.avg fun w => ∑ j, ((∑ i, p.c j i * (p.original w i - a i)) - p.Y j w)^2

variable {K : ℝ}

theorem row_sq (hop : p.OpBound K) (i : I) : ∑ j, p.c j i ^ 2 ≤ K := by
  simpa [mul_ite, ite_pow] using hop (fun k => if k = i then 1 else 0)

private theorem transfer_bit {x : ℝ} (hx : x = 1 ∨ x = -1) (b : Bool) (a : ℝ) :
    (sign b - (x-a))^2 ≤ 2 * (4 * loss x (sign b) + a^2) := by
  have h : (sign b - x)^2 = 4 * loss x (sign b) := by
    rcases hx with rfl | rfl <;> cases b <;> norm_num [loss, sign]
  linarith only [h, sq_nonneg (sign b - x - a)]

/-- Transfer the original centered prediction to the uniform signs.
The centers can be arbitrary here, with a cost for their squared norm. -/
theorem transfer (a : I → ℝ)
    (hx : ∀ w i, p.original w i = 1 ∨ p.original w i = -1)
    (hk : 0 ≤ K) (hop : p.OpBound K) :
    p.cost ≤ 2 * p.centeredCost a + 4*K * (4*p.coupling + ∑ i, a i^2) := by
  let v := fun w i => p.original w i - a i
  let u := fun w i => sign (p.star w i) - v w i
  let gapAt := fun w i => loss (p.original w i) (sign (p.star w i))
  have step (w : Ω) : (∑ j, (linear univ (p.c j) (p.star w) - p.Y j w)^2) ≤
      2 * (∑ j, ((∑ i, p.c j i * v w i) - p.Y j w)^2) +
        4*K * (4 * (∑ i, gapAt w i) + ∑ i, a i^2) := by
    have hu : (∑ i, u w i ^ 2) ≤ 2 * (4 * (∑ i, gapAt w i) + ∑ i, a i^2) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun i _ => transfer_bit (hx w i) _ _
    have hs (j : J) :
        (linear univ (p.c j) (p.star w) - p.Y j w)^2 ≤
          2 * ((∑ i, p.c j i * v w i) - p.Y j w)^2 + 2 * (∑ i, p.c j i * u w i)^2 := by
      have eq : linear univ (p.c j) (p.star w) =
          (∑ i, p.c j i * v w i) + ∑ i, p.c j i * u w i := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        dsimp [u]
        ring
      rw [eq]
      linarith only [sq_nonneg ((∑ i, p.c j i * v w i) - p.Y j w - ∑ i, p.c j i * u w i)]
    have hall := sum_le_sum (s := univ) (fun j _ => hs j)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hall
    linarith only [hall, hop (u w), mul_le_mul_of_nonneg_left hu hk]
  have h := p.μ.avg_mono step
  rw [p.μ.avg_add, p.μ.avg_mul, p.μ.avg_mul, p.μ.avg_add, p.μ.avg_mul, p.μ.avg_const,
    p.μ.avg_sum, p.μ.avg_sum (fun i w => gapAt w i)] at h
  exact h

end Slice

/-- From the centered estimate of Q8.2 to (21). The remaining inputs come
from the entropy and coupling step of Q8.3. In that application the centers
are conditional means, and Λ is the natural logarithm of 2. -/
theorem round_centered {Z : Type*} [Fintype Z]
    {O A B : Z → Type*} [∀ z, Fintype (O z)] [∀ z, Fintype (A z)]
    [∀ z, DecidableEq (A z)] [∀ z, Fintype (B z)]
    (ν : Law Z) (p : ∀ z, Slice (O z) (A z) (B z))
    (a : ∀ z, A z → ℝ)
    {N K ρ D₀ w₀ Λ z₀ : ℝ} (hn : 0 < N) (hk : 0 ≤ K)
    (hsize : ∀ z, (Fintype.card (B z) : ℝ) ≤ N)
    (hop : ∀ z, (p z).OpBound K)
    (hx : ∀ z w i, (p z).original w i = 1 ∨ (p z).original w i = -1)
    (hmask : ν.avg (fun z => N - Fintype.card (B z)) ≤ 2*ρ*N)
    (hcenter : ν.avg (fun z => (p z).centeredCost (a z)) ≤ (D₀+ρ)*N)
    (hcoup : ν.avg (fun z => (p z).coupling) ≤ w₀*N)
    (hbias : ν.avg (fun z => ∑ i, (a z i)^2) ≤ 2*Λ*z₀*N) :
    let D := 2*(D₀+ρ) + 4*K*(4*w₀ + 2*Λ*z₀)
    ∃ t : ∀ z, (p z).Assignment K,
      ν.avg (fun z => (p z).total (t z) N) / N ≤ 2*ρ + 10000*D + 4*√D + 4*K*w₀ := by
  let D := 2*(D₀+ρ) + 4*K*(4*w₀ + 2*Λ*z₀)
  have hcost : ν.avg (fun z => (p z).cost) ≤ D*N := by
    have ht := ν.avg_mono (fun z => (p z).transfer (a z) (hx z) hk (hop z))
    simp only [ν.avg_add, ν.avg_mul] at ht
    unfold D
    linarith only [ht, hcenter, mul_le_mul_of_nonneg_left hcoup hk, mul_le_mul_of_nonneg_left hbias hk]
  exact round_conditional ν p hn hk hsize (fun z => (p z).row_sq (hop z)) hmask hcost hcoup

#print axioms moments
#print axioms round_one
#print axioms round_family
#print axioms round_conditional
#print axioms round_centered

end QGapPredictor

