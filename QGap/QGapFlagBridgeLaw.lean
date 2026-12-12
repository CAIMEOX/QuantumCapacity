import QGapFourthBridgeMean
import QGapReadbackTags

/-!
# The common probability space of Q7–Q12

Original input symbols can have an arbitrary joint law, including atoms of
mass zero. Two families of independent public flags are generated conditionally
on the input. The noise, U and both mixture masks are independent seeds.
Disintegration by the flag gives the Flagged data used in Q7–Q10.
-/
open Finset QGap.Resampling QGap.Readback QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.FlagBridge

variable {ι Ω A B : Type}

def product [Fintype A] [Fintype B] (P : Law A) (Q : Law B) : Law (A × B) where
  mass w := P.mass w.1 * Q.mass w.2
  nonneg w := mul_nonneg (P.nonneg _) (Q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, Q.total, mul_one, P.total]

lemma product_E [Fintype A] [Fintype B] (P : Law A) (Q : Law B) (g : A × B → ℝ) :
    E (product P Q) g = E P (fun a => E Q (fun b => g (a,b))) := by
  simp only [E, product, Fintype.sum_prod_type, mul_sum, mul_assoc]

abbrev Triple (ι : Type) := Finset ι × Finset ι × Finset ι
abbrev Base (ι Ω : Type) := Ω × Triple ι × (ι → Bool)
abbrev Point (ι Ω : Type) := Base ι Ω × Flags ι
abbrev Raw (ι Ω : Type) := Ω × Finset ι
abbrev Body (ι Ω : Type) := QGapNoise.Model.Space ι (Raw ι Ω)
abbrev Outer (ι : Type) := Flags ι × Finset ι × Finset ι
abbrev Rule (ι Ω : Type) := QGapFourth.Rule ι (Flags ι × Finset (Raw ι Ω))
abbrev View (ι Ω : Type) := QGapFourth.View ι (Flags ι × Finset (Raw ι Ω))

def U (m : Triple ι) := m.1
def S (m : Triple ι) := m.2.1
def T (m : Triple ι) := m.2.2
def masks (b : Base ι Ω) := b.2.1
def key (s : Point ι Ω) : Outer ι := (s.2,s.1.2.1.2)
def body (s : Point ι Ω) : Body ι Ω := ((s.1.1,s.1.2.1.1),s.1.2.2)

def reorder : Point ι Ω ≃ Outer ι × Body ι Ω where
  toFun s := (key s,body s)
  invFun q := ((q.2.1.1,(q.2.1.2,q.1.2),q.2.2),q.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

structure Experiment (ι Ω : Type) [Fintype Ω] where
  P : Law Ω
  X : Ω → ι → Bool
  Y : Ω → ι → Bool
  u : Ω → ι → ℚ
  v : Ω → ι → ℚ
  u_range : ∀ w i, u w i ∈ Set.Icc 0 1
  v_range : ∀ w i, v w i ∈ Set.Icc 0 1
  γ : ℝ
  τ : ℝ
  ρ : ℝ
  γ_lo : 0 ≤ γ
  γ_hi : γ < 1
  τ_lo : 0 ≤ τ
  τ_hi : 2*τ ≤ 1
  ρ_lo : 0 < ρ
  ρ_hi : 2*ρ < 1

lemma flag_range {x : ℚ} (hx : x ∈ Set.Icc 0 1) :
    1/4 ≤ meanFlag x ∧ meanFlag x ≤ 3/4 := by
  have h : (0 : ℝ) ≤ x := by exact_mod_cast hx.1
  have h' : (x : ℝ) ≤ 1 := by exact_mod_cast hx.2
  unfold meanFlag
  constructor <;> linarith

def rateOf (f : Flags ι) (i : ι) := rate (f (true,i))
def weightOf (f : Flags ι) (i : ι) := flag (f (false,i))

lemma rate_bounds (f : Flags ι) (i : ι) : 1/3 ≤ rateOf f i ∧ rateOf f i ≤ 2/3 := by
  unfold rateOf rate
  split <;> norm_num

lemma weight_bounds (f : Flags ι) (i : ι) : 0 ≤ weightOf f i ∧ weightOf f i ≤ 1 :=
  flag_unit _

namespace Experiment
variable [Fintype Ω] (e : Experiment ι Ω)

def flags : Params Ω ι where
  prob w j := meanFlag (if j.1 then e.v w j.2 else e.u w j.2)
  low w j := (flag_range (by split; exact e.v_range ..; exact e.u_range ..)).1
  high w j := (flag_range (by split; exact e.v_range ..; exact e.u_range ..)).2

def t : Params (Base ι Ω) ι where
  prob b := e.flags.prob b.1
  low b := e.flags.low b.1
  high b := e.flags.high b.1

def draw : QGapNoise.Flagged.Draw ι (Flags ι) where
  ρ := e.ρ
  hr := e.ρ_lo
  small := e.ρ_hi
  z := rateOf
  valid _ _ := rate_unit _

def x (b : Base ι Ω) := e.X b.1
def y (b : Base ι Ω) := e.Y b.1
def noisy (b : Base ι Ω) (i : ι) := e.Y b.1 i == b.2.2 i

abbrev Extra (ι : Type) := Side (@U ι) S T
def extra := side masks U S T e.x e.noisy
def Z := record (I := ι) e.extra
def first (s : Point ι Ω) : Flags ι × (Σ a : Finset ι, ↥a → Bool) :=
  (s.2,⟨U (masks s.1), fun i => e.x s.1 i⟩)

variable [LinearOrder ι] [Fintype ι]

def μU : Law (Finset ι) where
  mass a := QGapMasks.wt univ (fun _ => 2*e.τ) a
  nonneg a := QGapMasks.wt_nonneg (fun _ => ⟨by linarith [e.τ_lo],e.τ_hi⟩) _ _
  total := by simpa using QGapMasks.wt_sum (univ : Finset ι) (fun _ => 2*e.τ)

def μST : Law (Finset ι) where
  mass a := QGapMasks.mixWt univ e.ρ a
  nonneg := (QGapMasks.mixWt_distribution univ e.ρ_lo e.ρ_hi.le).1
  total := by simpa using (QGapMasks.mixWt_distribution (univ : Finset ι) e.ρ_lo e.ρ_hi.le).2

def ν := product e.μU (product e.μST e.μST)

def W : QGapNoise.Law (Flags ι) where
  p f := ∑ w, (sample e.P e.flags).mass (w,f)
  nn f := sum_nonneg (fun _ _ => (sample e.P e.flags).nonneg _)
  total := by
    rw [sum_comm]
    simpa only [Fintype.sum_prod_type] using (sample e.P e.flags).total

lemma W_pos (f : Flags ι) : 0 < e.W.p f := by
  obtain ⟨w,_,hw⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w, e.P.mass w ≠ 0 by rw [e.P.total]; norm_num)
  apply lt_of_lt_of_le _ (single_le_sum (f := fun w => (sample e.P e.flags).mass (w,f))
    (fun _ _ => (sample e.P e.flags).nonneg _) (mem_univ w))
  apply mul_pos (lt_of_le_of_ne (e.P.nonneg w) hw.symm)
  apply prod_pos
  intro j _
  exact coin_pos (by linarith [e.flags.low w j]) (by linarith [e.flags.high w j]) _

def given (f : Flags ι) : QGapNoise.Law Ω where
  p w := (sample e.P e.flags).mass (w,f) / e.W.p f
  nn w := div_nonneg ((sample e.P e.flags).nonneg _) (e.W_pos _).le
  total := by rw [← sum_div]; exact div_self (e.W_pos f).ne'

lemma bayes (w : Ω) (f : Flags ι) :
    e.W.p f * (e.given f).p w = (sample e.P e.flags).mass (w,f) :=
  mul_div_cancel₀ _ (e.W_pos _).ne'

def initial : QGapNoise.Obs (Raw ι Ω) where
  cell w := univ.filter fun u => u.2 = w.2 ∧ ∀ i ∈ w.2, e.X u.1 i = e.X w.1 i
  mem w := by simp
  same w u h := by
    obtain ⟨_,hu,hx⟩ := mem_filter.mp h
    ext z
    simp only [mem_filter,hu]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun hi => by rw [hx i hi]

def D : QGapNoise.Flagged ι (Flags ι) (Raw ι Ω) where
  W := e.W
  branch f := {
    base := {
      p := fun w => (e.given f).p w.1 * e.μU.mass w.2
      nn := fun w => mul_nonneg ((e.given f).nn _) (e.μU.nonneg _)
      total := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, e.μU.total, mul_one, (e.given f).total]
    }
    initial := e.initial
    X := fun i w => e.X w.1 i
    Y := fun i w => e.Y w.1 i
    γ := e.γ
    lo := e.γ_lo
    hi := e.γ_hi
  }
  γ := e.γ
  same _ := rfl

def μB : Law (ι → Bool) := ⟨e.D.noise.p, e.D.noise.nonneg, e.D.noise.total⟩
def base := product e.P (product e.ν e.μB)
def jointLaw := sample e.base e.t

lemma atom_eq (s : Point ι Ω) :
    e.jointLaw.mass s = e.W.p s.2 * (e.μST.mass (key s).2.1 *
      (e.μST.mass (key s).2.2 * (e.D.branch s.2).P.p (body s))) := by
  rw [e.D.split_weight]
  change e.P.mass s.1.1 *
      ((e.μU.mass (body s).1.2 * (e.μST.mass (key s).2.1 * e.μST.mass (key s).2.2)) *
        e.D.noise.p (body s).2) * pmass (e.flags.prob s.1.1) s.2 =
    e.W.p s.2 * (e.μST.mass (key s).2.1 * (e.μST.mass (key s).2.2 *
      (((e.given s.2).p s.1.1 * e.μU.mass (body s).1.2) * e.D.noise.p (body s).2)))
  have h := e.bayes s.1.1 s.2
  change _ = e.P.mass s.1.1 * pmass (e.flags.prob s.1.1) s.2 at h
  linear_combination -(e.μU.mass (body s).1.2 * e.μST.mass (key s).2.1 *
    e.μST.mass (key s).2.2 * e.D.noise.p (body s).2) * h

/-- Disintegration for arbitrary test functions, in the notation of Q8. -/
theorem disintegrate (g : Point ι Ω → ℝ) :
    E e.jointLaw g =
    e.W.E (fun f => QGapMasks.joint univ e.ρ (fun a b =>
      (e.D.branch f).P.E (fun w => g (reorder.symm ((f,a,b),w))))) := by
  have hu : (univ : Finset ι).powerset = univ := by ext; simp
  rw [E,← Equiv.sum_comp reorder.symm]
  simp only [e.atom_eq, Fintype.sum_prod_type, QGapMasks.joint, QGapMasks.mixed, hu,
    QGapNoise.Law.E, QGapNoise.Law.raw, mul_sum, mul_assoc]
  rfl

/-- The law in Q9 and Q10 additionally samples J conditional on F.
Dropping J gives the original law, including the unseen V noise. -/
theorem noJ (g : Point ι Ω → ℝ) :
    (e.D.P e.draw).E (fun u => g (reorder.symm ((u.1,u.2.2.1,u.2.2.2.1),u.2.2.2.2))) =
      E e.jointLaw g := by
  rw [e.D.noJ e.draw _ (fun _ _ _ _ _ => rfl)]
  exact (e.disintegrate _).symm

end Experiment

#print axioms Experiment.disintegrate
#print axioms Experiment.noJ
end QGap.FlagBridge
