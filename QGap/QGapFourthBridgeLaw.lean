import QGapFourthBridgeView

/-!
# Finite law for the fourth moment argument

Sample the extra mask J conditional on the public flag. S and T are
independent mixture masks. On their complement the noise vector can be
refreshed from a second independent vector by a weight-preserving involution.
-/
open Finset QGapMasks
noncomputable section

namespace QGapNoise
variable {Ω ι α : Type*} [Fintype Ω] [DecidableEq ι] [Fintype ι] [Fintype α]

namespace Law
variable (P : Law Ω)

/-- The finite conditional expectation identity on a partition, tested
against any observable function of the partition. -/
lemma test (Z : Obs Ω) (x h : Ω → ℝ)
    (known : ∀ w u, u ∈ Z.cell w → h w = h u) :
    P.E (fun w => P.μ (Z.cell w) x * h w) = P.E (fun w => x w * h w) := by
  rw [← P.tower Z (fun w => x w * h w)]
  refine P.E_congr fun w _ => ?_
  rw [μ,μ,div_mul_eq_mul_div]
  congr 1
  rw [raw,raw,sum_mul]
  exact sum_congr rfl fun u hu => by rw [known w u hu,mul_assoc]

include P in
lemma exists_point : Nonempty Ω := by
  by_contra! h
  have he := P.total
  simp at he

end Law

namespace Flagged

abbrev Bits (ι : Type*) := ι → Bool
abbrev Sample (ι α Ω : Type*) :=
  α × Finset ι × Finset ι × Finset ι × Model.Space ι Ω

def signs (t : Bits ι) (i : ι) := spin (t i)
def splice (T : Finset ι) (b t : Bits ι) : Bits ι := fun i => if i ∈ T then b i else t i
def update (T : Finset ι) (w : Model.Space ι Ω) (t : Bits ι) : Model.Space ι Ω :=
  (w.1, splice T w.2 t)

omit [Fintype ι] [Fintype Ω] in
@[simp] lemma update_self (T : Finset ι) (w : Model.Space ι Ω) : update T w w.2 = w := by
  unfold update splice
  simp

def shuffle (T : Finset ι) (u : Model.Space ι Ω × Bits ι) :=
  (update T u.1 u.2,splice T u.2 u.1.2)

omit [Fintype ι] [Fintype Ω] in
lemma involution (T : Finset ι) : Function.Involutive (shuffle (Ω := Ω) T) := by
  rintro ⟨⟨w,b⟩,t⟩
  unfold shuffle update splice
  simp +contextual

variable (D : Flagged ι α Ω)

/-- A second product-law noise vector, independent of the whole base sample. -/
def noise : QGapFourth.Law (Bits ι) where
  p t := ∏ i, (1 + D.γ * spin (t i))/2
  nonneg t := by
    obtain ⟨f⟩ := D.W.exists_point
    rw [← D.same f]
    exact prod_nonneg fun i _ => (D.branch f).bit_nn _
  total := by
    let g (b : Bool) := (1 + D.γ * spin b)/2
    have he : ∑ b : Bool, g b = 1 := by simp [g,spin]; ring
    simpa only [Fintype.piFinset_univ,he,prod_const_one] using
      (sum_prod_piFinset (univ : Finset Bool) (fun _ : ι => g))

lemma split_weight (f : α) (w : Model.Space ι Ω) :
    (D.branch f).P.p w = (D.branch f).base.p w.1 * D.noise.p w.2 := by
  simp only [Model.P,Model.bit,noise,D.same]

lemma noise_marginal (f : α) (g : Bits ι → ℝ) :
    (D.branch f).P.E (fun w => g w.2) = D.noise.E g := by
  simp only [Law.E,Law.raw,Fintype.sum_prod_type,D.split_weight,mul_assoc,← mul_sum,
    ← sum_mul,(D.branch f).base.total,one_mul,QGapFourth.Law.E]

lemma has_noise : QGapFourth.Noise D.noise signs D.γ := by
  obtain ⟨f⟩ := D.W.exists_point
  have hx (j : ι) (g : Model.Space ι Ω → ℝ)
      (hg : ∀ w, g (Model.flip j w) = g w) :
      (D.branch f).P.E (fun w => g w * signs w.2 j) =
      D.γ * (D.branch f).P.E g := by
    have h := (D.branch f).fresh j univ g (fun _ _ => mem_univ _) hg
    simpa only [Law.μ,Law.mass,Law.E,signs,(D.branch f).P.total,div_one,D.same] using h
  have one (j : ι) : D.noise.E (fun t => signs t j) = D.γ := by
    have h := hx j (fun _ => 1) (fun _ => rfl)
    rw [(D.branch f).P.E_const,mul_one] at h
    simpa only [one_mul,D.noise_marginal f (fun t => signs t j)] using h
  refine ⟨fun t i => ?_,one,?_⟩
  · unfold signs spin
    split <;> norm_num
  · intro j k hne
    have h := hx k (fun w => signs w.2 j) (fun w => by simp [Model.flip,signs,hne])
    rw [D.noise_marginal f (fun t => signs t j),one] at h
    rw [← D.noise_marginal f,sq]
    exact h

lemma weight_shuffle (f : α) (T : Finset ι) (w : Model.Space ι Ω) (t : Bits ι) :
    (D.branch f).P.p (update T w t) * D.noise.p (splice T t w.2) =
    (D.branch f).P.p w * D.noise.p t := by
  rw [D.split_weight,D.split_weight,mul_assoc,mul_assoc]
  congr 1
  simp only [noise,update,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by unfold splice; split <;> ring

/-- Equality of laws, not merely of first and second moments. -/
theorem refresh (f : α) (T : Finset ι) (g : Model.Space ι Ω → ℝ) :
    (D.branch f).P.E (fun w => D.noise.E (fun t => g (update T w t))) =
    (D.branch f).P.E g := by
  let W (u : Model.Space ι Ω × Bits ι) := (D.branch f).P.p u.1 * D.noise.p u.2
  have he : ∑ u, W u * g (update T u.1 u.2) = ∑ u, W u * g u.1 := by
    refine sum_bij (fun u _ => shuffle T u) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · exact fun _ _ _ _ h => (involution T).injective h
    · exact fun u _ => ⟨shuffle T u,mem_univ _,involution T u⟩
    · intro u _
      simp only [W,shuffle,D.weight_shuffle]
  simp only [Fintype.sum_prod_type (α₁ := Model.Space ι Ω) (α₂ := Bits ι)] at he
  simp only [W,mul_assoc,← mul_sum,← sum_mul,D.noise.total,one_mul] at he
  exact he

omit [Fintype ι] in
lemma ev_congr {s : Finset ι} {p : ι → ℝ} {F G : Finset ι → ℝ} (h : ∀ b, F b = G b) :
    ev s p F = ev s p G := congrArg (ev s p) (funext h)

omit [Fintype ι] in
theorem mixed_fixed {ρ : ℝ} (hr : 0 < ρ) (s : Finset ι) (k : ℝ) :
    joint s ρ (fun _ _ => k) = k := by
  unfold joint
  simp only [Masks.mixed_const hr]

/-- A sample is written (f,J,S,T,w). Both unobserved and observed
noise bits are present in w, but the matching rule only uses T. -/
def atom (u : Sample ι α Ω) : QGapFourth.Data ι (α × Finset Ω) :=
  D.data u.1 u.2.2.1 u.2.2.2.1 u.2.1 u.2.2.2.2

def rawP (ρ : ℝ) (z : α → ι → ℝ) (u : Sample ι α Ω) :=
  D.W.p u.1 * (wt univ (z u.1) u.2.1 *
    (mixWt univ ρ u.2.2.1 * (mixWt univ ρ u.2.2.2.1 *
      (D.branch u.1).P.p u.2.2.2.2)))

lemma expand (ρ : ℝ) (z : α → ι → ℝ) (g : Sample ι α Ω → ℝ) :
    ∑ u, D.rawP ρ z u * g u =
    D.W.E (fun f => ev univ (z f) (fun J => joint univ ρ (fun S T =>
      (D.branch f).P.E (fun w => g (f,J,S,T,w))))) := by
  have hu : (univ : Finset ι).powerset = univ := by ext; simp
  simp only [rawP,Fintype.sum_prod_type,Law.E,Law.raw,ev,joint,mixed,hu,mul_sum,mul_assoc]

structure Draw (ι α : Type*) where
  ρ : ℝ
  hr : 0 < ρ
  small : 2*ρ < 1
  z : α → ι → ℝ
  valid : ∀ f, Valid (z f)

variable (p : Draw ι α)

def P : QGapFourth.Law (Sample ι α Ω) where
  p := D.rawP p.ρ p.z
  nonneg u := by
    have hn := (mixWt_distribution (univ : Finset ι) p.hr p.small.le).1
    exact mul_nonneg (D.W.nn _) (mul_nonneg (wt_nonneg (p.valid _) _ _)
      (mul_nonneg (hn _) (mul_nonneg (hn _) ((D.branch _).P.nn _))))
  total := by
    have he := D.expand p.ρ p.z (fun _ => 1)
    simpa only [mul_one,Law.E_const,mixed_fixed p.hr,ev_const] using he

lemma P_E (g : Sample ι α Ω → ℝ) :
    (D.P p).E g =
    D.W.E (fun f => ev univ (p.z f) (fun J => joint univ p.ρ (fun S T =>
      (D.branch f).P.E (fun w => g (f,J,S,T,w))))) := D.expand p.ρ p.z g

lemma noJ (g : Sample ι α Ω → ℝ)
    (hg : ∀ f J S T w, g (f,J,S,T,w) = g (f,∅,S,T,w)) :
    (D.P p).E g = D.W.E (fun f => joint univ p.ρ (fun S T =>
      (D.branch f).P.E (fun w => g (f,∅,S,T,w)))) := by
  rw [D.P_E]
  exact D.W.E_congr fun f _ => by simp only [hg,ev_const]

lemma valid {δ₀ K : ℝ} {R : QGapFourth.Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R) (u : Sample ι α Ω) : (D.atom u).Valid R K := by
  have h' := h.valid u.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
  exact ⟨h'.unread,h'.unpinned,h'.signs,h'.cap⟩

lemma penalty {δ₀ K : ℝ} {R : QGapFourth.Rule ι (α × Finset Ω)}
    (h : D.Match p.ρ δ₀ K R) :
    (D.P p).E (fun u => (D.atom u).penalty R) ≤ δ₀ := by
  rw [D.noJ p _ (fun _ _ _ _ _ => rfl)]
  exact h.penalty

end Flagged
end QGapNoise

#print axioms QGapNoise.Flagged.noJ
#print axioms QGapNoise.Flagged.valid
#print axioms QGapNoise.Flagged.penalty
