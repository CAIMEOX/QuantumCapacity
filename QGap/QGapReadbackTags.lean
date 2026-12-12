import QGapReadback

/-!
# Q11 to Q12. The price identity and the numerical label bound

The finite joint probability space, two flag families and matching rule
are those of QGap.Resampling.q11. The record, rule and distribution are
unchanged when QGap.Readback.q12 is invoked.
-/

noncomputable section
namespace QGap.Readback.Tags
open QGap.Resampling Finset Real
variable {Ω Z I V G J K T B : Type}

def meanFlag (u : ℚ) : ℝ := 1/2 + (1/16) * (u : ℝ)
def meanRate (v : ℚ) : ℝ := 1/3 + meanFlag v / 3
def c : ℝ := (1/16)^2 * (1/3) / 2
def price (u v : ℚ) : ℝ :=
  1/4 + (1/16)*(1/2)*(u : ℝ) + (1/16)*(1/3)*(v : ℝ)/2 +
    c*((u : ℝ)^2 + (v : ℝ)^2)

lemma c_pos : 0 < c := by norm_num [c]

def column (v : ℚ) : ℝ := (1/16)*(1/3)*(v : ℝ)/2 + c*(v : ℝ)^2

lemma price_one (u v w : ℚ) :
    meanFlag u * meanRate w + c*((u : ℝ) - (w : ℝ))^2 =
      price u v + (column w - column v) := by
  unfold price meanRate meanFlag column c
  ring

/-- (30). This pointwise statement needs no probabilistic independence. -/
theorem price_identity [Fintype B] (p : Equiv.Perm B) (u v : B → ℚ) :
    (∑ i, meanFlag (u i) * meanRate (v (p i))) +
      c * (∑ i, ((u i : ℝ) - (v (p i) : ℝ))^2) =
    ∑ i, price (u i) (v i) := by
  have h := Fintype.sum_congr _ _ fun i => price_one (u i) (v i) (v (p i))
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib,
      Equiv.sum_comp p (fun i => column (v i)), sub_self, add_zero] at h
  exact h

/-- A numerical mismatch costs at least the square of the gap, including
when both values encode the same semantic table. -/
lemma tag_charge [Fintype V] [Fintype G] (p : Equiv.Perm (V × G)) (u v : V × G → ℚ)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hsep : ∀ i j, u i ≠ v j → Δ ≤ |(u i : ℝ) - (v j : ℝ)|) :
    c * Δ^2 * mismatches p u v ≤
      (∑ i, price (u i) (v i)) - ∑ i, meanFlag (u i) * meanRate (v (p i)) := by
  rw [← price_identity p u v, add_sub_cancel_left, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c_pos.le
  rw [mismatches, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases h : u i = v (p i)
  · rw [bad_true h, mul_zero]
    exact sq_nonneg _
  · rw [bad_false h, mul_one, sq_le_sq, abs_of_pos hΔ]
    exact hsep i (p i) h

/-- Scalar inputs (6), (14), (28). Cmax is n(Hk+a), Hextra is the Bob
entropy increment, s is τ h_t and g is γ². Rate sums are unnormalized.
The public weighted reward still uses the observed flags. -/
structure ScoreInputs (N meanR totalPrice observedR reward : ℝ)
    (Cmax Hextra s θ g β L R₄ e₄ : ℝ) : Prop where
  s_pos : 0 < s
  B_pos : 0 < β*g
  entropyCap : Hextra ≤ Cmax
  high : Cmax - θ*s*(β*g)*N ≤ Hextra + s * (L - g * (meanR + β*totalPrice))
  predictor : L ≤ g*observedR + β*g*reward + N*(R₄ + β*g*e₄)

def tagError (θ B R₄ e₄ e₅ Δ : ℝ) :=
  2*(θ + R₄/B + e₄ + e₅) / ((1/16)^2 * (1/3) * Δ^2)

lemma scalar_bound {N meanR totalPrice observedR reward Cmax Hextra s θ g β L R₄ e₄ : ℝ}
    (H : ScoreInputs N meanR totalPrice observedR reward Cmax Hextra s θ g β L R₄ e₄)
    (hr : observedR = meanR)
    {D corrected e₅ Δ : ℝ} (hΔ : 0 < Δ)
    (hcorrected : |reward - corrected| ≤ e₅ * N)
    (hcharge : c * Δ^2 * D ≤ totalPrice - corrected) :
    D ≤ N * tagError θ (β*g) R₄ e₄ e₅ Δ := by
  have hhigh : g * (meanR + β*totalPrice) ≤ L + θ*(β*g)*N := by
    apply le_of_mul_le_mul_left _ H.s_pos
    linarith only [H.high, H.entropyCap]
  have hcorrect := mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp hcorrected).1 H.B_pos.le
  have hgap : c * Δ^2 * D ≤ N * (θ + R₄/(β*g) + e₄ + e₅) := by
    apply hcharge.trans
    apply le_of_mul_le_mul_left _ H.B_pos
    rw [mul_left_comm (β*g) N, mul_add (β*g), mul_add (β*g), mul_add (β*g),
      mul_div_cancel₀ _ H.B_pos.ne']
    have hpred := H.predictor
    rw [hr] at hpred
    linarith only [hhigh, hpred, hcorrect]
  unfold tagError
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  unfold c at hgap
  linarith only [hgap]


section Tags
variable [Fintype Ω] [Fintype V] [Fintype G]

def rateTotal (P : Law Ω) (v : Ω → V × G → ℚ) :=
  E P fun w => ∑ i, meanRate (v w i)

def cost (P : Law Ω) (u v : Ω → V × G → ℚ) :=
  E P fun w => ∑ i, price (u w i) (v w i)

def reward (P : Law Ω) (p : Ω → Equiv.Perm (V × G)) (A R : Ω → V × G → ℝ) :=
  E P fun w => ∑ i, A w i * R w (p w i)

def corrected (P : Law Ω) (p : Ω → Equiv.Perm (V × G)) (u v : Ω → V × G → ℚ) :=
  E P fun w => ∑ i, meanFlag (u w i) * meanRate (v w (p w i))

def Inputs (P : Law Ω) (p : Ω → Equiv.Perm (V × G)) (u v : Ω → V × G → ℚ)
    (A R : Ω → V × G → ℝ) (Cmax Hextra s θ g β L R₄ e₄ : ℝ) : Prop :=
  ScoreInputs (Fintype.card (V × G)) (rateTotal P v) (cost P u v)
    (E P fun w => ∑ i, R w i) (reward P p A R) Cmax Hextra s θ g β L R₄ e₄

/-- Equations (29) and (30) imply (31) under the earlier score estimates. -/
theorem tag_from_bias (P : Law Ω) (p : Ω → Equiv.Perm (V × G))
    (u v : Ω → V × G → ℚ) (A R : Ω → V × G → ℝ)
    {Cmax Hextra s θ g β L R₄ e₄ e₅ Δ : ℝ}
    (H : Inputs P p u v A R Cmax Hextra s θ g β L R₄ e₄)
    (hr : E P (fun w => ∑ i, R w i) = rateTotal P v)
    (hΔ : 0 < Δ)
    (hsep : ∀ w i j, u w i ≠ v w j → Δ ≤ |(u w i : ℝ) - (v w j : ℝ)|)
    (h29 : |reward P p A R - corrected P p u v| ≤ e₅ * Fintype.card (V × G)) :
    E P (fun w => mismatches (p w) (u w) (v w)) ≤
      Fintype.card (V × G) * tagError θ (β*g) R₄ e₄ e₅ Δ := by
  apply scalar_bound H hr hΔ h29
  have h := E_mono P (fun w => tag_charge (p w) (u w) (v w) hΔ (hsep w))
  rw [E_mul, E_sub] at h
  exact h

end Tags

lemma bitH_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ bitH x := by
  have h₀ : 0 ≤ 1-x := sub_nonneg.mpr hx'
  have h₁ : 1-x ≤ 1 := sub_le_self _ hx
  exact div_nonneg (neg_nonneg.mpr (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx hx'))
    (mul_nonpos_of_nonneg_of_nonpos h₀ (log_nonpos h₀ h₁)))) ln2.le

/-- The paper's e5 is larger than the verified resampling cost. -/
def e5 (η : ℝ) := 4 * (2 * (η + bitH η) + bitH (3*η))

lemma e5_leeway {η : ℝ} (hη : 0 < η) (hη' : 3*η ≤ 1/2) :
    2*η + bitH η + bitH (3*η) ≤ e5 η := by
  have h₀ := bitH_nonneg hη.le (by linarith)
  have h₁ := bitH_nonneg (show 0 ≤ 3*η by linarith) (by linarith)
  unfold e5
  linarith only [h₀, h₁, hη]

section ActualFlags
variable [Fintype Ω] [Fintype V] [Fintype G] [LinearOrder (V × G)]

def Aflag (s : Ω × Flags (V × G)) (i : V × G) : ℝ := flag (s.2 (false,i))
def Rrate (s : Ω × Flags (V × G)) (i : V × G) : ℝ := rate (s.2 (true,i))

def matching (z : Ω → Z) (m : Z × Flags (V × G) → Match (V × G))
    (s : Ω × Flags (V × G)) : Equiv.Perm (V × G) :=
  (m (record z s)).perm

abbrev liftTags (u : Ω → V × G → ℚ) (s : Ω × Flags (V × G)) := u s.1

lemma rate_total (P : Law Ω) (t : Params Ω (V × G)) (v : Ω → V × G → ℚ)
    (hR : ∀ w j, t.prob w (true,j) = meanFlag (v w j)) :
    E (sample P t) (fun w => ∑ i, Rrate w i) = rateTotal (sample P t) (liftTags v) := by
  let B := refresh P (fun _ => ()) t true
  have he (i : V × G) :
      E (sample P t) (fun w => Rrate w i) =
        E (sample P t) (fun w => meanRate (v w.1 i)) := by
    rw [B.stationary i]
    apply E_congr
    intro w
    simp only [B, refresh, Rrate, Function.update_self, avg_rate, hR, meanRate]
  rw [E_sum _ (fun i w => Rrate w i), rateTotal,
    E_sum _ (fun i w => meanRate (liftTags v w i))]
  exact Fintype.sum_congr _ _ he

variable [Fintype Z] [DecidableEq Z]

/-- Derive (31) directly by applying the resampling theorem to the same
matching and the same two conditionally independent flag families. -/
theorem tags_actual (P : Law Ω) (z : Ω → Z) (t : Params Ω (V × G))
    (m : Z × Flags (V × G) → Match (V × G))
    (x y : Ω → V × G → Bool) (u v : Ω → V × G → ℚ)
    (hA : ∀ w i, t.prob w (false,i) = meanFlag (u w i))
    (hR : ∀ w j, t.prob w (true,j) = meanFlag (v w j))
    {η Cmax Hextra s θ g β L R₄ e₄ Δ : ℝ}
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2)
    (hx : (1 - η) * Fintype.card (V × G) ≤
      condH (sample P t) (record z) (fun w => x w.1))
    (he : E (sample P t) (fun w => mistakes (m (record z w)) (x w.1) (y w.1))
      ≤ η * Fintype.card (V × G))
    (H : Inputs (sample P t) (matching z m) (liftTags u) (liftTags v)
      Aflag Rrate Cmax Hextra s θ g β L R₄ e₄)
    (hΔ : 0 < Δ)
    (hsep : ∀ w i j, u w i ≠ v w j → Δ ≤ |(u w i : ℝ) - (v w j : ℝ)|) :
    E (sample P t) (fun w => mismatches (matching z m w) (u w.1) (v w.1)) ≤
      Fintype.card (V × G) * tagError θ (β*g) R₄ e₄ (e5 η) Δ := by
  have h := q11 P z t m x y hη hη' hx he
  apply tag_from_bias _ _ _ _ _ _ H (rate_total P t v hR) hΔ (fun w => hsep w.1)
  apply le_trans _ (mul_le_mul_of_nonneg_right (e5_leeway hη hη') (Nat.cast_nonneg _))
  simpa only [reward, corrected, matching, liftTags, Aflag, Rrate, meanRate, hA, hR] using h


variable [Nonempty V] [DecidableEq V] [Fintype T] [Fintype I]

omit [Nonempty V] [DecidableEq V] in
lemma base_pos (P : Law Ω) (t : Params Ω (V × G)) (w : Ω × Flags (V × G))
    (hw : 0 < (sample P t).mass w) : 0 < P.mass w.1 := by
  rcases (P.nonneg w.1).eq_or_lt with h | h
  · simp [sample, ← h] at hw
  · exact h

/-- From the input conditions of the resampling argument, (14), (28),
and root entropy (32), obtain (33) for one action chosen from a positive
mass record. The order on V × G only numbers the positions in q11. -/
theorem q11_q12 [Fintype K] [DecidableEq K] [Nontrivial K]
    (P : Law Ω) (z : Ω → Z) (t : Params Ω (V × G))
    (m : Z × Flags (V × G) → Match (V × G))
    (x y : Ω → V × G → Bool) (u v : Ω → V × G → ℚ)
    (hA : ∀ w i, t.prob w (false,i) = meanFlag (u w i))
    (hR : ∀ w j, t.prob w (true,j) = meanFlag (v w j))
    {η Cmax Hextra s θ g β L R₄ e₄ Δ : ℝ}
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2)
    (hx : (1 - η) * Fintype.card (V × G) ≤
      condH (sample P t) (record z) (fun w => x w.1))
    (he : E (sample P t) (fun w => mistakes (m (record z w)) (x w.1) (y w.1))
      ≤ η * Fintype.card (V × G))
    (H : Inputs (sample P t) (matching z m) (liftTags u) (liftTags v)
      Aflag Rrate Cmax Hextra s θ g β L R₄ e₄)
    (hΔ : 0 < Δ)
    (hsep : ∀ w i j, u w i ≠ v w j → Δ ≤ |(u w i : ℝ) - (v w j : ℝ)|)
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (C : Ω → Word G → V → K × J)
    (hd : ∀ w, 0 < P.mass w → Decodes W (C w) (u w) (v w))
    (hpass : ∀ w, 0 < P.mass w → ∀ a, 0 < μ.mass a → ∀ i, test a (reported W (C w) i))
    {ηK : ℝ} (hηK : 0 ≤ ηK)
    (hH : Fintype.card V * (log (Fintype.card K) / log 2 - ηK) ≤
      condH (sample P t) (record z) (fun w => roots (C w.1))) :
    ∃ π : Action V G, (∃ w, 0 < (sample P t).mass w ∧ π = complete (matching z m w)) ∧
      rejection W test μ π ≤
        Fintype.card G * totalLength W * tagError θ (β*g) R₄ e₄ (e5 η) Δ +
        Fintype.card I * (1 / Fintype.card K + √(log 2 * ηK)) := by
  have htag := tags_actual P z t m x y u v hA hR hη hη' hx he H hΔ hsep
  exact q12 (sample P t) (record z) (fun a => (m a).perm) W test μ
    (fun w => C w.1) (liftTags u) (liftTags v)
    (fun w hw => hd w.1 (base_pos P t w hw))
    (fun w hw => hpass w.1 (base_pos P t w hw)) hηK htag hH

end ActualFlags

#print axioms QGap.Readback.Tags.price_identity
#print axioms QGap.Readback.Tags.tag_from_bias
#print axioms QGap.Readback.Tags.tags_actual
#print axioms QGap.Readback.Tags.q11_q12


section Joint
variable {M : Type} [Fintype M] [DecidableEq M]
  [Fintype Ω] [Fintype V] [Nonempty V] [DecidableEq V] [Fintype G]
  [LinearOrder (V × G)] [Fintype I] [Fintype T]

abbrev Side (U S R : M → Finset B) := Σ a, Readout U S R a

def side (d : Ω → M) (U S R : M → Finset B) (x noisy : Ω → B → Bool) (w : Ω) :
    Side U S R :=
  ⟨d w, fun i => x w i, fun i => x w i, fun i => noisy w i⟩

/-- End-to-end version of the preceding result with concrete readouts.
The hypotheses no longer include (29), (31) or (32). In the side record,
R denotes the third mask T of the paper, and noisy denotes its V string. -/
theorem joint_readback (P : Law Ω) (t : Params Ω (V × G))
    (d : Ω → M) (ν : Law M) (U S R : M → Finset (V × G))
    [DecidableEq (Side U S R)] (x y noisy : Ω → V × G → Bool)
    (m : Side U S R × Flags (V × G) → Match (V × G))
    (u v : Ω → V × G → ℚ)
    (hA : ∀ w i, t.prob w (false,i) = meanFlag (u w i))
    (hR : ∀ w j, t.prob w (true,j) = meanFlag (v w j))
    {η Cmax Hextra s θ g β L R₄ e₄ Δ : ℝ}
    (hη : 0 < η) (hη' : 3 * η ≤ 1/2)
    (hx : (1 - η) * Fintype.card (V × G) ≤
      condH (sample P t) (record (side d U S R x noisy)) (fun w => x w.1))
    (he : E (sample P t) (fun w =>
      mistakes (m (record (side d U S R x noisy) w)) (x w.1) (y w.1))
      ≤ η * Fintype.card (V × G))
    (H : Inputs (sample P t) (matching (side d U S R x noisy) m) (liftTags u) (liftTags v)
      Aflag Rrate Cmax Hextra s θ g β L R₄ e₄)
    (hΔ : 0 < Δ)
    (hsep : ∀ w i j, u w i ≠ v w j → Δ ≤ |(u w i : ℝ) - (v w j : ℝ)|)
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    {k : ℕ} (hk : 0 < k) (C : Ω → Word G → V → (Fin k → Bool) × J)
    (hd : ∀ w, 0 < P.mass w → Decodes W (C w) (u w) (v w))
    (hpass : ∀ w, 0 < P.mass w → ∀ a, 0 < μ.mass a → ∀ i, test a (reported W (C w) i))
    (hi : IndependentMask (sample P t) ν Prod.snd (fun w => d w.1)
      (fun w => roots (C w.1)))
    {τ h ρ : ℝ} (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hU : IncludedAtMost (sample P t) (fun w => d w.1) U (2*τ))
    (hS : IncludedAtMost (sample P t) (fun w => d w.1) S (2*ρ))
    (hT : IncludedAtMost (sample P t) (fun w => d w.1) R (2*ρ))
    (h₀ : Fintype.card V * (k : ℝ) - 2 * τ * h * Fintype.card (V × G) ≤
      condH (sample P t) Prod.snd (fun w => roots (C w.1))) :
    let ηK := (Fintype.card G : ℝ) * (2 * τ * h + 2 * τ + 4 * ρ)
    ∃ π : Action V G,
      (∃ w, 0 < (sample P t).mass w ∧ π = complete (matching (side d U S R x noisy) m w)) ∧
      rejection W test μ π ≤
        Fintype.card G * totalLength W * tagError θ (β*g) R₄ e₄ (e5 η) Δ +
        Fintype.card I * (1 / (2:ℝ)^k + √(log 2 * ηK)) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let z := side d U S R x noisy
  let ηK := (Fintype.card G : ℝ) * (2 * τ * h + 2 * τ + 4 * ρ)
  have hηK : 0 ≤ ηK := by unfold ηK; positivity
  have hu := expected_size hU
  have hs := expected_size hS
  have hr := expected_size hT
  rw [Fintype.card_prod, Nat.cast_mul] at h₀ hu hs hr
  have hH : Fintype.card V * ((k : ℝ) - ηK) ≤
      condH (sample P t) (record z) (fun w => roots (C w.1)) :=
    root_entropy (sample P t) ν Prod.snd (fun w => d w.1) (record z)
      (fun w => roots (C w.1)) hi
      (fun a => (U a).card) (fun a => (S a).card) (fun a => (R a).card)
      (Readout U S R) (fun a => (readout_size U S R a).le)
      (fun u a r => (⟨a,r⟩,u))
      (fun w _ => ⟨⟨fun i => x w.1 i, fun i => x w.1 i, fun i => noisy w.1 i⟩, rfl⟩)
      h₀ hu hs hr
  have hc : (Fintype.card (Fin k → Bool) : ℝ) = 2^k := by simp
  have hk' : log (Fintype.card (Fin k → Bool)) / log 2 = k := by
    rw [hc, log_pow, mul_div_cancel_right₀ _ ln2.ne']
  have hmain := q11_q12 P z t m x y u v hA hR hη hη' hx he H hΔ hsep
    W test μ C hd hpass hηK (by rwa [hk'])
  rw [hc] at hmain
  exact hmain

end Joint
#print axioms QGap.Readback.Tags.joint_readback

end QGap.Readback.Tags

