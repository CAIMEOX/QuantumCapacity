import QGapDesign

/-!
# Physical dilation of the finite measurement, Q15 and Q16

The labels in the two output systems are correlated. The comparison
weights in the design are only factors of the measured probabilities.
We compute both reduced states from the same dilation, with arbitrary
coherences in the measured input. The reference calculation includes
arbitrarily many parallel uses. The retained-output calculation takes
the single-use input with maximally mixed K from Q16.
-/

noncomputable section
open Finset Complex QGapProjection
open scoped ComplexConjugate

namespace QGapDesign

section Dilation

variable {O C Y : Type*}

def amp (w : O → ℝ) (L : ℝ) (o : O) : ℂ := Real.sqrt (w o * L)

variable {w : O → ℝ} {L : ℝ} {W : O → Y → C → ℂ}

lemma amp_square (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (o : O) :
    amp w L o * conj (amp w L o) = (w o : ℂ) * L := by
  rw [amp, conj_ofReal, ← ofReal_mul, ← pow_two, Real.sq_sqrt (mul_nonneg (hw o) hL),
    ofReal_mul]

variable [DecidableEq O]

/-- b,y belong to Bob. The other copy o belongs to the environment. -/
def dilation (w : O → ℝ) (W : O → Y → C → ℂ) (L : ℝ)
    (b : O) (y : Y) (o : O) (x : C) :=
  if b = o then amp w L b * W b y x else 0

lemma algebraic_dilation [Fintype O] (L : ℕ)
    (h : ∀ o i x, IsAlgebraic ℚ (W o i x)) (b : O) (y : Y) (o : O) (x : C) :
    IsAlgebraic ℚ (dilation weight W L b y o x) := by
  unfold dilation
  split_ifs
  · refine IsAlgebraic.mul ?_ (h _ _ _)
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    have hs := amp_square (w := weight) (fun _ : O => by unfold weight; positivity)
      (L := L) (by positivity) b
    have hc : conj (amp weight (L : ℝ) b) = amp weight (L : ℝ) b := conj_ofReal _
    rw [hc] at hs
    rw [pow_two, hs, weight, ofReal_inv, ofReal_natCast, ofReal_natCast]
    exact (isAlgebraic_natCast _).inv.mul (isAlgebraic_natCast _)
  · exact isAlgebraic_zero

theorem isometry [Fintype O] [Fintype Y] [DecidableEq C]
    (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : First w W L) (x x' : C) :
    (∑ b, ∑ y, ∑ o, conj (dilation w W L b y o x) * dilation w W L b y o x') =
      if x = x' then 1 else 0 := by
  rw [← hf x x']
  simp only [P, mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
  rw [sum_eq_single b]
  · simp only [dilation, ite_true, map_mul]
    calc
      _ = (amp w L b * conj (amp w L b)) * (conj (W b y x) * W b y x') := by ring
      _ = _ := by rw [amp_square hw hL, mul_assoc]
  · intro c _ hc
    simp [dilation, Ne.symm hc]
  · simp

variable {I : Type*} [Fintype I]

def copies (w : O → ℝ) (W : O → Y → C → ℂ) (L : ℝ)
    (b : I → O) (y : I → Y) (o : I → O) (x : I → C) :=
  ∏ i, dilation w W L (b i) (y i) (o i) (x i)

def amps (w : O → ℝ) (L : ℝ) (b : I → O) := ∏ i, amp w L (b i)

omit [DecidableEq O] in
lemma amps_square (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (b : I → O) :
    amps w L b * conj (amps w L b) = (weights w b : ℂ) * (L : ℂ) ^ Fintype.card I := by
  simp only [amps, map_prod, ← prod_mul_distrib, amp_square hw hL]
  rw [prod_mul_distrib, prod_const, card_univ, weights, ofReal_prod]

variable [DecidableEq I]

omit [DecidableEq I] in
lemma copies_factor (b : I → O) (y : I → Y) (o : I → O) (x : I → C) :
    copies w W L b y o x = if b = o then
      amps w L b * QGapProjection.rows W b y x else 0 := by
  simp [copies, dilation, prod_ite_zero, prod_mul_distrib, funext_iff, amps,
    QGapProjection.rows]

theorem copies_isometry [Fintype O] [Fintype Y] [DecidableEq C]
    (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L) (hf : First w W L) (x x' : I → C) :
    (∑ b, ∑ y, ∑ o, conj (copies w W L b y o x) * copies w W L b y o x') =
      if x = x' then 1 else 0 := by
  have he := congrArg (fun f : I → ℂ => ∏ i, f i)
    (funext (fun i => isometry hw hL hf (x i) (x' i)))
  simpa only [Fintype.prod_sum, copies, map_prod, prod_mul_distrib, prod_boole, mem_univ,
    forall_true_left, funext_iff] using he

#print axioms copies_isometry

end Dilation

section Environment

variable {O C Y R T I : Type*} [Fintype O] [DecidableEq O]
    [Fintype Y] [Fintype C] [Fintype T] [Fintype I] [DecidableEq I]

/-- Trace out both of Bob's measured outputs, summing both input indices
independently. No spectral or normalization conditions are needed here. -/
def environment (w : O → ℝ) (W : O → Y → C → ℂ) (L : ℝ)
    (u : R → (I → C) → T → ℂ) (o o' : I → O) (i j : R) :=
  ∑ b, ∑ r, ∑ x, ∑ y, copies w W L b r o x * entry u i j x y *
      conj (copies w W L b r o' y)

variable {w : O → ℝ} {W : O → Y → C → ℂ} {L : ℝ}

theorem environment_block (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L)
    (u : R → (I → C) → T → ℂ) (o o' : I → O) (i j : R) :
    environment w W L u o o' i j =
      if o = o' then (weights w o : ℂ) * outputR L W u o i j else 0 := by
  unfold environment
  rw [sum_eq_single o]
  · by_cases he : o = o'
    · subst o'
      simp only [copies_factor, ite_true, outputR, mul_sum, map_mul]
      refine sum_congr rfl fun r _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      calc
        _ = (amps w L o * conj (amps w L o)) *
              (QGapProjection.rows W o r x * entry u i j x y *
                conj (QGapProjection.rows W o r y)) := by ring
        _ = _ := by rw [amps_square hw hL, mul_assoc]
    · simp [copies_factor, he]
  · intro b _ hb
    simp [copies_factor, hb]
  · simp

#print axioms environment_block

end Environment

section Retained

variable {O Y R H K T : Type*} [Fintype O] [DecidableEq O] [Fintype H]
    [Fintype K] [DecidableEq K] [Fintype T]

/-- Trace out the environment's label, retaining both quantum output
indices. The input here is the Q16 product with the maximally mixed K. -/
def retained (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (u : R → H → T → ℂ) (b b' : O) (i j : R) (y z : Y) :=
  ∑ o, ∑ x : H × K, ∑ x' : H × K, dilation w W L b y o x *
    mixed (inputB u i j) (x,x') * conj (dilation w W L b' z o x')

variable {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}

theorem retained_block (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L)
    (u : R → H → T → ℂ) (b b' : O) (i j : R) (y z : Y) :
    retained w W L u b b' i j y z =
      if b = b' then (w b : ℂ) * outputB L W u b i j y z else 0 := by
  unfold retained
  rw [sum_eq_single b]
  · by_cases he : b = b'
    · subst b'
      conv_rhs => rw [outputB, Fintype.sum_prod_type]
      simp only [dilation, ite_true, kept, mul_sum, map_mul]
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
      calc
        _ = (amp w L b * conj (amp w L b)) *
              (W b y x * mixed (inputB u i j) (x,x') * conj (W b z x')) := by ring
        _ = _ := by rw [amp_square hw hL]; ring
    · simp [dilation, he, Ne.symm he]
  · intro o _ ho
    simp [dilation, Ne.symm ho]
  · simp

#print axioms retained_block

end Retained

section Probabilities

variable {O X Z R : Type*} [Fintype O] [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype R]

/-- Traces of the true, subnormalized classical blocks. -/
def law (G : O → Z → Z → ℂ) (o : O) := ∑ i, (G o i i).re

def scaled (w : O → ℝ) (s : O → X → ℝ) (o : O) (x : X) := w o * s o x

/-- Entropy conditional on the measured label. A zero-probability block
has coefficient zero, regardless of the formal normalization there. -/
def conditional (μ : O → ℝ) (t : O → X → ℝ) :=
  ∑ o, μ o * entropy (fun x => t o x / μ o)

variable {w : O → ℝ} {s : O → X → ℝ} {U : O → Z → X → ℂ}
    {F G : O → Z → Z → ℂ} {π : Z → R} {p : R → ℝ}

omit [Fintype O] in
lemma physical_blocks (hw : ∀ o, 0 ≤ w o) (hb : Blocks F s U)
    (hg : ∀ o i j, G o i j = (w o : ℂ) * F o i j) :
    Blocks G (scaled w s) U := by
  refine ⟨fun o x => mul_nonneg (hw o) (hb.nonneg o x), hb.orth, ?_⟩
  intro o i j
  simp only [hg, hb.decomp, scaled, ofReal_mul, mul_sum, mul_assoc]

omit [Fintype O] in
lemma law_eq (hb : Blocks G s U) (o : O) : law G o = ∑ x, s o x := by
  simp only [law, hb.diagonal]
  rw [sum_comm]
  simp only [← mul_sum, hb.unit, mul_one]

theorem law_normalized (hw : ∀ o, 0 ≤ w o) (hb : Blocks F s U)
    (hg : ∀ o i j, G o i j = (w o : ℂ) * F o i j)
    (hm : Marginal w F π p) (hp : ∑ i, p i = 1) :
    (∀ o, 0 ≤ law G o) ∧ (∑ o, law G o) = 1 ∧
      conditional (law G) (scaled w s) = condEntropy w s := by
  have hh := physical_blocks hw hb hg
  have he (o : O) : law G o = w o * ∑ x, s o x := by
    simp only [law_eq hh, scaled, mul_sum]
  refine ⟨fun o => ?_, ?_, ?_⟩
  · rw [law_eq hh]
    exact sum_nonneg fun x _ => hh.nonneg o x
  · have ht := (hb.forget w (fun _ _ => 1)).symm
    simpa only [he, mul_one, hb.total hm hp] using ht
  · simp only [conditional, scaled, he, condEntropy]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : w o = 0
    · simp [ho]
    · simp only [mul_div_mul_left _ _ ho]

#print axioms law_normalized

end Probabilities

section Bounds

local instance outcomeDecidableEq (A B : Type*) [Fintype A] [DecidableEq A] [DecidableEq B] :
    DecidableEq (Outcome A B) := inferInstance

variable {C Y J R T I H K : Type*} [Fintype C] [DecidableEq C]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype R] [DecidableEq R] [Fintype T] [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Nonempty K]

/-- Equation (38) for the actual environmental marginal. The design is
fixed once, before the number of uses, the reference, and the input. -/
theorem physical_q15 (e : C ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    {u : R → (I → C) → T → ℂ} {p : R → ℝ} (h : Spectrum u p)
    {d z : ℝ} (hd : 0 < d) (hr : (Fintype.card R : ℝ) ≤ d ^ Fintype.card I)
    (hz : 0 < z) (hz' : z < 1) :
    let G := fun o => environment weight (rows e) (Fintype.card J) u o o
    ∃ (s : (I → Outcome C J) → R → ℝ) (U : (I → Outcome C J) → R → R → ℂ),
      Blocks G s U ∧ (∀ o, 0 ≤ law G o) ∧ (∑ o, law G o) = 1 ∧
      entropy p - conditional (law G) s ≤ (Fintype.card I : ℝ) *
        (z * Real.log d + Real.log (1 + (Fintype.card J : ℝ) ^ (1-z) *
          (Fintype.card Y : ℝ) ^ (-z))) := by
  intro G
  have hw : ∀ o : Outcome C J, 0 ≤ weight o := fun _ => by unfold weight; positivity
  have hw' (o : I → Outcome C J) : 0 ≤ weights weight o := prod_nonneg fun _ _ => hw _
  have hJ : (0 : ℝ) ≤ Fintype.card J := by positivity
  have hD : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have hM : (Fintype.card C : ℝ) = (Fintype.card Y : ℝ) * Fintype.card J := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  obtain ⟨s,U,hb⟩ := exists_outputR _ hJ (rows e) u
  have hg (o : I → Outcome C J) (i j : R) :
      G o i j = (weights weight o : ℂ) * outputR (Fintype.card J) (rows e) u o i j := by
    simp only [G, environment_block hw hJ, ite_true]
  obtain ⟨hn,ht,he⟩ := law_normalized hw' hb hg ((first e).marginalR h) h.total
  refine ⟨_,U,physical_blocks hw' hb hg,hn,ht,?_⟩
  rw [he]
  exact q15_entropy h hw (weight_total _) (first e) (second e hL)
    hD (by exact_mod_cast hL) hM hd hr hz hz' hb

/-- The single-letter Q16 estimate with the same instrument. -/
theorem physical_q16 (e : H × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    {u : R → H → T → ℂ} {p : R → ℝ} (h : Spectrum u p) :
    let G := fun o (x y : R × Y) =>
      retained weight (rows e) (Fintype.card J) u o o x.1 y.1 x.2 y.2
    ∃ (s : Outcome (H × K) J → R × Y → ℝ)
      (U : Outcome (H × K) J → R × Y → R × Y → ℂ),
      Blocks G s U ∧ (∀ o, 0 ≤ law G o) ∧ (∑ o, law G o) = 1 ∧
      entropy p + Real.log (Fintype.card Y) - conditional (law G) s ≤
        Real.log (1 + (Fintype.card H : ℝ)^2 / Fintype.card J) := by
  intro G
  have hw : ∀ o : Outcome (H × K) J, 0 ≤ weight o := fun _ => by unfold weight; positivity
  have hJ : (0 : ℝ) ≤ Fintype.card J := by positivity
  have hD : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have hM : (Fintype.card H : ℝ) * Fintype.card K =
      (Fintype.card Y : ℝ) * Fintype.card J := by
    have he := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod] at he
    exact_mod_cast he
  obtain ⟨s,U,hb⟩ := exists_outputB _ hJ (rows e) u
  have hg (o : Outcome (H × K) J) (x y : R × Y) :
      G o x y = (weight o : ℂ) * blockB (Fintype.card J) (rows e) u o x y := by
    simp only [G, retained_block hw hJ, ite_true, blockB]
  obtain ⟨hn,ht,he⟩ := law_normalized hw hb hg ((first e).marginalB h) h.total
  refine ⟨_,U,physical_blocks hw hb hg,hn,ht,?_⟩
  rw [he]
  exact q16_entropy h hw (weight_total _) (first e) (second e hL)
    hD (by exact_mod_cast hL) hM hb

#print axioms physical_q15
#print axioms physical_q16
#print axioms algebraic_dilation

end Bounds
end QGapDesign

