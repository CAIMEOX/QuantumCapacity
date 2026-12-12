import QGapDesignPhysical

/-!
# Q16 on all tensor powers, without a mixture argument

The input on H^I and the reference can be arbitrary. Only K^I is
independent and maximally mixed. Trace it into the local kernel before
applying the same covariance identity as for Q15. Keeping Y exchanges
the two coefficients, and averaging K divides the new swap coefficient
by |K|. No assumption on the reference dimension, independence between
letters, or classicality of the reference enters this estimate.
-/

noncomputable section
open Finset Complex QGapProjection
open scoped ComplexConjugate

namespace QGapRetain

section Kernel

variable {H K A : Type*} [Fintype K]

/-- Effective kernel on H, after inserting the normalized identity on K. -/
def averaged (F : A → (H × K) × (H × K) → ℂ) (o : A) (x : H × H) :=
  (Fintype.card K : ℂ)⁻¹ * ∑ t, F o ((x.1,t),(x.2,t))

variable [Fintype A] {w : A → ℝ} {F : A → (H × K) × (H × K) → ℂ}

lemma averaged_covariance (x y : H × H) :
    covariance w (averaged F) x y = (Fintype.card K : ℂ)⁻¹ ^ 2 *
      ∑ t : K, ∑ u : K, covariance w F ((x.1,t),(x.2,t)) ((y.1,u),(y.2,u)) := by
  simp only [covariance, averaged, map_mul, map_sum, map_inv₀, map_natCast,
    mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq H] [DecidableEq K] [Nonempty K]

lemma averaged_design {c d : ℝ} (h : design w F c d) :
    design w (averaged F) c (d / Fintype.card K) := by
  intro x y
  rw [averaged_covariance]
  unfold design at h
  have hh (t u : K) :
      covariance w F ((x.1,t),(x.2,t)) ((y.1,u),(y.2,u)) =
        (if x = y then (if t = u then (d : ℂ) else 0) else 0) +
        (if x.1 = x.2 ∧ y.1 = y.2 then (c : ℂ) else 0) := by
    rw [h]
    simp [Prod.ext_iff, and_left_comm, and_comm, ite_and]
  have hk : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [hh]
  by_cases he : x = y
  · simp only [ite_eq_left he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, nsmul_eq_mul, ofReal_div, ofReal_natCast]
    field_simp
  · simp only [ite_eq_right he, zero_add, sum_const, card_univ, nsmul_eq_mul]
    field_simp

end Kernel

section Parallel

variable {I O Y H K R T : Type*} [Fintype I]
    {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}

/-- The tensor product with H and K strings grouped separately. -/
def parallel (W : O → Y → H × K → ℂ) (o : I → O) (r : I → Y)
    (x : (I → H) × (I → K)) := rows W o r (fun i => (x.1 i,x.2 i))

def labels (o : I → O) (r s : I → Y) : I → O × Y × Y :=
  fun i => (o i,r i,s i)

variable [DecidableEq I] [Fintype Y]

lemma parallel_P (o : I → O) (x y : (I → H) × (I → K)) :
    P (L ^ Fintype.card I) (parallel W) o x y =
      ∏ i, P L W (o i) (x.1 i,x.2 i) (y.1 i,y.2 i) := by
  simp only [P, parallel, rows, prod_mul_distrib, ofReal_pow, map_prod, prod_const,
    card_univ, Fintype.prod_sum]

variable [Fintype O]

lemma parallel_first [DecidableEq H] [DecidableEq K] (hf : First w W L) :
    First (weights (I := I) w) (parallel W) (L ^ Fintype.card I) := by
  intro x y
  simp only [parallel_P, weights, ofReal_prod, ← prod_mul_distrib]
  have h := Fintype.prod_sum (fun i o =>
    (w o : ℂ) * P L W o (x.1 i,x.2 i) (y.1 i,y.2 i))
  rw [← h]
  unfold First at hf
  simp [hf, prod_boole, Prod.ext_iff, funext_iff, forall_and]

variable [Fintype K]

omit [Fintype O] [Fintype Y] in
lemma tensor_average (o : I → O) (r s : I → Y) (x : Pair I H) :
    tensor (averaged (kept L W)) (labels o r s) x =
      (Fintype.card (I → K) : ℂ)⁻¹ *
        ∑ t : I → K, kept (L ^ Fintype.card I) (parallel W) (o,r,s)
          ((x.1,t),(x.2,t)) := by
  simp only [tensor, averaged, prod_mul_distrib, prod_const, card_univ,
    Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow, inv_pow, kept, labels,
    parallel, rows, ofReal_pow, map_prod]

variable [Fintype H] [DecidableEq K] [Fintype T]

omit [Fintype O] [Fintype Y] [DecidableEq I] in
lemma output_average {U : O → Y → H × K → ℂ} (ψ : R → H → T → ℂ)
    (o : O) (i j : R) (r s : Y) :
    outputB L U ψ o i j r s =
      ∑ x : H × H, averaged (kept L U) (o,r,s) x * inputB ψ i j x := by
  simp only [outputB, averaged, mixed, Fintype.sum_prod_type,
    ofReal_inv, ofReal_natCast, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
    mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype O] [Fintype Y] in
lemma parallel_output (u : R → (I → H) → T → ℂ) (o : I → O) (i j : R) (r s : I → Y) :
    outputB (L ^ Fintype.card I) (parallel W) u o i j r s =
      gamma (averaged (kept L W)) u (labels o r s) i j := by
  rw [output_average, gamma]
  exact sum_congr rfl fun x _ =>
    congrArg (fun c => c * entries u i j x) (tensor_average o r s x).symm

end Parallel

section Quadratic

variable {I O Y H K R T : Type*} [Fintype I] [DecidableEq I] [Fintype O] [Fintype Y]
    [Fintype H] [Fintype K] [DecidableEq K] [Fintype R] [Fintype T]
    {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}

/-- Bundle together the two output indices and the outcome at each site. -/
def pack (I O Y : Type*) : (I → O) × (I → Y) × (I → Y) ≃ (I → O × Y × Y) where
  toFun q := labels q.1 q.2.1 q.2.2
  invFun t := (fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma swap_pairs {A B : Type*} [Fintype A] [Fintype B] (f : A → A → B → B → ℝ) :
    (∑ i, ∑ j, ∑ r, ∑ s, f i j r s) = ∑ r, ∑ s, ∑ i, ∑ j, f i j r s := by
  have he : (∑ x : A × A, ∑ y : B × B, f x.1 x.2 y.1 y.2) =
      ∑ y : B × B, ∑ x : A × A, f x.1 x.2 y.1 y.2 := sum_comm
  simpa only [Fintype.sum_prod_type] using he

lemma parallel_chi (u : R → (I → H) → T → ℂ) (p : R → ℝ) (D : ℝ) :
    chi (weights w) (blockB (L ^ Fintype.card I) (parallel W) u) Prod.fst p D =
      D * projected (repeatWeight w) (averaged (kept L W)) u p := by
  rw [chiB, projected, ← Equiv.sum_comp (pack I O Y)]
  simp only [traceB_real, ← ofReal_mul, ← ofReal_sum, ofReal_re, parallel_output,
    Fintype.sum_prod_type, pack]
  congr 1
  refine sum_congr rfl fun o _ => ?_
  simp only [mul_sum]
  rw [swap_pairs]
  rfl

variable [DecidableEq H] [Nonempty K] {a b : ℝ}

/-- The exact n-site retained-output calculation. The subset purity is
for H alone. The factor from K is already present in the coefficient. -/
theorem retained_identity (hd : Second w W L a b)
    (u : R → (I → H) → T → ℂ) (p : R → ℝ) (D : ℝ) :
    chi (weights w) (blockB (L ^ Fintype.card I) (parallel W) u) Prod.fst p D =
      D * ∑ S : Finset I,
        coeff b (a / Fintype.card K) S * purity (reduce u S) p := by
  rw [parallel_chi, projection_identity (averaged_design hd.kept)]

#print axioms retained_identity

end Quadratic

section Entropy

variable {O X Z R : Type*} [Fintype O] [Fintype X] [DecidableEq X]
    [Fintype Z] [Fintype R] [DecidableEq R]

lemma chi_pos {w : O → ℝ} {F : O → Z → Z → ℂ} {π : Z → R} {p : R → ℝ}
    {D : ℝ} {s : O → X → ℝ} {V : O → Z → X → ℂ}
    (hb : Blocks F s V) (hm : Marginal w F π p)
    (hp : ∑ i, p i = 1) (hw : ∀ o, 0 ≤ w o) (hd : 0 < D) :
    0 < chi w F π p D := by
  have pos (q : O × X × Z) (hq : atom w s V q ≠ 0) :
      0 < atom w s V q * ratio s π p D q := by
    obtain ⟨hs,hp'⟩ := hb.support hm hw q hq
    exact mul_pos ((hb.atom_nonneg hw q).lt_of_ne (Ne.symm hq))
      (div_pos (mul_pos hd hs) hp')
  rw [hb.chi_eq]
  apply sum_pos'
  · intro q _
    by_cases hq : atom w s V q = 0
    · simp [hq]
    · exact (pos q hq).le
  · obtain ⟨q,hq,hn⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ q, atom w s V q ≠ 0 from (hb.total hm hp).trans_ne one_ne_zero)
    exact ⟨q,hq,pos q hn⟩

end Entropy

section Bounds

variable {I O Y H K R T : Type*} [Fintype I] [DecidableEq I] [Fintype O] [Fintype Y]
    [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Nonempty K]
    [Fintype R] [DecidableEq R] [Fintype T]
    {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}
    {u : R → (I → H) → T → ℂ} {p : R → ℝ}

lemma retained_bound {a b D : ℝ} (hd : Second w W L a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (h : Spectrum u p) :
    chi (weights w) (blockB (L ^ Fintype.card I) (parallel W) u) Prod.fst p
      (D ^ Fintype.card I) ≤
      (D * (b + a / Fintype.card K * Fintype.card H)) ^ Fintype.card I := by
  rw [retained_identity hd, mul_pow, ← coeff_sum I]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD _)
  refine sum_le_sum fun S _ => ?_
  have hp := purity_le_measured (h.reduce S)
  simp only [Keep, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hp
  refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ coeff b (a / Fintype.card K) S by
    unfold coeff
    positivity)).trans ?_
  apply le_of_eq
  simp only [coeff, mul_pow]
  ring

/-- Q16 for any number of uses. Only the ancillary K factor is a product
of maximally mixed states. The spectral coordinate input u is arbitrary. -/
theorem q16_all (h : Spectrum u p)
    (hw : ∀ o, 0 ≤ w o) (hw' : ∑ o, w o = 1) (hf : First w W L)
    (hd : Second w W L (alpha (Fintype.card (H × K)) (Fintype.card Y))
                        (beta (Fintype.card (H × K)) (Fintype.card Y)))
    (hD : 1 ≤ (Fintype.card Y : ℝ)) (hL : 2 ≤ L)
    (hM : (Fintype.card H : ℝ) * Fintype.card K = (Fintype.card Y : ℝ) * L)
    {X : Type*} [Fintype X] [DecidableEq X]
    {s : (I → O) → X → ℝ} {V : (I → O) → R × (I → Y) → X → ℂ}
    (hs : Blocks (blockB (L ^ Fintype.card I) (parallel W) u) s V) :
    entropy p + Fintype.card I * Real.log (Fintype.card Y) - condEntropy (weights w) s ≤
      Fintype.card I * Real.log (1 + (Fintype.card H : ℝ)^2 / L) := by
  have d : (0 : ℝ) < Fintype.card Y := by linarith
  have l : 0 < L := by linarith
  have hm : (Fintype.card (H × K) : ℝ) = (Fintype.card Y : ℝ) * L := by
    simpa only [Fintype.card_prod, Nat.cast_mul] using hM
  obtain ⟨ha,ha',hb,hb'⟩ := coefficients hm hD hL
  have hi := q16_scalar (by positivity) (by positivity) d l hM ha.le ha' hb'
    (le_refl (Fintype.card H : ℝ))
  have hθ := (retained_bound hd ha.le hb d.le h).trans
    (pow_le_pow_left₀ (by positivity) hi _)
  have hMarg := (parallel_first hf).marginalB h
  have hwt (o : I → O) : 0 ≤ weights w o := prod_nonneg fun i _ => hw _
  have hn : ∑ o : I → O, weights w o = 1 := by
    simpa [weights,hw'] using (Fintype.prod_sum (fun (_ : I) o => w o)).symm
  have hdp := pow_pos d (Fintype.card I)
  have hp := chi_pos hs hMarg h.total hwt hdp
  have ht := (hs.entropy_bound hMarg h.total hwt hn hdp hp).trans
    (Real.log_le_log hp hθ)
  simpa only [Real.log_pow] using ht

#print axioms q16_all

end Bounds

section Physical

open QGapDesign

variable {I O Y H K R T : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype H] [Fintype K] [DecidableEq K] [Fintype T]
    {w : O → ℝ} {W : O → Y → H × K → ℂ} {L : ℝ}

/-- Bob's marginal of the actual tensor product dilation, tracing out
the environment label. The measured input is H^I times the identity
on K^I divided by |K|^|I|, with all coherences of H^I retained. -/
def retainedN (w : O → ℝ) (W : O → Y → H × K → ℂ) (L : ℝ)
    (u : R → (I → H) → T → ℂ) (b b' : I → O) (i j : R) (r s : I → Y) :=
  ∑ o, ∑ x : (I → H) × (I → K), ∑ x' : (I → H) × (I → K),
    copies w W L b r o (fun a => (x.1 a,x.2 a)) *
    mixed (inputB u i j) (x,x') *
    conj (copies w W L b' s o (fun a => (x'.1 a,x'.2 a)))

theorem retainedN_block (hw : ∀ o, 0 ≤ w o) (hL : 0 ≤ L)
    (u : R → (I → H) → T → ℂ) (b b' : I → O) (i j : R) (r s : I → Y) :
    retainedN w W L u b b' i j r s =
      if b = b' then (weights w b : ℂ) *
        outputB (L ^ Fintype.card I) (parallel W) u b i j r s else 0 := by
  unfold retainedN
  rw [sum_eq_single b]
  · by_cases he : b = b'
    · subst b'
      conv_rhs => rw [outputB, Fintype.sum_prod_type]
      simp only [copies_factor, ite_true, kept, mul_sum, map_mul, ofReal_pow]
      refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
      calc
        _ = (amps w L b * conj (amps w L b)) *
              (parallel W b r x * mixed (inputB u i j) (x,x') *
                conj (parallel W b s x')) := by unfold parallel; ring
        _ = _ := by rw [amps_square hw hL]; ring
    · simp [copies_factor, he, Ne.symm he]
  · intro o _ ho
    simp [copies_factor, Ne.symm ho]
  · simp

#print axioms retainedN_block

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [DecidableEq H]
    [Fintype R] [DecidableEq R] [Nonempty K]

local instance outcomeDecidableEq (A B : Type*) [Fintype A] [DecidableEq A] [DecidableEq B] :
    DecidableEq (Outcome A B) := inferInstance

/-- The same fixed finite design as in physical_q15, now retaining Y^I.
The conditional entropy uses actual block traces, and the output
spectrum and its eigenvectors are constructed in the proof. -/
theorem physical_q16_all (e : H × K ≃ Y × J) (hL : 2 ≤ Fintype.card J)
    {u : R → (I → H) → T → ℂ} {p : R → ℝ} (h : Spectrum u p) :
    let G := fun o (x y : R × (I → Y)) =>
      retainedN weight (QGapDesign.rows e) (Fintype.card J) u o o x.1 y.1 x.2 y.2
    ∃ (s : (I → Outcome (H × K) J) → R × (I → Y) → ℝ)
      (U : (I → Outcome (H × K) J) → R × (I → Y) → R × (I → Y) → ℂ),
      Blocks G s U ∧ (∀ o, 0 ≤ law G o) ∧ (∑ o, law G o) = 1 ∧
      entropy p + Fintype.card I * Real.log (Fintype.card Y) - conditional (law G) s ≤
        Fintype.card I * Real.log (1 + (Fintype.card H : ℝ)^2 / Fintype.card J) := by
  intro G
  have hw : ∀ o : Outcome (H × K) J, 0 ≤ weight o := fun _ => by unfold weight; positivity
  have hwt (o : I → Outcome (H × K) J) : 0 ≤ weights weight o :=
    prod_nonneg fun _ _ => hw _
  have hJ : (0 : ℝ) ≤ Fintype.card J := by positivity
  have hD : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast Fintype.card_pos (α := Y)
  have hM : (Fintype.card H : ℝ) * Fintype.card K =
      (Fintype.card Y : ℝ) * Fintype.card J := by
    have he := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod] at he
    exact_mod_cast he
  obtain ⟨s,U,hb⟩ := exists_outputB _ (pow_nonneg hJ (Fintype.card I))
    (parallel (QGapDesign.rows e)) u
  have hg (o : I → Outcome (H × K) J) (x y : R × (I → Y)) :
      G o x y = (weights weight o : ℂ) *
        blockB ((Fintype.card J : ℝ) ^ Fintype.card I)
          (parallel (QGapDesign.rows e)) u o x y := by
    simp only [G, retainedN_block hw hJ, ite_true, blockB]
  obtain ⟨hn,ht,he⟩ := law_normalized hwt hb hg
    ((parallel_first (QGapDesign.first e)).marginalB h) h.total
  refine ⟨_,U,physical_blocks hwt hb hg,hn,ht,?_⟩
  rw [he]
  exact q16_all h hw (weight_total _) (QGapDesign.first e) (second e hL)
    hD (by exact_mod_cast hL) hM hb

#print axioms physical_q16_all

end Physical
end QGapRetain

