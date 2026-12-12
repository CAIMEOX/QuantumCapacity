import QuantumCapacity.Computability.Scalar
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Primitive recursive bounds for closed scalar expressions.

An integer certificate stores finitely many possible images under every
rational embedding of the algebraic numbers into the complex numbers.
Neither the certificate nor the embeddings are needed as algorithmic
inputs. Its size and the moduli of the images share a numerical bound.
The constant coefficient of the minimal polynomial then controls the
inverse modulus of any nonzero value. -/

namespace QuantumCapacity.ScalarCode

open Polynomial

private abbrev AlgNums := ↥(algebraicClosure ℚ ℂ)
private noncomputable abbrev incl : AlgNums →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val

private def IntBound (n : ℕ) (x : ℂ) : Prop :=
  IsIntegral ℤ x ∧ ∃ (z : AlgNums) (S : Finset ℂ), incl z = x ∧ S.card ≤ n ∧
    ∀ σ : AlgNums →ₐ[ℚ] ℂ, σ z ∈ S ∧ ‖σ z‖ ≤ (n : ℝ)

variable {n m : ℕ} {x y : ℂ}

private theorem IntBound.le (h : IntBound n x) : ‖x‖ ≤ (n : ℝ) := by
  obtain ⟨_, _, _, rfl, _, hs⟩ := h
  exact (hs incl).2

private theorem IntBound.mono (h : IntBound n x) (hn : n ≤ m) : IntBound m x := by
  obtain ⟨hi, z, S, hz, hc, hs⟩ := h
  exact ⟨hi, z, S, hz, hc.trans hn,
    fun σ => ⟨(hs σ).1, (hs σ).2.trans (Nat.cast_le.mpr hn)⟩⟩

private theorem minpoly_coeff_bound (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ‖((minpoly ℚ x).map (algebraMap ℚ ℂ)).coeff 0‖ := by
  have hq : IsIntegral ℚ x := hi.tower_top
  have hn := minpoly.coeff_zero_ne_zero hq hx
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, coeff_map] at hn
  have hz : (minpoly ℤ x).coeff 0 ≠ 0 := by
    intro h
    exact hn (by rw [h, map_zero])
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, map_map,
    ← IsScalarTower.algebraMap_eq, coeff_map, algebraMap_int_eq, Int.coe_castRingHom,
    Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

private theorem IntBound.lower (h : IntBound n x) (hn : 1 ≤ n) (hx : x ≠ 0) :
    1 ≤ (n : ℝ) ^ n * ‖x‖ := by
  classical
  obtain ⟨hi, z, S, hz, hc, hs⟩ := h
  have hq : IsIntegral ℚ x := hi.tower_top
  let p := (minpoly ℚ x).map (algebraMap ℚ ℂ)
  have hnd : p.roots.Nodup := nodup_roots (minpoly.irreducible hq).separable.map
  let T : Finset ℂ := ⟨p.roots, hnd⟩
  have hm (v : ℂ) : v ∈ T ↔ (minpoly ℚ x) ≠ 0 ∧ aeval v (minpoly ℚ x) = 0 :=
    Finset.mem_mk.trans mem_aroots
  have hxT : x ∈ T := (hm x).mpr ⟨minpoly.ne_zero hq, minpoly.aeval ℚ x⟩
  have hT (v : ℂ) (hv : v ∈ T) : v ∈ S ∧ ‖v‖ ≤ (n : ℝ) := by
    have ha := ((hm v).mp hv).2
    rw [← hz, minpoly.algHom_eq incl incl.injective] at ha
    obtain ⟨σ, rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩) ha
    exact hs σ
  have hcard : T.card ≤ n :=
    (Finset.card_le_card (show T ⊆ S from fun _ hv => (hT _ hv).1)).trans hc
  have hprod : ∏ v ∈ T, v = p.roots.prod := by
    simp only [T, Finset.prod_mk, Multiset.map_id']
  calc
    1 ≤ ‖p.coeff 0‖ := minpoly_coeff_bound hi hx
    _ = ∏ v ∈ T, ‖v‖ := by
      rw [(IsAlgClosed.splits p).coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hq).map _),
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hprod, norm_prod]
    _ = (∏ v ∈ T.erase x, ‖v‖) * ‖x‖ := (Finset.prod_erase_mul T _ hxT).symm
    _ ≤ (∏ _v ∈ T.erase x, (n : ℝ)) * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun v hv => (hT v (Finset.mem_of_mem_erase hv)).2)
    _ ≤ (n : ℝ) ^ n * ‖x‖ := by
      rw [Finset.prod_const]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by exact_mod_cast hn) (Finset.card_erase_le.trans hcard)) (norm_nonneg _)


private theorem IntBound.nat (a : ℕ) (ha : a ≤ n) (hn : 1 ≤ n) :
    IntBound n (a : ℂ) := by
  refine ⟨isIntegral_natCast _, a, {(a : ℂ)}, map_natCast _ _, ?_, ?_⟩
  · simpa only [Finset.card_singleton] using hn
  · intro σ
    rw [map_natCast, Complex.norm_natCast]
    exact ⟨Finset.mem_singleton_self _, Nat.cast_le.mpr ha⟩

private theorem IntBound.one (hn : 1 ≤ n) : IntBound n 1 := by
  simpa only [Nat.cast_one] using IntBound.nat 1 hn hn

private theorem IntBound.zero (hn : 1 ≤ n) : IntBound n 0 := by
  simpa only [Nat.cast_zero] using IntBound.nat 0 (Nat.zero_le _) hn

private theorem IntBound.star (h : IntBound n x) : IntBound n (star x) := by
  obtain ⟨hi, z, S, rfl, hc, hs⟩ := h
  let f : ℂ →ₐ[ℚ] ℂ := { starRingEnd ℂ with commutes' := fun q => by simp }
  let g : AlgNums →ₐ[ℚ] AlgNums := (f.comp incl).codRestrict (algebraicClosure ℚ ℂ).toSubalgebra
    (fun t => (map_mem_algebraicClosure_iff f).mpr t.property)
  exact ⟨IsIntegral.map f hi, g z, S, rfl, hc, fun σ => hs (σ.comp g)⟩

private theorem IntBound.neg (h : IntBound n x) : IntBound n (-x) := by
  classical
  obtain ⟨hi, z, S, rfl, hc, hs⟩ := h
  refine ⟨hi.neg, -z, S.image Neg.neg, map_neg _ _, Finset.card_image_le.trans hc, fun σ => ?_⟩
  rw [map_neg, norm_neg]
  exact ⟨Finset.mem_image_of_mem _ (hs σ).1, (hs σ).2⟩

private def grow (n : ℕ) : ℕ := n*n + n + n

private theorem le_grow (n : ℕ) : n ≤ grow n := by unfold grow; omega

private theorem IntBound.mul (h : IntBound n x) (k : IntBound n y) :
    IntBound (grow n) (x * y) := by
  classical
  obtain ⟨hi, z, S, rfl, hc, hs⟩ := h
  obtain ⟨hj, w, T, rfl, hd, ht⟩ := k
  have h' : n*n ≤ grow n := by unfold grow; omega
  refine ⟨hi.mul hj, z*w, (S ×ˢ T).image (fun p => p.1 * p.2), map_mul _ _ _, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact (Nat.mul_le_mul hc hd).trans h'
  · intro σ
    rw [map_mul, norm_mul]
    exact ⟨Finset.mem_image.mpr ⟨(σ z, σ w), Finset.mem_product.mpr ⟨(hs σ).1, (ht σ).1⟩, rfl⟩,
      (mul_le_mul (hs σ).2 (ht σ).2 (norm_nonneg _) (Nat.cast_nonneg n)).trans
        (by exact_mod_cast h')⟩

private theorem IntBound.add (h : IntBound n x) (k : IntBound n y) :
    IntBound (grow n) (x + y) := by
  classical
  obtain ⟨hi, z, S, rfl, hc, hs⟩ := h
  obtain ⟨hj, w, T, rfl, hd, ht⟩ := k
  refine ⟨hi.add hj, z+w, (S ×ˢ T).image (fun p => p.1 + p.2), map_add _ _ _, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact (Nat.mul_le_mul hc hd).trans (by unfold grow; omega)
  · intro σ
    rw [map_add]
    have h' : n+n ≤ grow n := by unfold grow; omega
    exact ⟨Finset.mem_image.mpr ⟨(σ z, σ w), Finset.mem_product.mpr ⟨(hs σ).1, (ht σ).1⟩, rfl⟩,
      (norm_add_le _ _).trans ((add_le_add (hs σ).2 (ht σ).2).trans (by exact_mod_cast h'))⟩

private theorem IntBound.of_pow {d : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (h : IntBound n (x^d)) :
    IntBound (n*d) x := by
  classical
  obtain ⟨hi, z, S, hz, hc, hs⟩ := h
  have hx := IsIntegral.of_pow hd hi
  let w : AlgNums := ⟨x, mem_algebraicClosure_iff'.mpr hx.tower_top⟩
  have hw : w^d = z := incl.injective (show incl (w^d) = incl z by rw [map_pow, hz]; rfl)
  let rootsOf := fun y : ℂ => ((X ^ d - C y).roots).toFinset
  refine ⟨hx, w, S.biUnion rootsOf, rfl, ?_, ?_⟩
  · refine (Finset.card_biUnion_le_card_mul S rootsOf d ?_).trans (Nat.mul_le_mul_right d hc)
    intro a _
    apply (Multiset.toFinset_card_le _).trans
    exact (card_roots' _).trans (le_of_eq (natDegree_X_pow_sub_C _))
  · intro σ
    have he : (σ w)^d = σ z := by rw [← map_pow, hw]
    constructor
    · refine Finset.mem_biUnion.mpr ⟨σ z, (hs σ).1, Multiset.mem_toFinset.mpr ?_⟩
      rw [mem_roots (X_pow_sub_C_ne_zero hd _)]
      simp [IsRoot.def, he]
    · have hu : ‖σ w‖ ^ d ≤ (n : ℝ) := by rw [← norm_pow, he]; exact (hs σ).2
      have hv : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have ht := (pow_le_pow_iff_left₀ (norm_nonneg _) (Nat.cast_nonneg n) hd.ne').mp
        (hu.trans (le_self_pow₀ hv hd.ne'))
      exact ht.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hd))


private def FracBound (n : ℕ) (x : ℂ) : Prop :=
  ∃ p q : ℂ, IntBound n p ∧ IntBound n q ∧ q ≠ 0 ∧ x = p/q

private theorem FracBound.mono (h : FracBound n x) (hn : n ≤ m) : FracBound m x := by
  obtain ⟨p, q, hp, hq, hq', he⟩ := h
  exact ⟨p, q, hp.mono hn, hq.mono hn, hq', he⟩

private theorem IntBound.frac (h : IntBound n x) (hn : 1 ≤ n) : FracBound n x :=
  ⟨x, 1, h, .one hn, one_ne_zero, (div_one _).symm⟩

private theorem FracBound.neg (h : FracBound n x) : FracBound n (-x) := by
  obtain ⟨p, q, hp, hq, hq', rfl⟩ := h
  exact ⟨-p, q, hp.neg, hq, hq', (neg_div _ _).symm⟩

private theorem FracBound.star (h : FracBound n x) : FracBound n (star x) := by
  obtain ⟨p, q, hp, hq, hq', rfl⟩ := h
  refine ⟨star p, star q, hp.star, hq.star, ?_, ?_⟩
  · simpa only [ne_eq, star_eq_zero] using hq'
  · exact map_div₀ (starRingEnd ℂ) _ _

private theorem FracBound.inv (h : FracBound n x) (hn : 1 ≤ n) : FracBound n (x⁻¹) := by
  obtain ⟨p, q, hp, hq, _, rfl⟩ := h
  by_cases hz : p = 0
  · rw [hz, zero_div, inv_zero]
    exact (IntBound.zero hn).frac hn
  exact ⟨q, p, hq, hp, hz, inv_div _ _⟩

private theorem FracBound.mul (h : FracBound n x) (k : FracBound n y) :
    FracBound (grow n) (x*y) := by
  obtain ⟨p, q, hp, hq, hq', rfl⟩ := h
  obtain ⟨r, s, hr, hs, hs', rfl⟩ := k
  exact ⟨p*r, q*s, hp.mul hr, hq.mul hs, mul_ne_zero hq' hs', div_mul_div_comm _ _ _ _⟩

private theorem FracBound.add (h : FracBound n x) (k : FracBound n y) :
    FracBound (grow (grow n)) (x+y) := by
  obtain ⟨p, q, hp, hq, hq', rfl⟩ := h
  obtain ⟨r, s, hr, hs, hs', rfl⟩ := k
  exact ⟨p*s + q*r, q*s, (hp.mul hs).add (hq.mul hr), (hq.mul hs).mono (le_grow _),
    mul_ne_zero hq' hs', div_add_div p r hq' hs'⟩

private theorem FracBound.root (h : FracBound n (x^2)) (hn : 1 ≤ n) :
    FracBound (grow (grow n)) x := by
  obtain ⟨p, q, hp, hq, hq', he⟩ := h
  have eq : (x*q)^2 = p*q := by
    rw [mul_pow, he, sq q, ← mul_assoc, div_mul_cancel₀ _ hq']
  have hw : IntBound (grow n) ((x*q)^2) := eq.symm ▸ hp.mul hq
  have hu := IntBound.of_pow (by decide : 0 < 2) (hn.trans (le_grow _)) hw
  have hle : grow n * 2 ≤ grow (grow n) := by
    simp only [grow]
    omega
  exact ⟨x*q, q, hu.mono hle, hq.mono ((le_grow n).trans (le_grow _)), hq',
    (mul_div_cancel_right₀ x hq').symm⟩

private theorem FracBound.upper (h : FracBound n x) (hn : 1 ≤ n) :
    ‖x‖ ≤ (n : ℝ) * (n : ℝ) ^ n := by
  obtain ⟨p, q, hp, hq, hq', rfl⟩ := h
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hq'), mul_assoc]
  exact hp.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (hq.lower hn hq'))

private theorem FracBound.lower (h : FracBound n x) (hn : 1 ≤ n) (hx : x ≠ 0) :
    1 ≤ ((n : ℝ) * (n : ℝ) ^ n) * ‖x‖ := by
  obtain ⟨p, q, hp, hq, hq', rfl⟩ := h
  have hp' : p ≠ 0 := fun h0 => hx (by rw [h0, zero_div])
  calc
    1 ≤ (n : ℝ) ^ n * ‖p‖ := hp.lower hn hp'
    _ = (n : ℝ) ^ n * (‖p/q‖ * ‖q‖) := by rw [← norm_mul, div_mul_cancel₀ _ hq']
    _ ≤ (n : ℝ) ^ n * (‖p/q‖ * n) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.le (norm_nonneg _))
        (pow_nonneg (Nat.cast_nonneg _) _)
    _ = ((n : ℝ) * (n : ℝ) ^ n) * ‖p/q‖ := by ring


private def step (n : ℕ) := grow (grow (grow (grow (grow n))))

private theorem grow2_le_step (n : ℕ) : grow (grow n) ≤ step n :=
  (le_grow _).trans ((le_grow _).trans (le_grow _))

private theorem grow_le_step (n : ℕ) : grow n ≤ step n :=
  (le_grow _).trans (grow2_le_step n)

private theorem le_step (n : ℕ) : n ≤ step n :=
  (le_grow _).trans (grow_le_step n)

private theorem FracBound.two (hn : 2 ≤ n) : FracBound n 2 := by
  have hv : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  simpa only [Nat.cast_ofNat] using (IntBound.nat 2 hn hv).frac hv

private theorem FracBound.realPart (h : FracBound n x) (hn : 2 ≤ n) :
    FracBound (grow (grow (grow n))) (x.re : ℂ) := by
  have hu : 2 ≤ grow (grow n) := hn.trans ((le_grow n).trans (le_grow _))
  rw [Complex.re_eq_add_conj, div_eq_mul_inv]
  exact (h.add h.star).mul ((FracBound.two hu).inv (le_trans (by decide : 1 ≤ 2) hu))

private theorem FracBound.imagPart (h : FracBound n x) (hn : 2 ≤ n) :
    FracBound (grow (grow (grow n))) (x.im : ℂ) := by
  have hi : IntBound 1 (Complex.I ^ 2) := by
    rw [Complex.I_sq]
    exact (IntBound.one le_rfl).neg
  have hi' : FracBound n Complex.I :=
    ((hi.of_pow (by decide : 0 < 2) le_rfl).mono hn).frac (le_trans (by decide : 1 ≤ 2) hn)
  have hd := ((FracBound.two hn).mul hi').mono (le_grow _)
  have hu : 1 ≤ grow (grow n) := (le_trans (by decide : 1 ≤ 2) hn).trans
    ((le_grow n).trans (le_grow _))
  rw [Complex.im_eq_sub_conj, sub_eq_add_neg, div_eq_mul_inv]
  exact (h.add h.star.neg).mul (hd.inv hu)

private theorem FracBound.sqrt (h : FracBound n x) (hn : 2 ≤ n) :
    FracBound (step n) (Real.sqrt x.re : ℂ) := by
  have ho : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  by_cases hx : 0 ≤ x.re
  · have hv : 1 ≤ grow (grow (grow n)) :=
      ho.trans ((le_grow n).trans ((le_grow _).trans (le_grow _)))
    apply FracBound.root _ hv
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
    exact h.realPart hn
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx), Complex.ofReal_zero]
    exact ((IntBound.zero ho).frac ho).mono (le_step n)

private theorem rootOfUnity_bound (a b : ℕ) : FracBound (a+1) (rootOfUnity a b) := by
  have h1 : rootOfUnity a b ^ (a+1) = 1 := by
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have h : IntBound 1 (rootOfUnity a b ^ (a+1)) := h1.symm ▸ IntBound.one le_rfl
  have h' := h.of_pow (Nat.succ_pos a) le_rfl
  rw [one_mul] at h'
  exact h'.frac (Nat.succ_pos _)

private theorem applyOp_bound (op a b : ℕ) (ha : a+1 ≤ n) (hn : 2 ≤ n)
    (hx : FracBound n x) (hy : FracBound n y) :
    FracBound (step n) (applyOp op a b x y) := by
  have ho : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  unfold applyOp
  split
  · exact ((IntBound.nat a (Nat.le_of_succ_le ha) ho).frac ho).mono (le_step n)
  · exact (hx.add hy).mono (grow2_le_step n)
  · rw [sub_eq_add_neg]
    exact (hx.add hy.neg).mono (grow2_le_step n)
  · exact (hx.mul hy).mono (grow_le_step n)
  · exact (hx.inv ho).mono (le_step n)
  · exact hx.star.mono (le_step n)
  · exact hx.sqrt hn
  · exact (rootOfUnity_bound a b).mono (ha.trans (le_step n))

private def budget : ℕ → ℕ
  | 0 => 2
  | n+1 => step (budget n)

private theorem budget_mono : Monotone budget :=
  monotone_nat_of_le_succ (fun n => by rw [budget]; exact le_step _)

private theorem budget_two (n : ℕ) : 2 ≤ budget n :=
  budget_mono (Nat.zero_le n)

private theorem budget_big (n : ℕ) : n+1 ≤ budget n := by
  induction n with
  | zero => exact le_trans (by decide : 1 ≤ 2) (budget_two _)
  | succ n ih =>
    rw [budget]
    apply le_trans _ (grow_le_step (budget n))
    unfold grow
    omega

private theorem value_bound (s : ℕ) : FracBound (budget s) (value s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    cases s with
    | zero =>
      rw [value_zero]
      exact (IntBound.zero (budget_big 0)).frac (budget_big 0)
    | succ n =>
      have ha : n.unpair.2.unpair.1 ≤ n :=
        (Nat.unpair_left_le _).trans (Nat.unpair_right_le _)
      have hb : n.unpair.2.unpair.2 ≤ n :=
        (Nat.unpair_right_le _).trans (Nat.unpair_right_le _)
      rw [value, budget]
      exact applyOp_bound _ _ _ ((Nat.succ_le_succ ha).trans (budget_big _)) (budget_two _)
        ((ih _ (Nat.lt_succ_of_le ha)).mono (budget_mono ha))
        ((ih _ (Nat.lt_succ_of_le hb)).mono (budget_mono hb))

private theorem grow_pr : Primrec grow :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) Primrec.id) Primrec.id

private theorem step_pr : Primrec step :=
  grow_pr.comp (grow_pr.comp (grow_pr.comp (grow_pr.comp grow_pr)))

private theorem budget_pr : Primrec budget := by
  have hf : Primrec₂ (fun (_ : ℕ) (b : ℕ) => step b) :=
    Primrec₂.mk (step_pr.comp Primrec.snd)
  apply (Primrec.nat_rec₁ 2 hf).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

/-- A uniform bound on the modulus and, away from zero, the inverse modulus. -/
def height (s : ℕ) : ℕ := budget s * budget s ^ budget s

theorem height_primrec : Primrec height :=
  Primrec.nat_mul.comp budget_pr ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp budget_pr budget_pr)

theorem height_spec (s : ℕ) :
    1 ≤ height s ∧ ‖value s‖ ≤ (height s : ℝ) ∧
      (value s ≠ 0 → 1 ≤ (height s : ℝ) * ‖value s‖) := by
  have hn : 1 ≤ budget s := (Nat.succ_le_succ (Nat.zero_le _)).trans (budget_big _)
  have hb := value_bound s
  rw [height, Nat.cast_mul, Nat.cast_pow]
  exact ⟨Nat.mul_pos hn (Nat.pow_pos hn), hb.upper hn, hb.lower hn⟩

theorem exists_height : ∃ h : ℕ → ℕ, Primrec h ∧ ∀ s,
    1 ≤ h s ∧ ‖value s‖ ≤ (h s : ℝ) ∧ (value s ≠ 0 → 1 ≤ (h s : ℝ) * ‖value s‖) :=
  ⟨height, height_primrec, height_spec⟩




/-! The same bound works for a fixed natural scaling and every integer in
a chosen range. It applies to the complex value, its real part and its
imaginary part. This allows rounding tests to use one precision for all
candidate integers, including a candidate at exact equality. -/

theorem intNatAbs_primrec : Primrec Int.natAbs := by
  have h : Primrec (fun k : ℤ => (Encodable.encode k + 1) / 2) :=
    Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)
  apply h.of_eq
  rintro (m | n)
  · change (Equiv.natSumNatEquivNat (.inl m) + 1) / 2 = m
    rw [Equiv.natSumNatEquivNat_apply]
    dsimp
    omega
  · change (Equiv.natSumNatEquivNat (.inr n) + 1) / 2 = n+1
    rw [Equiv.natSumNatEquivNat_apply]
    dsimp
    omega

private theorem FracBound.int (k : ℤ) (hk : k.natAbs ≤ n) (hn : 1 ≤ n) :
    FracBound n (k : ℂ) := by
  have h := (IntBound.nat k.natAbs hk hn).frac hn
  rcases Int.natAbs_eq k with hm | hm
  · rw [hm, Int.cast_natCast]
    exact h
  · rw [hm, Int.cast_neg, Int.cast_natCast]
    exact h.neg

private def coordBudget (s : ℕ) := grow (grow (grow (budget s)))

private def mulSubBudget (s a b : ℕ) := grow (grow (grow (coordBudget s + a + b)))

/-- Height for `a * value s - k` and for the corresponding expressions on
either real coordinate, uniformly for every integer `k` with `k.natAbs ≤ b`. -/
def mulSubHeight (s a b : ℕ) : ℕ :=
  mulSubBudget s a b * mulSubBudget s a b ^ mulSubBudget s a b

theorem mulSubHeight_primrec {α : Type} [Primcodable α] {s a b : α → ℕ}
    (hs : Primrec s) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun i => mulSubHeight (s i) (a i) (b i)) := by
  have hg : Primrec (fun i => grow (grow (grow i))) :=
    grow_pr.comp (grow_pr.comp grow_pr)
  have hu : Primrec (fun i => mulSubBudget (s i) (a i) (b i)) :=
    hg.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (hg.comp (budget_pr.comp hs)) ha) hb)
  exact Primrec.nat_mul.comp hu ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hu hu)

theorem mulSubHeight_int_primrec {α : Type} [Primcodable α] {s a : α → ℕ} {k : α → ℤ}
    (hs : Primrec s) (ha : Primrec a) (hk : Primrec k) :
    Primrec (fun i => mulSubHeight (s i) (a i) (k i).natAbs) :=
  mulSubHeight_primrec hs ha (intNatAbs_primrec.comp hk)

private theorem budget_le_coordBudget (s : ℕ) : budget s ≤ coordBudget s :=
  (le_grow _).trans ((le_grow _).trans (le_grow _))

private theorem mulSub_bound (s a b : ℕ) (k : ℤ) (hk : k.natAbs ≤ b)
    (hx : FracBound (coordBudget s) x) :
    1 ≤ mulSubHeight s a b ∧ ‖(a : ℂ) * x - k‖ ≤ (mulSubHeight s a b : ℝ) ∧
    ((a : ℂ) * x - k ≠ 0 → 1 ≤ (mulSubHeight s a b : ℝ) * ‖(a : ℂ) * x - k‖) := by
  let t := coordBudget s + a + b
  have ht : 1 ≤ t := by
    have hu := (budget_two s).trans (budget_le_coordBudget s)
    unfold t
    omega
  have hx' : FracBound t x := hx.mono (by unfold t; omega)
  have ha := (IntBound.nat a (by unfold t; omega : a ≤ t) ht).frac ht
  have hz := FracBound.int k (by unfold t; omega : k.natAbs ≤ t) ht
  have hw : FracBound (mulSubBudget s a b) ((a : ℂ) * x - k) := by
    rw [sub_eq_add_neg]
    exact (ha.mul hx').add (hz.neg.mono (le_grow t))
  have hp : 1 ≤ mulSubBudget s a b :=
    ht.trans ((le_grow t).trans ((le_grow _).trans (le_grow _)))
  rw [mulSubHeight, Nat.cast_mul, Nat.cast_pow]
  exact ⟨Nat.mul_pos hp (Nat.pow_pos hp), hw.upper hp, hw.lower hp⟩

theorem mulSubHeight_spec (s a b : ℕ) (k : ℤ) (hk : k.natAbs ≤ b) :
    1 ≤ mulSubHeight s a b ∧ ‖(a : ℂ) * value s - k‖ ≤ (mulSubHeight s a b : ℝ) ∧
    ((a : ℂ) * value s - k ≠ 0 →
      1 ≤ (mulSubHeight s a b : ℝ) * ‖(a : ℂ) * value s - k‖) :=
  mulSub_bound s a b k hk ((value_bound s).mono (budget_le_coordBudget s))

theorem mulSubHeight_coord (s a b : ℕ) (k : ℤ) (hk : k.natAbs ≤ b)
    {r : ℝ} (hr : r = (value s).re ∨ r = (value s).im) :
    1 ≤ mulSubHeight s a b ∧ |(a : ℝ) * r - k| ≤ (mulSubHeight s a b : ℝ) ∧
    ((a : ℝ) * r - k ≠ 0 →
      1 ≤ (mulSubHeight s a b : ℝ) * |(a : ℝ) * r - k|) := by
  have h : FracBound (coordBudget s) (r : ℂ) := by
    rcases hr with rfl | rfl
    · exact (value_bound s).realPart (budget_two s)
    · exact (value_bound s).imagPart (budget_two s)
  have hw := mulSub_bound s a b k hk h
  have he : (a : ℂ) * r - k = (((a : ℝ) * r - k : ℝ) : ℂ) := by push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, Ne, Complex.ofReal_eq_zero] at hw
  exact hw

#print axioms height_primrec
#print axioms height_spec
#print axioms exists_height
#print axioms mulSubHeight_primrec
#print axioms mulSubHeight_int_primrec
#print axioms mulSubHeight_spec
#print axioms mulSubHeight_coord
end QuantumCapacity.ScalarCode

