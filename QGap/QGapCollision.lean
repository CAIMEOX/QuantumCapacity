import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Kronecker
namespace QGapCollision

/-!
Finite-dimensional collision estimates for Q14. All matrices are complex.
Work in one eigenbasis of the *total* reference state. No Gram factor
is constrained to be diagonal in that basis. A zero eigenvalue contributes
zero to the inverse square root and to the Moore--Penrose inverse.
-/

section Core

variable {H J K Z : Type*} [Fintype H] [Fintype J] [Fintype K] [Fintype Z]

def hs (A : Matrix H K ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma hs_nonneg (A : Matrix H K ℂ) : 0 ≤ hs A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

lemma hs_trace (A : Matrix H K ℂ) : (hs A : ℂ) = (A * Aᴴ).trace := by
  simp [hs, Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.sq_norm]

lemma hs_trace_re (A : Matrix H K ℂ) : (A * Aᴴ).trace.re = hs A := by
  rw [← hs_trace, Complex.ofReal_re]

lemma hs_mul_le (A : Matrix H K ℂ) (B : Matrix J K ℂ) :
    hs (A * Bᴴ) ≤ hs A * hs B := by
  unfold hs
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ
    (fun k ↦ ‖A i k‖) (fun k ↦ ‖B j k‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [Matrix.mul_apply, norm_mul] using
    norm_sum_le univ (fun k ↦ A i k * Bᴴ k j)

lemma hs_dim [DecidableEq H] (A : Matrix H K ℂ)
    (h : (1 - A * Aᴴ).PosSemidef) : hs A ≤ Fintype.card H := by
  have hp := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rwa [trace_sub, trace_one, Complex.sub_re, Complex.natCast_re, hs_trace_re, sub_nonneg] at hp

/-- A rectangular row contraction is a column contraction too. -/
lemma contract_flip [DecidableEq H] [DecidableEq K] (A : Matrix H K ℂ)
    (h : (1 - A * Aᴴ).PosSemidef) : (1 - Aᴴ * A).PosSemidef := by
  have p := (posSemidef_conjTranspose_mul_self (1 - Aᴴ * A)).add
    (h.conjTranspose_mul_mul_same A)
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at p
  simp only [Matrix.mul_assoc, sub_add_cancel] at p
  exact p

lemma hs_contract [DecidableEq H] (A : Matrix H K ℂ) (B : Matrix J K ℂ)
    (h : (1 - A * Aᴴ).PosSemidef) : hs (A * Bᴴ) ≤ hs B := by
  classical
  have hp := (Complex.nonneg_iff.mp
    ((contract_flip A h).mul_mul_conjTranspose_same B).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub, Complex.sub_re,
    hs_trace_re, sub_nonneg] at hp
  rw [← hs_trace_re, conjTranspose_mul, conjTranspose_conjTranspose,
    trace_mul_cycle A Bᴴ (B * Aᴴ)]
  simpa only [Matrix.mul_assoc] using hp

variable [DecidableEq H]

def ref (p : H → ℝ) := Matrix.diagonal (fun i ↦ (p i : ℂ))

def white (p : H → ℝ) := ref (fun i ↦ (Real.sqrt (p i))⁻¹)

def pinv (p : H → ℝ) := ref (fun i ↦ (p i)⁻¹)

omit [Fintype H] in
lemma ref_adj (p : H → ℝ) : (ref p)ᴴ = ref p := by
  ext i j
  by_cases h : i = j
  · subst i; simp [ref]
  · simp [ref, h, Ne.symm h]

omit [Fintype H] in
lemma white_adj (p : H → ℝ) : (white p)ᴴ = white p := ref_adj _

lemma white_sq (p : H → ℝ) (hp : ∀ i, 0 ≤ p i) :
    white p * white p = pinv p := by
  unfold white ref pinv
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (hp i)]

lemma hs_white_trace (p : H → ℝ) (hp : ∀ i, 0 ≤ p i) (T : Matrix H H ℂ) :
    (hs (white p * T) : ℂ) = (T * Tᴴ * pinv p).trace := by
  rw [hs_trace, conjTranspose_mul, white_adj, Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (white p),
    white_sq p hp]

lemma white_contract (p : H → ℝ) (hp : ∀ i, 0 ≤ p i)
    (A : Matrix H K ℂ) (h : (ref p - A * Aᴴ).PosSemidef) :
    (1 - white p * A * (white p * A)ᴴ).PosSemidef := by
  have he : (1 - white p * ref p * (white p)ᴴ).PosSemidef := by
    rw [white_adj]
    unfold white ref
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    change 0 ≤ (1 : ℂ) - _ * _ * _
    by_cases h0 : p i = 0
    · simp [h0]
    · have ht : (Real.sqrt (p i))⁻¹ * p i * (Real.sqrt (p i))⁻¹ = 1 := by
        rw [mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (hp i), inv_mul_cancel₀ h0]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ht, Complex.ofReal_one, sub_self]
  have he' := he.add (h.mul_mul_conjTranspose_same (white p))
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_cancel] at he'
  rw [conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using he'

lemma hs_reference (p : H → ℝ) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, p i = 1) :
    hs (white p * ref p) = 1 := by
  apply Complex.ofReal_injective
  rw [hs_white_trace p hp, ref_adj]
  unfold pinv ref
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [← h]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : p i = 0
  · simp [hi]
  · rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]

end Core

/-! Orthogonality in finite averages. The key and the Gram coefficients may
have arbitrary finite dimensions. -/

section Averages
variable {R I H J : Type*} [Fintype R] [Fintype I] [Fintype H] [Fintype J]

def avg (f : R → ℝ) := (∑ r, f r) / (Fintype.card R : ℝ)
def cav (f : R → ℂ) := (∑ r, f r) / (Fintype.card R : ℂ)

lemma cav_real (f : R → ℝ) : (avg f : ℂ) = cav (fun r ↦ (f r : ℂ)) := by
  simp [avg, cav]

lemma cav_mul (f : R → ℂ) (a : ℂ) :
    cav (fun r ↦ f r * a) = cav f * a := by
  rw [cav, ← Finset.sum_mul, cav, div_mul_eq_mul_div]

lemma cav_sum (f : R → I → ℂ) :
    cav (fun r ↦ ∑ i, f r i) = ∑ i, cav (fun r ↦ f r i) := by
  simp only [cav, Finset.sum_comm (γ := R) (α := I), sum_div]

lemma avg_sum (f : R → I → ℝ) :
    avg (fun r ↦ ∑ i, f r i) = ∑ i, avg (fun r ↦ f r i) := by
  simp only [avg, Finset.sum_comm (γ := R) (α := I), sum_div]

lemma avg_const [Nonempty R] (a : ℝ) : avg (fun _ : R ↦ a) = a := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (by exact_mod_cast Fintype.card_pos.ne')

lemma cav_const [Nonempty R] (a : ℂ) : cav (fun _ : R ↦ a) = a := by
  simp only [cav, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ a (by exact_mod_cast Fintype.card_pos.ne')

lemma avg_mono {f g : R → ℝ} (h : ∀ r, f r ≤ g r) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ ↦ h i)) (Nat.cast_nonneg _)

lemma cav_prod [DecidableEq I] (f : I → R → ℂ) :
    cav (fun r : I → R ↦ ∏ i, f i (r i)) = ∏ i, cav (f i) := by
  simp only [cav, ← Fintype.prod_sum f, Fintype.card_fun, Nat.cast_pow,
    prod_div_distrib, prod_const, card_univ]

lemma cav_prod_type (f : R × I → ℂ) :
    cav f = cav (fun r ↦ cav (fun i ↦ f (r,i))) := by
  simp only [cav, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div,
    div_div, mul_comm (Fintype.card I : ℂ)]

variable [DecidableEq I]

lemma avg_parseval (u : R → I → ℂ) (c : ℝ)
    (hu : ∀ i j, cav (fun r ↦ u r i * conj (u r j)) = if i = j then (c : ℂ) else 0)
    (a : I → ℂ) :
    avg (fun r ↦ ‖∑ i, u r i * a i‖ ^ 2) = c * ∑ i, ‖a i‖ ^ 2 := by
  have hn (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * conj x := by
    rw [Complex.sq_norm, Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [cav_real, hn, Complex.ofReal_mul, Complex.ofReal_sum, map_sum, map_mul,
    Finset.sum_mul_sum, cav_sum]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_mul_mul_comm (u _ i) (a i), cav_mul, hu]
  simp [ite_mul]

lemma avg_parseval_matrix (u : R → I → ℂ) (c : ℝ)
    (hu : ∀ i j, cav (fun r ↦ u r i * conj (u r j)) = if i = j then (c : ℂ) else 0)
    (A : I → Matrix H J ℂ) :
    avg (fun r ↦ hs (∑ i, u r i • A i)) = c * ∑ i, hs (A i) := by
  simp only [hs, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, avg_sum,
    avg_parseval u c hu, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (γ := I) (α := H)]
  refine sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_comm

end Averages

/-! Genuine Weyl keys on one site and a product of independently sampled
key tables. The two letters at a mismatch use entries of the same table. -/

section Weyl

variable {d : ℕ} [NeZero d]

lemma character_mul (x y : ZMod d) :
    ZMod.stdAddChar x * conj (ZMod.stdAddChar y) = ZMod.stdAddChar (x - y) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

lemma character_orth (x y : ZMod d) :
    cav (fun k : ZMod d ↦ ZMod.stdAddChar (k*x) * conj (ZMod.stdAddChar (k*y))) =
      if x = y then 1 else 0 := by
  simp_rw [character_mul, ← mul_sub]
  rw [cav, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d), ZMod.card]
  by_cases h : x = y
  · simp [h, NeZero.ne d]
  · simp [h, sub_eq_zero]

abbrev Key (d : ℕ) := ZMod d × ZMod d

def weyl (a : Key d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j ↦ if i = j + a.1 then ZMod.stdAddChar (a.2 * j) else 0

lemma weyl_unit (a : Key d) : (weyl a)ᴴ * weyl a = 1 := by
  ext i j
  simp [weyl, Matrix.mul_apply, Matrix.one_apply]
  split <;> rename_i he
  · subst i
    rw [mul_comm, character_mul, sub_self, AddChar.map_zero_eq_one]
    simp
  · simp [Ne.symm he]

lemma weyl_orth (i j k l : ZMod d) :
    cav (fun a : Key d ↦ weyl a i j * conj (weyl a k l)) =
      if i = k ∧ j = l then (d : ℂ)⁻¹ else 0 := by
  rw [cav_prod_type]
  simp only [weyl, Matrix.of_apply, apply_ite (starRingEnd ℂ), map_zero, ite_mul, mul_ite,
    zero_mul, mul_zero, ← sub_eq_iff_eq_add']
  have h (p : Prop) [Decidable p] (g : ZMod d → ℂ) :
      cav (fun r ↦ if p then g r else 0) = if p then cav g else 0 := by
    by_cases ht : p
    · simp [ht]
    · simp [ht, cav]
  simp_rw [h, character_orth]
  by_cases he : j = l
  · subst l
    by_cases h' : i = k <;> simp [cav, ZMod.card, h']
  · simp [he, cav]

lemma rel_unit (a b : Key d) : ((weyl b)ᴴ * weyl a)ᴴ * ((weyl b)ᴴ * weyl a) = 1 := by
  have hb : weyl b * (weyl b)ᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (weyl_unit b)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc
    (weyl b), hb, Matrix.one_mul, weyl_unit]

lemma rel_orth_fixed (b : Key d) (i j k l : ZMod d) :
    cav (fun a : Key d ↦ ((weyl b)ᴴ * weyl a) i j * conj (((weyl b)ᴴ * weyl a) k l)) =
      if i = k ∧ j = l then (d : ℂ)⁻¹ else 0 := by
  have h (a : Key d) (x y : ZMod d) :
      ((weyl b)ᴴ * weyl a) x y =
        conj (ZMod.stdAddChar (b.2 * x)) * weyl a (x + b.1) y := by
    simp [Matrix.mul_apply, weyl]
    split <;> rename_i he
    · simp [he.symm]
    · simp [Ne.symm he]
  simp_rw [h, map_mul, starRingEnd_self_apply]
  have hv (a : Key d) :
      conj (ZMod.stdAddChar (b.2 * i)) * weyl a (i + b.1) j *
        (ZMod.stdAddChar (b.2 * k) * conj (weyl a (k + b.1) l)) =
      (weyl a (i + b.1) j * conj (weyl a (k + b.1) l)) *
        (ZMod.stdAddChar (b.2 * k) * conj (ZMod.stdAddChar (b.2 * i))) := by ring
  simp_rw [hv]
  rw [cav_mul, weyl_orth]
  simp only [add_left_inj]
  by_cases h : i = k
  · subst k
    rw [character_mul, sub_self, AddChar.map_zero_eq_one, mul_one]
  · simp [h]

end Weyl

section Products

variable {d : ℕ} [NeZero d]
variable {I X N : Type*} [Fintype I] [Fintype X] [Fintype N]

/-- A uniform finite additive table projects to a uniform table on any
selection of distinct keys. -/
lemma cav_surj {R Q : Type*} [Fintype R] [Fintype Q] [AddGroup R] [AddGroup Q]
    (L : R → Q) (hL : ∀ x y, L (x + y) = L x + L y) (hs : Function.Surjective L)
    (f : Q → ℂ) : cav (fun x ↦ f (L x)) = cav f := by
  have h (y : Q) : cav (fun x ↦ f (L x + y)) = cav (fun x ↦ f (L x)) := by
    obtain ⟨z, rfl⟩ := hs y
    simp_rw [← hL]
    unfold cav
    rw [show (∑ x, f (L (x + z))) = ∑ x, f (L x) from
      Equiv.sum_comp (Equiv.addRight z) (fun x ↦ f (L x))]
  have g (x : R) : cav (fun y ↦ f (L x + y)) = cav f := by
    unfold cav
    rw [show (∑ y, f (L x + y)) = ∑ y, f y from Equiv.sum_comp (Equiv.addLeft (L x)) f]
  calc
    _ = cav (fun y ↦ cav (fun x ↦ f (L x + y))) := by simp_rw [h, cav_const]
    _ = cav (fun x ↦ cav (fun y ↦ f (L x + y))) := by
      simp only [cav, ← sum_div, div_div]
      rw [Finset.sum_comm, mul_comm]
    _ = _ := by simp_rw [g, cav_const]

variable [DecidableEq X]

def relative (a b : X) (r : X → Key d) := (weyl (r b))ᴴ * weyl (r a)

lemma relative_orth {a b : X} (h : a ≠ b) (i j k l : ZMod d) :
    cav (fun r : X → Key d ↦ relative a b r i j * conj (relative a b r k l)) =
      if i = k ∧ j = l then (d : ℂ)⁻¹ else 0 := by
  let L := fun r : X → Key d ↦ (r b, r a)
  have hL : Function.Surjective L := by
    rintro ⟨u,v⟩
    exact ⟨fun x ↦ if x = b then u else v, by simp [L, h]⟩
  unfold relative
  rw [cav_surj L (by intros; rfl) hL
      (fun w ↦ ((weyl w.1)ᴴ * weyl w.2) i j * conj (((weyl w.1)ᴴ * weyl w.2) k l)),
    cav_prod_type]
  simp_rw [rel_orth_fixed, cav_const]

variable [DecidableEq I] [DecidableEq N]

def tensor (u : I → Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (I → ZMod d) (I → ZMod d) ℂ :=
  Matrix.of fun i j ↦ ∏ y, u y (i y) (j y)

lemma tensor_unit (u : I → Matrix (ZMod d) (ZMod d) ℂ)
    (h : ∀ y, (u y)ᴴ * u y = 1) : (tensor u)ᴴ * tensor u = 1 := by
  ext i j
  simp only [tensor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_prod, ← prod_mul_distrib]
  have hx (y : I) :
      ∑ k, star (u y k (i y)) * u y k (j y) = if i y = j y then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M ↦ M (i y) (j y)) (h y)
  rw [← Fintype.prod_sum (fun y k ↦ star (u y k (i y)) * u y k (j y))]
  simp only [hx, prod_ite_zero, mem_univ, forall_const, prod_const_one, Matrix.one_apply,
    funext_iff]

/-- The full key space is independent of which positions disagree. -/
def word (f : I → N) (a b : I → X) (r : N → X → Key d) :=
  tensor (fun y ↦ relative (a y) (b y) (r (f y)))

omit [Fintype X] [Fintype N] [DecidableEq X] [DecidableEq N] in
lemma word_unit (f : I → N) (a b : I → X) (r : N → X → Key d) :
    (word f a b r)ᴴ * word f a b r = 1 :=
  tensor_unit _ (fun _ ↦ rel_unit _ _)

lemma word_orth {f : I → N} (hf : Function.Injective f) {a b : I → X}
    (h : ∀ i, a i ≠ b i) (z w : (I → ZMod d) × (I → ZMod d)) :
    cav (fun r : N → X → Key d ↦ word f a b r z.1 z.2 * conj (word f a b r w.1 w.2)) =
      if z = w then ((Fintype.card (I → ZMod d) : ℂ)⁻¹) else 0 := by
  let L := fun r : N → X → Key d ↦ r ∘ f
  let u := fun (y : I) (t : X → Key d) ↦
    relative (a y) (b y) t (z.1 y) (z.2 y) *
      conj (relative (a y) (b y) t (w.1 y) (w.2 y))
  have he : (fun r : N → X → Key d ↦
      word f a b r z.1 z.2 * conj (word f a b r w.1 w.2)) =
      fun r ↦ ∏ y, u y (L r y) := by
    funext r
    simp [word, tensor, L, u, prod_mul_distrib]
  rw [he, cav_surj L (by intros; rfl) hf.surjective_comp_right
    (fun r ↦ ∏ y, u y (r y)), cav_prod u]
  simp only [u, relative_orth (h _), prod_ite_zero, mem_univ, forall_const,
    forall_and, ← funext_iff, ← Prod.ext_iff, prod_const, card_univ, Fintype.card_fun,
    ZMod.card, Nat.cast_pow, inv_pow]

end Products

/-! The combined Gram factors can carry all of the quantum spectator.
Their columns run over a basis of the active Z space and an unrestricted
purification space. In particular they can be formed by stacking the common
letters v, the forgotten registers, and the Gram columns of the E blocks. -/

section Block

variable {H K Z R : Type*} [Fintype H] [Fintype K] [Fintype Z] [Fintype R]

def slice (A : Matrix H (Z × K) ℂ) (i : Z) : Matrix H K ℂ :=
  Matrix.of fun h k ↦ A h (i,k)

lemma hs_slice (A : Matrix H (Z × K) ℂ) : ∑ i, hs (slice A i) = hs A := by
  simp only [hs, slice, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- If U is U_beta^* U_alpha, the coefficient of the (j,i) input block is U i j. -/
def cross (A B : Matrix H (Z × K) ℂ) (U : Matrix Z Z ℂ) :=
  ∑ z : Z × Z, U z.1 z.2 • (slice A z.2 * (slice B z.1)ᴴ)

lemma cross_mul (W : Matrix H H ℂ) (A B : Matrix H (Z × K) ℂ) (U : Matrix Z Z ℂ) :
    W * cross A B U = cross (W * A) B U := by
  have h (z : Z) : W * slice A z = slice (W * A) z := by
    ext i k
    simp [slice, Matrix.mul_apply]
  simp only [cross, Matrix.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, h]

omit [Fintype H] in
lemma cross_kronecker [DecidableEq K] (A B : Matrix H (Z × K) ℂ) (U : Matrix Z Z ℂ) :
    cross A B U = A * (Uᵀ ⊗ₖ (1 : Matrix K K ℂ)) * Bᴴ := by
  ext h l
  simp only [cross, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    slice, Matrix.of_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  refine sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

lemma cross_unit [DecidableEq H] [DecidableEq Z] (A B : Matrix H (Z × K) ℂ)
    (h : (1 - A * Aᴴ).PosSemidef) (U : Matrix Z Z ℂ) (hu : Uᴴ * U = 1) :
    hs (cross A B U) ≤ hs B := by
  classical
  rw [cross_kronecker]
  apply hs_contract
  have hu' : Uᵀ * (Uᵀ)ᴴ = 1 := by
    simpa [Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose] using
      congrArg Matrix.transpose hu
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Aᴴ,
    conjTranspose_kronecker, ← mul_kronecker_mul, hu', conjTranspose_one, Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]
  exact h

lemma cross_mean [DecidableEq Z] (A B : Matrix H (Z × K) ℂ) (U : R → Matrix Z Z ℂ)
    (hu : ∀ i j : Z × Z, cav (fun r ↦ U r i.1 i.2 * conj (U r j.1 j.2)) =
      if i = j then ((Fintype.card Z : ℂ)⁻¹) else 0) :
    avg (fun r ↦ hs (cross A B (U r))) ≤ (Fintype.card Z : ℝ)⁻¹ * (hs A * hs B) := by
  unfold cross
  rw [avg_parseval_matrix (fun r (z : Z × Z) ↦ U r z.1 z.2) ((Fintype.card Z : ℝ)⁻¹)
    (by simpa using hu)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum (s := (univ : Finset (Z × Z))) (fun z _ ↦
    hs_mul_le (slice A z.2) (slice B z.1))).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, hs_slice, ← Finset.mul_sum, hs_slice]

/-- Both bounds apply to the same block and the same reference spectrum.
Only the Gram order, a trace cap and the actual unitary moments are used. -/
theorem two_bounds [DecidableEq H] [DecidableEq Z] [Nonempty R]
    (p : H → ℝ) (hp : ∀ i, 0 ≤ p i) (A B : Matrix H (Z × K) ℂ)
    (ha : (ref p - A * Aᴴ).PosSemidef) (hb : hs B ≤ 1)
    (U : R → Matrix Z Z ℂ) (hi : ∀ r, (U r)ᴴ * U r = 1)
    (hu : ∀ i j : Z × Z, cav (fun r ↦ U r i.1 i.2 * conj (U r j.1 j.2)) =
      if i = j then ((Fintype.card Z : ℂ)⁻¹) else 0) :
    avg (fun r ↦ hs (white p * cross A B (U r))) ≤
      min 1 ((Fintype.card H : ℝ) / (Fintype.card Z : ℝ)) := by
  have hc := white_contract p hp A ha
  simp_rw [cross_mul]
  refine le_min ?_ ?_
  · exact (avg_mono fun r ↦ (cross_unit _ _ hc _ (hi r)).trans hb).trans_eq (avg_const _)
  · refine (cross_mean _ _ _ hu).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (hs_nonneg _) hb).trans (hs_dim _ hc)) (by positivity)

end Block

/-! The characters are indexed by the disagreement set and its ordered pairs.
The empty set occurs once. All agreeing extensions have already been grouped. -/

section Phases

variable {N X : Type*} [DecidableEq N] [DecidableEq X]

abbrev Letters (X : Type*) (S : Finset N) :=
  {ab : (S → X) × (S → X) // ∀ i, ab.1 i ≠ ab.2 i}

abbrev Mask (N X : Type*) := Σ S : Finset N, Letters X S

def charge (z : Mask N X) (u : N × X) : ZMod 4 :=
  if h : u.1 ∈ z.1 then
    if u.2 = z.2.val.1 ⟨u.1, h⟩ then 1 else
    if u.2 = z.2.val.2 ⟨u.1, h⟩ then -1 else 0
  else 0

lemma charge_mem (z : Mask N X) (i : N) :
    i ∈ z.1 ↔ ∃ x, charge z (i,x) = 1 := by
  by_cases h : i ∈ z.1
  · exact ⟨fun _ ↦ ⟨z.2.val.1 ⟨i,h⟩, by simp [charge,h]⟩, fun _ ↦ h⟩
  · simp [charge,h,show (0 : ZMod 4) ≠ 1 by decide]

lemma charge_pos (z : Mask N X) (i : z.1) (x : X) :
    charge z (i,x) = 1 ↔ x = z.2.val.1 i := by
  by_cases ha : x = z.2.val.1 i
  · simp [charge,i.property,ha]
  · by_cases hb : x = z.2.val.2 i <;>
      simp [charge,i.property,ha,hb, show (-1 : ZMod 4) ≠ 1 by decide,
        show (0 : ZMod 4) ≠ 1 by decide]

lemma charge_neg (z : Mask N X) (i : z.1) (x : X) :
    charge z (i,x) = -1 ↔ x = z.2.val.2 i := by
  by_cases ha : x = z.2.val.1 i
  · subst x
    simp [charge,i.property,z.2.property i, show (1 : ZMod 4) ≠ -1 by decide]
  · by_cases hb : x = z.2.val.2 i <;>
      simp [charge,i.property,ha,hb,(z.2.property i).symm,show (1 : ZMod 4) ≠ 0 by decide]

lemma charge_injective : Function.Injective (charge (N := N) (X := X)) := by
  intro z w h
  have he : z.1 = w.1 := by
    ext i
    rw [charge_mem, h, ← charge_mem]
  rcases z with ⟨S,a⟩
  rcases w with ⟨T,b⟩
  change S = T at he
  subst T
  congr 1
  apply Subtype.ext
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · exact (charge_pos ⟨S,b⟩ i _).mp (by rw [← h]; exact (charge_pos ⟨S,a⟩ i _).mpr rfl)
  · exact (charge_neg ⟨S,b⟩ i _).mp (by rw [← h]; exact (charge_neg ⟨S,a⟩ i _).mpr rfl)

variable [Fintype N] [Fintype X]

def phase (t : N × X → ZMod 4) (z : Mask N X) :=
  ∏ u, ZMod.stdAddChar (t u * charge z u)

lemma phase_eq (t : N × X → ZMod 4) (z : Mask N X) :
    phase t z = ∏ i : z.1, ZMod.stdAddChar (t (i,z.2.val.1 i)) *
      conj (ZMod.stdAddChar (t (i,z.2.val.2 i))) := by
  unfold phase
  rw [Fintype.prod_prod_type]
  let g := fun i : N ↦ ∏ x : X, ZMod.stdAddChar (t (i,x) * charge z (i,x))
  rw [← prod_subset (subset_univ z.1) (f := g) (by
    intro i _ hi
    simp [g, charge, hi]), prod_subtype z.1 (fun _ ↦ Iff.rfl) g]
  refine prod_congr rfl fun i _ ↦ ?_
  have hx (x : X) : ZMod.stdAddChar (t (i,x) * charge z (i,x)) =
      (if x = z.2.val.1 i then ZMod.stdAddChar (t (i,x)) else 1) *
      (if x = z.2.val.2 i then conj (ZMod.stdAddChar (t (i,x))) else 1) := by
    by_cases ha : x = z.2.val.1 i
    · subst x
      simp [charge, i.property, z.2.property i]
    · by_cases hb : x = z.2.val.2 i <;>
        simp [charge, i.property, ha, hb, (z.2.property i).symm, AddChar.map_neg_eq_conj]
  unfold g
  simp_rw [hx, prod_mul_distrib]
  simp

lemma phase_orth (z w : Mask N X) :
    cav (fun t : N × X → ZMod 4 ↦ phase t z * conj (phase t w)) =
      if z = w then (1 : ℂ) else 0 := by
  simp only [phase, map_prod, ← prod_mul_distrib]
  rw [cav_prod (fun u k ↦ ZMod.stdAddChar (k * charge z u) *
    conj (ZMod.stdAddChar (k * charge w u)))]
  simp only [character_orth, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, ← funext_iff, charge_injective.eq_iff]

lemma phase_parseval {H : Type*} [Fintype H] (W : Matrix H H ℂ)
    (T : Mask N X → Matrix H H ℂ) :
    avg (fun t : N × X → ZMod 4 ↦ hs (W * ∑ z, phase t z • T z)) =
      ∑ z, hs (W * T z) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul]
  simpa using avg_parseval_matrix phase 1 (by simpa using (phase_orth (N := N) (X := X)))
    (fun z ↦ W * T z)

end Phases

/-! Interpolation and the sum over all disagreement sets. -/

section Total

variable {N X H : Type*} [Fintype N] [Fintype X] [Fintype H] [Nonempty H]
  [DecidableEq N] [DecidableEq X] [DecidableEq H] {d : ℕ} [NeZero d]

lemma interpolate (x s : ℝ) (hx : 0 < x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    min 1 x ≤ x ^ s := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    simpa using Real.rpow_le_rpow_of_exponent_ge hx h hs'
  · exact (min_le_left _ _).trans (Real.one_le_rpow h hs)

omit [Fintype N] in
lemma count_letters (S : Finset N) :
    Fintype.card (Letters X S) ≤ (Fintype.card X ^ 2) ^ S.card := by
  refine (Fintype.card_subtype_le _).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ← sq, ← pow_mul,
    ← pow_mul, Nat.mul_comm S.card]

lemma sum_masks (q : Mask N X → ℝ) (C v : ℝ) (hC : 0 ≤ C) (hv : 0 ≤ v)
    (h : ∀ z, q z ≤ C * v ^ z.1.card) :
    ∑ z, q z ≤ C * (1 + (Fintype.card X : ℝ) ^ 2 * v) ^ Fintype.card N := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ C * ∑ S : Finset N, ∏ _i ∈ S, (Fintype.card X : ℝ) ^ 2 * v := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun S _ ↦ ?_
      refine (sum_le_card_nsmul univ (fun ab ↦ q ⟨S,ab⟩) (C * v ^ S.card)
        (fun ab _ ↦ h ⟨S,ab⟩)).trans ?_
      rw [card_univ, nsmul_eq_mul, prod_const, mul_pow, mul_left_comm _ C]
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_letters (X := X) S)
        (pow_nonneg hv _)
    _ = _ := by
      congr 1
      have h := Finset.prod_one_add (f := fun _ : N ↦ (Fintype.card X : ℝ) ^ 2 * v) univ
      rw [powerset_univ] at h
      refine h.symm.trans ?_
      rw [prod_const, card_univ]

variable {K : Mask N X → Type*} [∀ z, Fintype (K z)]

abbrev Factors (H : Type*) (K : Mask N X → Type*) (d : ℕ) :=
  (z : Mask N X) → Matrix H ((z.1 → ZMod d) × K z) ℂ

def mixed (A B : Factors H K d) (r : N → X → Key d) (z : Mask N X) :=
  cross (A z) (B z) (word (fun i : z.1 ↦ (i : N)) z.2.val.1 z.2.val.2 r)

def state (A B : Factors H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :=
  ∑ z, phase t z • mixed A B r z

/-- A common reference for all masks. The empty mask can be the diagonal
state itself, with A = B any Gram factor. The bound is independent of K. -/
theorem collision (p : H → ℝ) (hp : ∀ i, 0 ≤ p i) (A B : Factors H K d)
    (ha : ∀ z, (ref p - A z * (A z)ᴴ).PosSemidef) (hb : ∀ z, hs (B z) ≤ 1)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    avg (fun r ↦ avg (fun t ↦ hs (white p * state A B r t))) ≤
      (Fintype.card H : ℝ) ^ s *
      (1 + (Fintype.card X : ℝ) ^ 2 * (d : ℝ) ^ (-s)) ^ Fintype.card N := by
  unfold state
  simp_rw [phase_parseval, avg_sum]
  apply sum_masks _ _ _ (by positivity) (by positivity)
  intro z
  let U := word (fun i : z.1 ↦ (i : N)) z.2.val.1 z.2.val.2 (d := d)
  have hi : ∀ r, (U r)ᴴ * U r = 1 := fun r ↦ word_unit _ _ _ r
  have h := two_bounds p hp (A z) (B z) (ha z) (hb z) U hi
    (word_orth Subtype.val_injective z.2.property)
  refine h.trans ((interpolate _ _ (by positivity) hs0 hs1).trans_eq ?_)
  rw [Real.div_rpow (by positivity) (by positivity), Fintype.card_fun, Fintype.card_coe,
    ZMod.card, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm
    (z.1.card : ℝ), Real.rpow_mul_natCast (by positivity), div_eq_mul_inv,
    Real.rpow_neg (by positivity), inv_pow]

end Total

/-! A single Gram matrix for a joint input, before decomposing it into
disagreement patterns. The column space K includes output registers discarded
in the environment marginal and any purifying system for the input. -/

section Gram

variable {N X H K : Type*} [DecidableEq N] [DecidableEq X] {d : ℕ} [NeZero d]

abbrev Outside (S : Finset N) := {i : N // i ∉ S}

def splice {Y : Type*} {S : Finset N} (a : S → Y) (v : Outside S → Y) : N → Y :=
  (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ ↦ Y)).symm (a,v)

lemma splice_in {Y : Type*} {S : Finset N} (a : S → Y) (v : Outside S → Y) (i : S) :
    splice a v i = a i := by
  simp [splice, i.property]

lemma splice_out {Y : Type*} {S : Finset N} (a : S → Y) (v : Outside S → Y) (i : Outside S) :
    splice a v i = v i := by
  simp [splice, i.property]

lemma splice_inj {Y : Type*} {S : Finset N} (a : S → Y) : Function.Injective (splice a) := by
  intro v w h
  funext i
  simpa only [splice_out] using congrFun h (i : N)

abbrev Completion (N X : Type*) [DecidableEq N] :=
  Σ z : Mask N X, Outside z.1 → X

def joinPair (w : Completion N X) : (N → X) × (N → X) :=
  (splice w.1.2.val.1 w.2, splice w.1.2.val.2 w.2)

omit [DecidableEq X] in
lemma joinPair_mem (w : Completion N X) (i : N) :
    i ∈ w.1.1 ↔ (joinPair w).1 i ≠ (joinPair w).2 i := by
  by_cases h : i ∈ w.1.1
  · simp [joinPair, splice, h, w.1.2.property ⟨i,h⟩]
  · simp [joinPair, splice, h]

omit [DecidableEq X] in
lemma joinPair_injective : Function.Injective (joinPair (N := N) (X := X)) := by
  intro v w hv
  have he : v.1.1 = w.1.1 := by
    ext i
    rw [joinPair_mem, hv, ← joinPair_mem]
  rcases v with ⟨⟨S,⟨⟨a,b⟩,h⟩⟩,u⟩
  rcases w with ⟨⟨T,⟨⟨a',b'⟩,h'⟩⟩,u'⟩
  change S = T at he
  subst T
  change (splice a u, splice b u) = (splice a' u', splice b' u') at hv
  have ha : a = a' := funext fun i ↦ by
    simpa only [splice_in] using congrFun (congrArg Prod.fst hv) (i : N)
  have hb : b = b' := funext fun i ↦ by
    simpa only [splice_in] using congrFun (congrArg Prod.snd hv) (i : N)
  subst a' b'
  have hu := splice_inj a (congrArg Prod.fst hv)
  subst u'
  rfl

variable [Fintype N]

lemma joinPair_surjective : Function.Surjective (joinPair (N := N) (X := X)) := by
  rintro ⟨a,b⟩
  let S := univ.filter (fun i ↦ a i ≠ b i)
  let z : Letters X S := ⟨(fun i ↦ a i, fun i ↦ b i),fun i ↦ (mem_filter.mp i.property).2⟩
  refine ⟨⟨⟨S,z⟩,fun i ↦ a i⟩,?_⟩
  ext i
  · simp [joinPair, z, splice]
  · by_cases hi : i ∈ S
    · simp [joinPair, z, splice, hi]
    · have he : a i = b i := by simpa [S] using hi
      simp [joinPair, z, splice, hi, he]

def completionEquiv : Completion N X ≃ (N → X) × (N → X) :=
  Equiv.ofBijective joinPair ⟨joinPair_injective,joinPair_surjective⟩

abbrev Full (N X H K : Type*) (d : ℕ) :=
  (N → X) → Matrix H ((N → ZMod d) × K) ℂ

abbrev Residual (K X : Type*) (d : ℕ) (S : Finset N) :=
  (Outside S → X) × (Outside S → ZMod d) × K

def cluster (C : Full N X H K d) {S : Finset N} (a : S → X) :
    Matrix H ((S → ZMod d) × Residual K X d S) ℂ :=
  Matrix.of fun i z ↦ C (splice a z.2.1) i (splice z.1 z.2.2.1, z.2.2.2)

variable [Fintype X] [Fintype H] [Fintype K]

omit [DecidableEq X] [Fintype H] in
lemma cluster_diag (C : Full N X H K d) {S : Finset N} (a : S → X) :
    cluster C a * (cluster C a)ᴴ =
      ∑ v, C (splice a v) * (C (splice a v))ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, cluster,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ ↦ ZMod d)
  rw [← Equiv.sum_comp e.symm
    (fun z ↦ ∑ k, C (splice a v) i (z,k) * star (C (splice a v) j (z,k))),
    Fintype.sum_prod_type]
  rfl

def marginal (C : Full N X H K d) := ∑ a, C a * (C a)ᴴ

lemma cluster_dom (C : Full N X H K d) {S : Finset N} (a : S → X) :
    (marginal C - cluster C a * (cluster C a)ᴴ).PosSemidef := by
  rw [cluster_diag, marginal, ← sum_image (f := fun x ↦ C x * (C x)ᴴ) (splice_inj a).injOn]
  rw [← sum_sdiff (subset_univ (univ.image (splice a))) (f := fun x ↦ C x * (C x)ᴴ),
    add_sub_cancel_right]
  refine Matrix.posSemidef_sum _ fun x _ ↦ ?_
  simpa using posSemidef_conjTranspose_mul_self (C x)ᴴ

lemma cluster_trace (C : Full N X H K d) (h : (marginal C).trace.re ≤ 1)
    {S : Finset N} (a : S → X) : hs (cluster C a) ≤ 1 := by
  have hp := (Complex.nonneg_iff.mp (cluster_dom C a).trace_nonneg).1
  rw [trace_sub, Complex.sub_re, hs_trace_re, sub_nonneg] at hp
  exact hp.trans h

end Gram

section Reorder

variable {N X H K : Type*} [Fintype N] [DecidableEq N] {d : ℕ} [NeZero d]

lemma split_word (S : Finset N) (a b : S → X) (v : Outside S → X)
    (r : N → X → Key d) (i j : S → ZMod d) (u w : Outside S → ZMod d) :
    word id (splice a v) (splice b v) r (splice i u) (splice j w) =
      word Subtype.val a b r i j * (if u = w then 1 else 0) := by
  simp only [word, tensor, Matrix.of_apply, id_eq]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
  congr 1
  · refine prod_congr (by ext; simp) fun k _ ↦ ?_
    simp only [splice_in]
  · have h (k : Outside S) :
        relative (splice a v k) (splice b v k) (r k) (splice i u k) (splice j w k) =
        if u k = w k then 1 else 0 := by
      simp only [splice_out, relative, weyl_unit, Matrix.one_apply]
    simp only [h, prod_ite_zero, mem_univ, forall_const, prod_const_one, ← funext_iff]

variable [Fintype X] [DecidableEq X]

def phaseWord (t : N × X → ZMod 4) (a b : N → X) :=
  ∏ i, ZMod.stdAddChar (t (i,a i)) * conj (ZMod.stdAddChar (t (i,b i)))

lemma split_phase (t : N × X → ZMod 4) (w : Completion N X) :
    phaseWord t (joinPair w).1 (joinPair w).2 = phase t w.1 := by
  rw [phase_eq, phaseWord, ← Fintype.prod_subtype_mul_prod_subtype (· ∈ w.1.1)]
  simp only [joinPair, splice_in, splice_out, character_mul, sub_self,
    AddChar.map_zero_eq_one, prod_const_one, mul_one]
  exact prod_congr (by ext; simp) (fun _ _ ↦ rfl)

variable [Fintype K]

omit [DecidableEq X] in
lemma clustered_slice (C : Full N X H K d) (S : Finset N) (a b : S → X)
    (i j : S → ZMod d) :
    slice (cluster C a) j * (slice (cluster C b) i)ᴴ =
      ∑ v : Outside S → X, ∑ w : Outside S → ZMod d,
        slice (C (splice a v)) (splice j w) * (slice (C (splice b v)) (splice i w))ᴴ := by
  ext l k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, slice, cluster, Matrix.of_apply]

omit [Fintype X] [DecidableEq X] in
lemma cross_split (S : Finset N) (a b : S → X) (v : Outside S → X)
    (r : N → X → Key d) (A B : Matrix H ((N → ZMod d) × K) ℂ) :
    cross A B (word id (splice a v) (splice b v) r) =
      ∑ z : (S → ZMod d) × (S → ZMod d), word Subtype.val a b r z.1 z.2 •
        (∑ w : Outside S → ZMod d, slice A (splice z.2 w) * (slice B (splice z.1 w))ᴴ) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ ↦ ZMod d)
  rw [cross, ← Equiv.sum_comp (Equiv.prodCongr e.symm e.symm), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Equiv.prodCongr_apply]
  change (∑ i : S → ZMod d, ∑ u : Outside S → ZMod d, ∑ j : S → ZMod d,
    ∑ w : Outside S → ZMod d,
    word id (splice a v) (splice b v) r (splice i u) (splice j w) •
      (slice A (splice j w) * (slice B (splice i u))ᴴ)) = _
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [split_word, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_ite_eq,
    mem_univ, ite_true, Finset.smul_sum]

omit [DecidableEq X] in
lemma cross_cluster (C : Full N X H K d) (z : Mask N X) (r : N → X → Key d) :
    ∑ v : Outside z.1 → X, cross (C (splice z.2.val.1 v)) (C (splice z.2.val.2 v))
      (word id (splice z.2.val.1 v) (splice z.2.val.2 v) r) =
    cross (cluster C z.2.val.1) (cluster C z.2.val.2)
      (word Subtype.val z.2.val.1 z.2.val.2 r) := by
  simp_rw [cross_split]
  rw [Finset.sum_comm, cross]
  simp only [clustered_slice, Finset.smul_sum]

def first (C : Full N X H K d) : Factors H (fun z : Mask N X ↦ Residual K X d z.1) d :=
  fun z ↦ cluster C z.2.val.1

def second (C : Full N X H K d) : Factors H (fun z : Mask N X ↦ Residual K X d z.1) d :=
  fun z ↦ cluster C z.2.val.2

def expanded (C : Full N X H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :=
  ∑ ab : (N → X) × (N → X), phaseWord t ab.1 ab.2 •
    cross (C ab.1) (C ab.2) (word id ab.1 ab.2 r)

lemma regroup (C : Full N X H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :
    expanded C r t = state (first C) (second C) r t := by
  rw [expanded, ← Equiv.sum_comp (completionEquiv (N := N) (X := X)), Fintype.sum_sigma]
  unfold state
  refine sum_congr rfl fun z _ ↦ ?_
  change (∑ v : Outside z.1 → X, phaseWord t (joinPair ⟨z,v⟩).1 (joinPair ⟨z,v⟩).2 •
    cross (C (joinPair ⟨z,v⟩).1) (C (joinPair ⟨z,v⟩).2)
      (word id (joinPair ⟨z,v⟩).1 (joinPair ⟨z,v⟩).2 r)) = _
  simp_rw [split_phase, ← Finset.smul_sum]
  congr 1
  exact cross_cluster C z r

end Reorder

section Environment

variable {N X H K : Type*} [Fintype N] [DecidableEq N] {d : ℕ} [NeZero d]

def applied (r : N → X → Key d) (a : N → X) :=
  tensor (fun i ↦ weyl (r i (a i)))

def ph (t : N × X → ZMod 4) (a : N → X) :=
  ∏ i, ZMod.stdAddChar (t (i,a i))

lemma relative_applied (a b : N → X) (r : N → X → Key d) :
    (applied r b)ᴴ * applied r a = word id a b r := by
  ext i j
  simp only [applied, word, tensor, id_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_prod, ← prod_mul_distrib, relative]
  rw [Fintype.prod_sum]

variable [Fintype K] [DecidableEq K]

def rotate (C : Full N X H K d) (r : N → X → Key d) (a : N → X) :=
  C a * ((applied r a)ᵀ ⊗ₖ (1 : Matrix K K ℂ))

lemma rotate_pair (C : Full N X H K d) (r : N → X → Key d) (a b : N → X) :
    rotate C r a * (rotate C r b)ᴴ =
      cross (C a) (C b) (word id a b r) := by
  rw [cross_kronecker, ← relative_applied, Matrix.transpose_mul]
  unfold rotate
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (C a), ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose]

variable [Fintype X] [DecidableEq X]

/-- Apply the controlled product Weyl keys and fourth-root phases to a
purified input, keeping the environments as rows. -/
def amplitude (C : Full N X H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :=
  ∑ a, ph t a • rotate C r a

def environment (C : Full N X H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :=
  amplitude C r t * (amplitude C r t)ᴴ

omit [DecidableEq X] in
lemma environment_expanded (C : Full N X H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :
    environment C r t = expanded C r t := by
  have h (a b : N → X) : star (ph t b) * ph t a = phaseWord t a b := by
    rw [mul_comm]
    simp [ph, phaseWord, prod_mul_distrib]
  rw [environment, amplitude, conjTranspose_sum, expanded, Fintype.sum_prod_type,
    Matrix.sum_mul]
  simp only [Matrix.mul_sum, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h, rotate_pair]

variable [Fintype H] [DecidableEq H] [Nonempty H]

omit [Nonempty H] in
lemma trace_pow (p : H → ℝ) (hp : ∀ i, 0 ≤ p i)
    (C : Full N X H K d) (r : N → X → Key d) (t : N × X → ZMod 4) :
    ((environment C r t)^2 * pinv p).trace.re =
      hs (white p * state (first C) (second C) r t) := by
  have hh : (environment C r t)ᴴ = environment C r t :=
    isHermitian_mul_conjTranspose_self _
  rw [← regroup, ← environment_expanded, sq,
    show (environment C r t * environment C r t * pinv p).trace =
      (hs (white p * environment C r t) : ℂ) by rw [hs_white_trace _ hp, hh],
    Complex.ofReal_re]

/-- Environment collision inequality in a single eigenbasis of the total
marginal. C is arbitrary, even when its purifying dimension depends on n.
The spectral hypothesis allows zero eigenvalues. -/
theorem diagonal_collision (C : Full N X H K d) (p : H → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h : (marginal C).trace.re ≤ 1)
    (he : marginal C = ref p) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    avg (fun r ↦ avg (fun t ↦ ((environment C r t)^2 * pinv p).trace.re)) ≤
      (Fintype.card H : ℝ) ^ s *
      (1 + (Fintype.card X : ℝ) ^ 2 * (d : ℝ) ^ (-s)) ^ Fintype.card N := by
  simp_rw [trace_pow p hp]
  exact collision p hp (first C) (second C)
    (fun z ↦ by rw [← he]; exact cluster_dom C z.2.val.1)
    (fun z ↦ cluster_trace C h z.2.val.2) s hs0 hs1

end Environment

section Spectral

variable {N X H K : Type*} [Fintype N] [DecidableEq N] [Fintype X] [Fintype K]
  [Fintype H] [DecidableEq H] {d : ℕ} [NeZero d]

def basisChange (V : Matrix H H ℂ) (C : Full N X H K d) : Full N X H K d :=
  fun a ↦ V * C a

omit [DecidableEq H] in
lemma marginal_change (V : Matrix H H ℂ) (C : Full N X H K d) :
    marginal (basisChange V C) = V * marginal C * Vᴴ := by
  simp only [marginal, basisChange, Matrix.mul_sum, Matrix.sum_mul,
    conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq H] in
lemma marginal_pos (C : Full N X H K d) : (marginal C).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ ↦ posSemidef_self_mul_conjTranspose _

def spectralInverse (M : Matrix H H ℂ) (hM : M.IsHermitian) : Matrix H H ℂ :=
  let U : Matrix H H ℂ := hM.eigenvectorUnitary
  U * pinv hM.eigenvalues * Uᴴ

lemma spectral_diag {M : Matrix H H ℂ} (hM : M.IsHermitian) :
    let U : Matrix H H ℂ := hM.eigenvectorUnitary
    Uᴴ * M * U = ref hM.eigenvalues := by
  have h := hM.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h
  exact h

lemma spectral_trace (U T P : Matrix H H ℂ) (hu : U * Uᴴ = 1) :
    ((Uᴴ * T * U) ^ 2 * P).trace = (T^2 * (U * P * Uᴴ)).trace := by
  rw [sq, sq, ← Matrix.mul_assoc _ (Uᴴ * T), ← Matrix.mul_assoc _ Uᴴ,
    Matrix.mul_assoc _ U Uᴴ, hu, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable [DecidableEq K] [DecidableEq X]

omit [DecidableEq H] [DecidableEq X] in
lemma environment_change (V : Matrix H H ℂ) (C : Full N X H K d)
    (r : N → X → Key d) (t : N × X → ZMod 4) :
    environment (basisChange V C) r t = V * environment C r t * Vᴴ := by
  have h : amplitude (basisChange V C) r t = V * amplitude C r t := by
    simp only [amplitude, rotate, basisChange, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_assoc]
  rw [environment, environment, h, conjTranspose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- The full collision bound for any joint Gram input in any basis. Neither
the support rank nor the dimension of K occurs in the conclusion. -/
theorem environment_collision [Nonempty H] (C : Full N X H K d)
    (h : (marginal C).trace.re ≤ 1) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    avg (fun r ↦ avg (fun t ↦ ((environment C r t)^2 *
      spectralInverse (marginal C) (marginal_pos C).isHermitian).trace.re)) ≤
      (Fintype.card H : ℝ) ^ s *
      (1 + (Fintype.card X : ℝ) ^ 2 * (d : ℝ) ^ (-s)) ^ Fintype.card N := by
  let hm := (marginal_pos C).isHermitian
  let U : Matrix H H ℂ := hm.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self hm.eigenvectorUnitary
  have ht : (marginal (basisChange Uᴴ C)).trace.re ≤ 1 := by
    rw [marginal_change, conjTranspose_conjTranspose, trace_mul_cycle, hu, Matrix.one_mul]
    exact h
  have he : marginal (basisChange Uᴴ C) = ref hm.eigenvalues := by
    rw [marginal_change, conjTranspose_conjTranspose]
    exact spectral_diag hm
  have hb := diagonal_collision (basisChange Uᴴ C) hm.eigenvalues
    (marginal_pos C).eigenvalues_nonneg ht he s hs0 hs1
  simp_rw [environment_change, conjTranspose_conjTranspose, spectral_trace U _ _ hu] at hb
  exact hb

end Spectral

section Mean

variable {N X H K : Type*} [Fintype N] [DecidableEq N] [Fintype X] [DecidableEq X]
  [Fintype K] [DecidableEq K] {d : ℕ} [NeZero d]

lemma phase_average (a b : N → X) :
    cav (fun t ↦ phaseWord t a b) = if a = b then 1 else 0 := by
  let w := (completionEquiv (N := N) (X := X)).symm (a,b)
  have hw : joinPair w = (a,b) := completionEquiv.apply_symm_apply _
  have h (t : N × X → ZMod 4) : phaseWord t a b = phase t w.1 := by
    simpa only [hw] using split_phase t w
  simp_rw [h]
  have he : w.1.1 = ∅ ↔ a = b := by
    have hg (i : N) : i ∈ w.1.1 ↔ a i ≠ b i := by
      simpa only [hw] using joinPair_mem w i
    simp [Finset.ext_iff, hg, funext_iff]
  have hv (x : ZMod 4) :
      cav (fun k : ZMod 4 ↦ ZMod.stdAddChar (k * x)) = if x = 0 then 1 else 0 := by
    simpa using character_orth x 0
  unfold phase
  rw [cav_prod (fun u k ↦ ZMod.stdAddChar (k * charge w.1 u))]
  simp only [hv, prod_ite_zero, mem_univ, forall_const, prod_const_one]
  have hk : (∀ u, charge w.1 u = 0) ↔ a = b := by
    rw [← he]
    constructor
    · intro hx
      ext i
      simp [charge_mem, hx, show (0 : ZMod 4) ≠ 1 by decide]
    · intro hx u
      have hn : u.1 ∉ w.1.1 := by rw [hx]; simp
      simp [charge, hn]
  simp only [hk]

omit [DecidableEq X] [Fintype X] in
lemma cross_diag (C : Full N X H K d) (r : N → X → Key d) (a : N → X) :
    cross (C a) (C a) (word id a a r) = C a * (C a)ᴴ := by
  have hu : (applied r a)ᴴ * applied r a = 1 := tensor_unit _ (fun _ ↦ weyl_unit _)
  rw [← relative_applied, hu, cross_kronecker, transpose_one, one_kronecker_one,
    Matrix.mul_one]

lemma environment_mean_entry (C : Full N X H K d) (r : N → X → Key d) (i j : H) :
    cav (fun t ↦ environment C r t i j) = marginal C i j := by
  simp only [environment_expanded, expanded, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, cav_sum, cav_mul, phase_average, Fintype.sum_prod_type,
    ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true, cross_diag, marginal]

lemma environment_sum (C : Full N X H K d) (r : N → X → Key d) :
    ∑ t, environment C r t = (Fintype.card (N × X → ZMod 4) : ℂ) • marginal C := by
  ext i j
  have h := environment_mean_entry C r i j
  rw [cav, div_eq_iff (by exact_mod_cast Fintype.card_pos.ne')] at h
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, h, mul_comm]

variable [Fintype H]

/-- Kernel inclusion is the support condition used for the entropy inequality. -/
theorem environment_support (C : Full N X H K d)
    (r : N → X → Key d) (t : N × X → ZMod 4)
    (x : H → ℂ) (hx : marginal C *ᵥ x = 0) : environment C r t *ᵥ x = 0 := by
  have hp (u : N × X → ZMod 4) : (environment C r u).PosSemidef :=
    posSemidef_self_mul_conjTranspose _
  have he : ∑ u, star x ⬝ᵥ (environment C r u *ᵥ x) = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, environment_sum,
      Matrix.smul_mulVec, hx, smul_zero, dotProduct_zero]
  exact (hp t).dotProduct_mulVec_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun u _ ↦ (hp u).dotProduct_mulVec_nonneg x)).mp he t
      (mem_univ _))

omit [DecidableEq X] in
/-- For the physical amplitude the following trace orthogonality is immediate
from orthogonality of the prepared vectors for distinct letters. It is needed
for branch normalization, but was not assumed for the collision estimate. -/
lemma environment_trace (C : Full N X H K d)
    (ho : ∀ a b, a ≠ b → ∀ i j, (slice (C a) i * (slice (C b) j)ᴴ).trace = 0)
    (r : N → X → Key d) (t : N × X → ZMod 4) :
    (environment C r t).trace = (marginal C).trace := by
  rw [environment_expanded, expanded, Fintype.sum_prod_type, marginal,
    Matrix.trace_sum, Matrix.trace_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.trace_sum, Finset.sum_eq_single a]
  · have h : phaseWord t a a = 1 := by
      simp [phaseWord, character_mul]
    rw [h, one_smul, cross_diag]
  · intro b _ hb
    simp only [Matrix.trace_smul, cross, Matrix.trace_sum, ho a b hb.symm,
      smul_zero, sum_const_zero]
  · exact fun ha ↦ (ha (mem_univ _)).elim

end Mean

/-! Specialization to tensoring an arbitrary purified input with a vector
prepared from the entire word. No product condition on the input is imposed. -/

section Preparation

variable {N X H O P : Type*} [Fintype N] [DecidableEq N] [Fintype X]
  [Fintype H] [Fintype O] [Fintype P] {d : ℕ} [NeZero d]

/-- psi contains the environment (rows) and the other output systems (columns).
F is the purified input with word, Z and reference indices. -/
def prepare (psi : (N → X) → Matrix H O ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) : Full N X H (O × P) d :=
  fun a ↦ Matrix.of fun h z ↦ psi a h z.2.1 * F a z.1 z.2.2

omit [Fintype X] [Fintype H] [Fintype N] [DecidableEq N] [NeZero d] in
lemma prepare_slice (psi : (N → X) → Matrix H O ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (a b : N → X) (i j : N → ZMod d) :
    slice (prepare psi F a) i * (slice (prepare psi F b) j)ᴴ =
      (F a * (F b)ᴴ) i j • (psi a * (psi b)ᴴ) := by
  ext h l
  simp only [slice, prepare, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type, star_mul]
  rw [mul_comm, Finset.sum_mul_sum]
  refine sum_congr rfl fun o _ ↦ sum_congr rfl fun p _ ↦ ?_
  ring

omit [Fintype H] in
lemma prepared_marginal (psi : (N → X) → Matrix H O ℂ)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) :
    marginal (prepare psi F) = ∑ a, (hs (F a) : ℂ) • (psi a * (psi a)ᴴ) := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [hs_trace, Matrix.trace, Finset.sum_smul]
  have h := prepare_slice psi F a a
  simp only [Matrix.diag_apply, ← h]
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, slice, Matrix.of_apply,
    Matrix.conjTranspose_apply, Matrix.sum_apply]

theorem prepared_trace [DecidableEq X] [DecidableEq O] [DecidableEq P]
    (psi : (N → X) → Matrix H O ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1)
    (r : N → X → Key d) (t : N × X → ZMod 4) :
    (environment (prepare psi F) r t).trace = 1 := by
  rw [environment_trace, prepared_marginal, Matrix.trace_sum]
  · simp [Matrix.trace_smul, hpsi, ← Complex.ofReal_sum, hf]
  · intro a b hab i j
    simp [prepare_slice, Matrix.trace_smul, hpsi, hab]

/-- Q14, immediately before the two scalar Jensen inequalities. The labels
r and t are independent uniform full tables. The trace for each fixed pair of
tables is one by prepared_trace. The joint input F may be chosen anew at each
block length. The exponent is real and can be chosen uniformly in that length. -/
theorem q14 [DecidableEq X] [DecidableEq O] [DecidableEq P] [DecidableEq H] [Nonempty H]
    (psi : (N → X) → Matrix H O ℂ)
    (hpsi : ∀ a b, (psi a * (psi b)ᴴ).trace = if a = b then 1 else 0)
    (F : (N → X) → Matrix (N → ZMod d) P ℂ) (hf : ∑ a, hs (F a) = 1)
    (e : ℕ) (he : Fintype.card H = e ^ Fintype.card N)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let C := prepare psi F
    let inv := spectralInverse (marginal C) (marginal_pos C).isHermitian
    avg (fun r ↦ avg (fun t ↦ ((environment C r t)^2 * inv).trace.re)) ≤
      (e : ℝ) ^ (s * (Fintype.card N : ℝ)) *
      (1 + (Fintype.card X : ℝ) ^ 2 * (d : ℝ) ^ (-s)) ^ Fintype.card N := by
  have ht : (marginal (prepare psi F)).trace = 1 := by
    rw [prepared_marginal, Matrix.trace_sum]
    simp [Matrix.trace_smul, hpsi, ← Complex.ofReal_sum, hf]
  have hb := environment_collision (prepare psi F) (by simp [ht]) s hs0 hs1
  rw [he, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm _ s] at hb
  exact hb

end Preparation


#print axioms two_bounds
#print axioms phase_parseval
#print axioms word_orth
#print axioms regroup
#print axioms environment_collision
#print axioms environment_sum
#print axioms environment_support
#print axioms environment_trace
#print axioms prepared_marginal
#print axioms prepared_trace
#print axioms q14

end QGapCollision

