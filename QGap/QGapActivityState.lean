import QGapNoise
import QGapSignals

/-!
# Matrix and entropy interface for the weak product signals

The common state is an actual finite mixture of tensor-product real kets.
All subsystems are represented on the same basis by tracing out the unused
coordinates and padding with vacuum. The entropy principles below explicitly
record the external inputs for this family of states.
-/

open Finset Real QGapSignals QGapNoise
noncomputable section
namespace QGap.Activity

abbrev Basis (I : Type) := I → Fin 2
abbrev State (I : Type) := Matrix (Basis I) (Basis I) ℝ
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℝ

variable {I W : Type} [DecidableEq I] [Fintype I] [Fintype W]

def vac (r c : Fin 2) : ℝ := if r = 0 ∧ c = 0 then 1 else 0
def blank (I : Type) [Fintype I] : State I := Matrix.of fun r c => ∏ i, vac (r i) (c i)

def pad (i : I) (A : Qubit) : State I := Matrix.of fun r c =>
  A (r i) (c i) * ∏ j ∈ univ.erase i, vac (r j) (c j)

def component (t : ℝ) (x : Bool) (r c : Fin 2) : ℝ :=
  ket t (spin x) r * ket t (spin x) c

lemma component_trace {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Bool) :
    ∑ r, component t x r r = 1 := by
  have he : (spin x)^2 = 1 := by cases x <;> norm_num [spin]
  simp only [Fin.sum_univ_two,component,ket,ite_true,one_ne_zero,ite_false,← sq,mul_pow,
    he,sq_sqrt ht.1,sq_sqrt (sub_nonneg.mpr ht.2)]
  ring

def pure (t : I → ℝ) (x : I → Bool) : State I :=
  Matrix.of fun r c => ∏ i, component (t i) (x i) (r i) (c i)

def vector (t : I → ℝ) (x : I → Bool) (r : Basis I) :=
  ∏ i, ket (t i) (spin (x i)) (r i)

omit [DecidableEq I] in
lemma pure_outer (t : I → ℝ) (x : I → Bool) (r c : Basis I) :
    pure t x r c = vector t x r * vector t x c := by
  simp only [pure,Matrix.of_apply,component,vector,prod_mul_distrib]

lemma sum_basis (f : I → Fin 2 → ℝ) : (∑ r : Basis I, ∏ i, f i (r i)) =
    ∏ i, ∑ q, f i q := by
  simpa only [Fintype.piFinset_univ] using (sum_prod_piFinset (univ : Finset (Fin 2)) f)

lemma norm_vector (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (x : I → Bool) :
    ∑ r : Basis I, (vector t x r)^2 = 1 := by
  simp_rw [sq,← pure_outer]
  change ∑ r : Basis I, ∏ i, component (t i) (x i) (r i) (r i) = 1
  rw [sum_basis (fun i q => component (t i) (x i) q q)]
  simp only [component_trace (ht _),prod_const_one]

/-- Reset the coordinates outside A. At a retained site the dummy trace
index is fixed to zero, so each discarded basis vector is counted once. -/
def patch (A : Finset I) (r z : Basis I) : Basis I := fun i => if i ∈ A then r i else z i

def factor (A : Finset I) (r c z : Basis I) :=
  ∏ i, if i ∈ A then vac (z i) (z i) else vac (r i) (c i)

def reset (A : Finset I) (M : State I) : State I :=
  Matrix.of fun r c => ∑ z : Basis I, factor A r c z * M (patch A r z) (patch A c z)

lemma reset_pure (A : Finset I) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (x : I → Bool) (r c : Basis I) :
    reset A (pure t x) r c = ∏ i, if i ∈ A then component (t i) (x i) (r i) (c i)
      else vac (r i) (c i) := by
  let f (i : I) (q : Fin 2) :=
    (if i ∈ A then vac q q else vac (r i) (c i)) *
      component (t i) (x i) (if i ∈ A then r i else q) (if i ∈ A then c i else q)
  simp only [reset,Matrix.of_apply,factor,pure,← prod_mul_distrib,patch]
  rw [sum_basis f]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp [f,hi,vac]
  · simp only [f,ite_eq_right hi,← mul_sum,component_trace (ht i),mul_one]

def ensemble (P : QGapNoise.Law W) (t : I → ℝ) (X : I → W → Bool) : State I :=
  Matrix.of fun r c => P.E (fun w => pure t (fun i => X i w) r c)

lemma reset_ensemble (P : QGapNoise.Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (A : Finset I) (r c : Basis I) :
    reset A (ensemble P t X) r c = P.E (fun w => ∏ i,
      if i ∈ A then component (t i) (X i w) (r i) (c i) else vac (r i) (c i)) := by
  have h : reset A (ensemble P t X) r c =
      P.E (fun w => reset A (pure t (fun i => X i w)) r c) := by
    simp only [reset,Matrix.of_apply,ensemble,QGapNoise.Law.E,QGapNoise.Law.raw,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h]
  simp only [reset_pure _ _ ht]

lemma reset_empty (P : QGapNoise.Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) : reset ∅ (ensemble P t X) = blank I := by
  ext r c
  simp [reset_ensemble P t X ht,blank,QGapNoise.Law.E_const]

lemma component_affine (P : QGapNoise.Law W) (t : ℝ) (X : W → Bool) (r c : Fin 2) :
    P.E (fun w => component t (X w) r c) =
      singleDensity t (P.E (val X)) r c := by
  let a := ket t 1 r * ket t 1 c
  let b := ket t (-1) r * ket t (-1) c
  have h (w : W) : component t (X w) r c = (a+b)/2 + (a-b)/2 * val X w := by
    unfold component QGapNoise.val
    cases X w <;> simp [spin,a,b] <;> ring
  simp_rw [h]
  have he (k : ℝ) (g : W → ℝ) : P.E (fun w => k + g w) = k + P.E g := by
    simp only [QGapNoise.Law.E,QGapNoise.Law.raw,mul_add,sum_add_distrib,← sum_mul,P.total,one_mul]
  rw [he,P.E_mul]
  simp only [a,b,singleDensity,Matrix.of_apply]
  ring

lemma reset_one (P : QGapNoise.Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (i : I) :
    reset {i} (ensemble P t X) = pad i (singleDensity (t i) (P.E (val (X i)))) := by
  ext r c
  rw [reset_ensemble P t X ht]
  have h (w : W) : (∏ j, if j ∈ ({i} : Finset I) then component (t j) (X j w) (r j) (c j)
      else vac (r j) (c j)) =
      (∏ j ∈ univ.erase i, vac (r j) (c j)) * component (t i) (X i w) (r i) (c i) := by
    rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left (mem_singleton_self i)]
    congr 1
    exact prod_congr rfl fun j hj => ite_eq_right (by simpa using (mem_erase.mp hj).1)
  simp_rw [h]
  rw [P.E_mul,component_affine,mul_comm]
  rfl


/-- External entropy principles. The inequalities are stated for every
finite product-signal ensemble. The side condition in data processing
says exactly that the other signal kets are determined by the record.
The remaining two equalities specify entropy on vacuum and on one qubit
tensored with vacuum. All entropies are measured in bits. -/
structure Principles (I : Type) [Fintype I] [DecidableEq I] where
  entropy : State I → ℝ
  vacuum : entropy (blank I) = 0
  single : ∀ (i : I) (t x : ℝ), t ∈ Set.Icc (0:ℝ) 1 → |x| ≤ 1 →
    entropy (pad i (singleDensity t x)) = singleH t x
  ssa : ∀ {W : Type} [Fintype W] (P : QGapNoise.Law W) (t : I → ℝ) (X : I → W → Bool),
    (∀ i, t i ∈ Set.Icc (0:ℝ) 1) → ∀ A B,
    let M := ensemble P t X
    entropy (reset (A ∪ B) M) + entropy (reset (A ∩ B) M) ≤
      entropy (reset A M) + entropy (reset B M)
  dpi : ∀ {W : Type} [Fintype W] (P : QGapNoise.Law W) (t : I → ℝ) (X : I → W → Bool),
    (∀ i, t i ∈ Set.Icc (0:ℝ) 1) → ∀ (A : Finset I) (i : I) (Z : QGapNoise.Obs W),
    i ∉ A → (∀ w u, u ∈ Z.cell w → ∀ j ∈ A, X j u = X j w) →
    let M := ensemble P t X
    P.E (fun w => singleH (t i) (P.bias (Z.cell w) (X i))) ≤
      entropy (reset (insert i A) M) - entropy (reset A M)

lemma single_le_bitH {t x : ℝ} (ht : 0 < t) (ht' : t < 1/2) (hx : |x| ≤ 1) :
    singleH t x ≤ bitH t := by
  have hp : 0 < 1-t := by linarith
  have hq : (x * √(t*(1-t)))^2 ≤ (1-t)*t := by
    rw [mul_pow,sq_sqrt (mul_pos ht hp).le,mul_comm t (1-t)]
    exact mul_le_of_le_one_left (mul_pos hp ht).le ((sq_le_one_iff_abs_le_one x).mpr hx)
  have h := gain_tangent ht (by linarith : t < 1-t)
    (sq_nonneg (x * √(t*(1-t)))) hq
  have hlog : 0 ≤ log (1-t) - log t := sub_nonneg.mpr (log_le_log ht (by linarith))
  have hh := (mul_nonneg (div_nonneg hlog (by linarith)) (sq_nonneg _)).trans h
  rw [singleH,bitH,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold gain at hh
  linarith only [hh]

lemma Principles.site (H : Principles I) (P : QGapNoise.Law W)
    (t : I → ℝ) (X : I → W → Bool) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (i : I)
    (hi : 0 < t i) (hi' : t i < 1/2) :
    H.entropy (reset {i} (ensemble P t X)) ≤ bitH (t i) := by
  have hb := P.bias_bound univ (X i)
  simp only [Law.bias,Law.μ,Law.mass,P.total,div_one] at hb
  have hx : |P.E (val (X i))| ≤ 1 := abs_le.mpr hb
  rw [reset_one P t X ht,H.single i _ _ (ht i) hx]
  exact single_le_bitH hi hi' hx

/-- (8) on one subsystem of a common mixture. The estimate on the
conditional qubit is derived by the spectral inequality single_average. -/
theorem Principles.response (H : Principles I) (P : QGapNoise.Law W)
    (t : I → ℝ) (X : I → W → Bool) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (A : Finset I) (i : I) (Z : QGapNoise.Obs W) (hi : i ∉ A) (ht₀ : 0 < t i)
    (ht₁ : t i ≤ 1/2) (hz : ∀ w u, u ∈ Z.cell w → ∀ j ∈ A, X j u = X j w) :
    bitH (t i) - (H.entropy (reset (insert i A) (ensemble P t X)) -
      H.entropy (reset A (ensemble P t X))) ≤ bitH (t i) * P.pred2 Z (X i) := by
  have hq := H.dpi P t X ht A i Z hi hz
  apply (sub_le_sub_left hq (bitH (t i))).trans
  exact single_average P.p (fun w => P.bias (Z.cell w) (X i)) P.nn P.total
    (fun w => abs_le.mpr (P.bias_bound ..)) ht₀ ht₁

#print axioms norm_vector
#print axioms reset_ensemble
#print axioms Principles.site
#print axioms Principles.response

end QGap.Activity
