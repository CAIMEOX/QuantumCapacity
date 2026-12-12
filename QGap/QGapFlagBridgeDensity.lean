import QGapFlagBridgeSlice
import Mathlib.Basic.Complex.Basic

/-!
# Density witnesses for the external entropy rules

Physical means a finite convex combination of projectors onto normalized
real vectors. Under the displayed complex embedding these are ordinary
density matrices. All systems used below have a finite basis.
-/
open Finset Real QGapSignals QGapNoise
noncomputable section
namespace QGap.Activity

variable {I W : Type} [DecidableEq I] [Fintype I] [Fintype W]

def complexify (M : State I) : Matrix (Basis I) (Basis I) ℂ :=
  M.map (fun x => (x : ℂ))

def Physical (M : State I) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : Law U) (v : U → Basis I → ℝ),
    (∀ u, ∑ r, (v u r)^2 = 1) ∧
    ∀ r c, M r c = P.E (fun u => v u r * v u c)

lemma ensemble_physical (P : Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) : Physical (ensemble P t X) := by
  refine ⟨W,inferInstance,P,fun w => vector t (fun i => X i w),
    fun _ => norm_vector _ ht _,?_⟩
  intro r c
  simp only [ensemble,Matrix.of_apply,pure_outer]

lemma zero_vac (x : Bool) (r c : Fin 2) : component 0 x r c = vac r c := by
  fin_cases r <;> fin_cases c <;> norm_num [component,vac,ket]

lemma reset_physical (P : Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (A : Finset I) :
    Physical (reset A (ensemble P t X)) := by
  let t' (i : I) := if i ∈ A then t i else 0
  have he : reset A (ensemble P t X) = ensemble P t' X := by
    ext r c
    rw [reset_ensemble _ _ _ ht]
    refine P.E_congr fun w _ => prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ A <;> simp [t',h,zero_vac]
  rw [he]
  exact ensemble_physical _ _ _ fun i => by
    unfold t'
    split
    · exact ht i
    exact ⟨le_rfl,zero_le_one⟩

lemma iso_norm (B : Frame I) (hb : iso B) (v : Fin 2 → ℝ)
    (hv : ∑ a, (v a)^2 = 1) :
    ∑ r, (∑ a, B r a * v a)^2 = 1 := by
  simp only [sq, sum_mul,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ a, ∑ b, (∑ r, B r a * B r b) * (v a * v b) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_mul]
      exact sum_congr rfl fun r _ => by ring
    _ = 1 := by
      unfold iso at hb
      simp only [hb,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,← sq]
      exact hv

def coeff (x : ℝ) (b : Bool) := if b then (1+x)/2 else (1-x)/2

def binaryLaw {x : ℝ} (hx : |x| ≤ 1) : Law Bool where
  p := coeff x
  nn b := by
    have h := abs_le.mp hx
    cases b <;> simp only [coeff,Bool.false_eq_true,ite_false,ite_true] <;> linarith
  total := by simp [coeff]; ring

lemma binary_mean (t x : ℝ) (hx : |x| ≤ 1) (r c : Fin 2) :
    singleDensity t x r c = (binaryLaw hx).E (fun b => component t b r c) := by
  simp [Law.E,Law.raw,binaryLaw,coeff,component,spin,singleDensity,add_comm]

lemma embed_physical (B : Frame I) (hb : iso B) (t x : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 1) :
    Physical (embed B (singleDensity t x)) := by
  refine ⟨Bool,inferInstance,binaryLaw hx,fun b r => ∑ a, B r a * ket t (spin b) a,?_,?_⟩
  · intro b
    apply iso_norm B hb
    simpa only [sq,component] using component_trace ht b
  intro r c
  simp only [embed,Matrix.of_apply,binary_mean _ _ hx,Law.E,Law.raw,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun d _ => by unfold component; ring

#print axioms reset_physical
#print axioms embed_physical
end QGap.Activity
