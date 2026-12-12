import QGapActivityState

/-!
# The isometry for a qubit with a fixed pure side register

On each positive conditional cell of Q5 all retained side kets are
fixed. The two computational basis vectors of the new qubit therefore
map to two orthonormal vectors of the full register. The constructions
below are entrywise and allow t = 0 and t = 1.
-/
open Finset Real QGapSignals QGapNoise
open scoped Classical
noncomputable section
namespace QGap.Activity

variable {I W : Type} [DecidableEq I] [Fintype I] [Fintype W]

abbrev Frame (I : Type) := Basis I → Fin 2 → ℝ

def iso (B : Frame I) : Prop :=
  ∀ a b, ∑ r : Basis I, B r a * B r b = if a = b then 1 else 0

def embed (B : Frame I) (M : Qubit) : State I :=
  Matrix.of fun r c => ∑ a, ∑ b, B r a * M a b * B c b

def sideKet (A : Finset I) (t : I → ℝ) (x : I → Bool) (j : I) (r : Fin 2) : ℝ :=
  if j ∈ A then ket (t j) (spin (x j)) r else if r = 0 then 1 else 0

def frame (A : Finset I) (t : I → ℝ) (x : I → Bool) (i : I) : Frame I :=
  fun r a => ∏ j, if j = i then (if r j = a then 1 else 0) else sideKet A t x j (r j)

omit [Fintype I] in
lemma side_outer (A : Finset I) (t : I → ℝ) (x : I → Bool) (j : I) (r c : Fin 2) :
    sideKet A t x j r * sideKet A t x j c =
    if j ∈ A then component (t j) (x j) r c else vac r c := by
  by_cases h : j ∈ A
  · simp [sideKet,h,component]
  simp [sideKet,h,vac]
  split_ifs <;> simp_all

omit [Fintype I] in
lemma side_norm (A : Finset I) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (x : I → Bool) (j : I) :
    ∑ r, sideKet A t x j r * sideKet A t x j r = 1 := by
  by_cases h : j ∈ A
  · simp only [side_outer,h,ite_true,component_trace (ht _)]
  simp [side_outer,h,vac]

theorem frame_iso (A : Finset I) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (x : I → Bool) (i : I) : iso (frame A t x i) := by
  intro a b
  let f (j : I) (r : Fin 2) : ℝ :=
    (if j = i then (if r = a then 1 else 0) else sideKet A t x j r) *
    (if j = i then (if r = b then 1 else 0) else sideKet A t x j r)
  simp only [frame, ← prod_mul_distrib]
  rw [sum_basis f, ← prod_erase_mul _ _ (mem_univ i)]
  have hs (j : I) (hj : j ∈ univ.erase i) : ∑ q, f j q = 1 := by
    simp only [f, (mem_erase.mp hj).1, ite_false,side_norm A t ht]
  rw [prod_eq_one hs,one_mul]
  simp [f,eq_comm]

def sideEntry (A : Finset I) (t : I → ℝ) (x : I → Bool) (i : I) (r c : Basis I) :=
  ∏ j ∈ univ.erase i, if j ∈ A then component (t j) (x j) (r j) (c j) else vac (r j) (c j)

lemma frame_entry (A : Finset I) (t : I → ℝ) (x : I → Bool) (i : I)
    (r : Basis I) (a : Fin 2) :
    frame A t x i r a = (if r i = a then 1 else 0) *
      ∏ j ∈ univ.erase i, sideKet A t x j (r j) := by
  rw [frame,← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1

lemma embed_entry (A : Finset I) (t : I → ℝ) (x : I → Bool) (i : I)
    (M : Qubit) (r c : Basis I) :
    embed (frame A t x i) M r c = sideEntry A t x i r c * M (r i) (c i) := by
  simp only [embed,Matrix.of_apply,frame_entry,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,ite_true]
  rw [mul_right_comm,← prod_mul_distrib]
  simp only [side_outer,sideEntry]

lemma zero_qubit (r c : Fin 2) : singleDensity 0 0 r c = vac r c := by
  fin_cases r <;> fin_cases c <;> norm_num [singleDensity,ket,vac]

lemma zero_entropy : singleH 0 0 = 0 := by
  norm_num [singleH,blockH,lo,hi,gap]

lemma embed_blank (i : I) :
    embed (frame ∅ (fun _ => 0) (fun _ => false) i) (singleDensity 0 0) = blank I := by
  ext r c
  simp only [embed_entry,sideEntry,notMem_empty,ite_false,zero_qubit,blank,Matrix.of_apply]
  exact prod_erase_mul _ _ (mem_univ i)

lemma embed_pad (i : I) (M : Qubit) :
    embed (frame ∅ (fun _ => 0) (fun _ => false) i) M = pad i M := by
  ext r c
  simp [embed_entry,sideEntry,pad,mul_comm]

#print axioms frame_iso
#print axioms embed_entry
end QGap.Activity
