import QGapPerfectPairs
import QGapFlagBridgePrice

/-!
# Entropy rules and the entropies of the four possible two-site blocks

All entropy values are in bits. The two external rules are spectral
evaluation from a factored characteristic polynomial and tensor additivity
under a permutation of the basis and padding by a fixed pure state. It is
enough to use the algebraic extension -sum x log |x| on Hermitian matrices
of trace one. The extension agrees with ordinary entropy on states.
-/
open Finset Real QGapSignals QGap.Activity
noncomputable section
namespace QGap.Perfect

abbrev Mat (D : Type) := Matrix D D ℝ

structure Normal {D : Type} [Fintype D] (M : Mat D) : Prop where
  symm : ∀ r c, M c r = M r c
  tr : ∑ r, M r r = 1

structure Entropy where
  bits : ∀ {D : Type} [Fintype D] [DecidableEq D], Mat D → ℝ
  spectral : ∀ {D : Type} [Fintype D] [DecidableEq D] (M : Mat D), Normal M →
    ∀ d : D → ℝ, (∀ y : ℝ, (M - y • (1 : Mat D)).det = ∏ j, (d j - y)) →
    bits M = (∑ i, negMulLog (d i)) / log 2
  tensor : ∀ {U D I B : Type} [Fintype U] [DecidableEq U] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] (e : U ≃ B × (I → D)) (z : B)
    (M : Mat U) (A : I → Mat D), (∀ i, Normal (A i)) →
    (∀ r c, M r c = (if (e r).1 = z ∧ (e c).1 = z then 1 else 0) *
      ∏ i, A i ((e r).2 i) ((e c).2 i)) → bits M = ∑ i, bits (A i)

variable (s : Entropy)
def Agrees {ι : Type} [Fintype ι] [DecidableEq ι] (H : Principles ι) : Prop :=
  ∀ M : State ι, Physical M → H.entropy M = s.bits M

lemma diagonal_entropy {D : Type} [Fintype D] [DecidableEq D] (d : D → ℝ)
    (h : ∑ i, d i = 1) :
    s.bits (Matrix.diagonal d) = (∑ i, negMulLog (d i)) / log 2 := by
  apply s.spectral _ _ d
  · intro y
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
        Matrix.det_diagonal]
    simp
  · refine ⟨?_,by simpa using h⟩
    intro i j
    by_cases hij : i = j
    · rw [hij]
    simp [hij,Ne.symm hij]

lemma pair_symm (t u γ : ℝ) (i j : PairIdx) :
    pairDensity t u γ j i = pairDensity t u γ i j := by
  simp only [pairDensity, Matrix.of_apply]
  ring

lemma pair_normal {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (γ : ℝ) :
    Normal (pairDensity t u γ) := by
  refine ⟨pair_symm t u γ,?_⟩
  rw [Fintype.sum_prod_type]
  simp [(pair_marginals ht.1 ht.2 hu.1 hu.2 γ).1,Fin.sum_univ_two,block]

lemma pair_entropy {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (γ : ℝ) :
    s.bits (pairDensity t u γ) = pairH t u γ := by
  let r := coherence t u γ ^ 2
  let d : PairIdx → ℝ := fun a =>
    let b := if a.1 = 0 then 1-u else u
    let c := if a.1 = 0 then u else 1-u
    if a.2 = 0 then hi ((1-t)*b) (t*c) r else lo ((1-t)*b) (t*c) r
  rw [s.spectral _ (pair_normal ht hu γ) d]
  · simp [Fintype.sum_prod_type,Fin.sum_univ_two,d,r,pairH,blockH]
  intro y
  rw [pair_characteristic ht.1 ht.2 hu.1 hu.2]
  simp [Fintype.prod_prod_type,Fin.prod_univ_two,d,r]

def halfDiag (a b : ℝ) (i : PairIdx) : ℝ :=
  (if i.1 = 0 then 1-a else a)*(if i.2 = 0 then 1-b else b)

lemma half_trace (a b : ℝ) : ∑ i, halfDiag a b i = 1 := by
  simp [halfDiag,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma half_entropy (a b : ℝ) : s.bits (Matrix.diagonal (halfDiag a b)) = bitH a + bitH b := by
  rw [diagonal_entropy s _ (half_trace a b)]
  simp only [halfDiag,Fintype.sum_prod_type,Fin.sum_univ_two,ite_true,one_ne_zero,
    ite_false,bitH,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_mul]
  ring

variable {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (γ : ℝ) (a b : Prop) [Decidable a] [Decidable b]

def twoBlock (t u γ : ℝ) (a b : Prop) [Decidable a] [Decidable b] : Mat PairIdx :=
  Matrix.of (blockEntry t u γ a b)

include ht hu in
lemma block_form : twoBlock t u γ a b = if a ∧ b then pairDensity t u γ else
    Matrix.diagonal (halfDiag (if a then t else 0) (if b then u else 0)) := by
  by_cases ha : a <;> by_cases hb : b
  · ext i j; simp [ha,hb,twoBlock,blockEntry]
  all_goals
    ext ⟨i,j⟩ ⟨r,c⟩
    simp only [ha,hb,twoBlock,Matrix.of_apply,blockEntry,ite_true,ite_false,
      false_and,and_false, Matrix.diagonal_apply,halfDiag,Prod.mk.injEq,vac,
      single_entries ht.1 ht.2,single_entries hu.1 hu.2]
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [block]

include ht hu in
lemma block_normal : Normal (twoBlock t u γ a b) := by
  rw [block_form ht hu]
  split
  · exact pair_normal ht hu _
  refine ⟨?_,by simpa using half_trace (if a then t else 0) (if b then u else 0)⟩
  intro i j
  by_cases hij : i = j
  · rw [hij]
  simp [hij,Ne.symm hij]

include ht hu in
lemma block_entropy :
    s.bits (twoBlock t u γ a b) =
      (if a then bitH t else 0) + (if b then bitH u else 0) -
        (if a then (1:ℝ) else 0) * (if b then 1 else 0) * pairInfo t u γ := by
  have h0 : bitH 0 = 0 := by simp [bitH]
  rw [block_form ht hu]
  by_cases ha : a <;> by_cases hb : b <;>
    simp [ha,hb,half_entropy s,pair_entropy s ht hu,pairInfo,h0]

#print axioms pair_entropy
#print axioms block_entropy
end QGap.Perfect
