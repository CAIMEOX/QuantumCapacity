import QGapPerfectTensor
import QGapPerfectEntropy
import QGapHash

/-!
# One-call conditional entropy from the actual hash certificate

The only continuity hypothesis compares arbitrary finite classical-quantum
ensembles. It is in bits, and uses half the trace norm for distance. In
particular it assumes no statement about a hash family or the signal states.
-/
open Finset Real QGapSignals QGap.Activity QGapHash
open scoped BigOperators
noncomputable section
namespace QGap.Perfect
open QGapNoise (Law)
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]

def flat (X : Type) [Fintype X] [Nonempty X] : Law X where
  p _ := mass X
  nn _ := mass_nonneg X
  total := by simpa only [sum_const,card_univ,nsmul_eq_mul] using mass_card X

lemma flat_pos [Nonempty X] (x : X) : 0 < (flat X).p x := by
  change 0 < (Fintype.card X : ℝ)⁻¹
  positivity

lemma flat_E [Nonempty X] (g : X → ℝ) : (flat X).E g = 𝔼 x, g x := by
  simp only [QGapNoise.Law.E,QGapNoise.Law.raw,flat,mass,Fintype.expect_eq_sum_div_card,
    ← mul_sum,div_eq_inv_mul]

def cq (s : Entropy) (P : Law X) (g : X → Z) (M : X → State I) :=
  P.E (fun x => -log (P.mass ((symbolCell g).cell x)) / log 2 +
    s.bits (average (restrict P (symbolCell g) x) M)) - s.bits (average P M)

def cqBlock (P : Law X) (g : X → Z) (M : X → State I) (z : Z) (i j : Basis I) :=
  P.E (fun x => hit (g x) z * M x i j)

/-- Winter, Lemma 2, restricted to classical A and finite real ensembles.
The trace norm of a direct sum is the sum of its block trace norms. -/
def Winter (s : Entropy) : Prop :=
  ∀ {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Z] (P : Law X) (Q : Law Y) (g : X → Z) (h : Y → Z)
    (M : X → State I) (N : Y → State I),
    (∀ x, Physical (M x)) → (∀ y, Physical (N y)) →
    ∀ (D : Z → State I) (hs : ∀ z, (D z).IsHermitian),
    (∀ z i j, D z i j = cqBlock P g M z i j - cqBlock Q h N z i j) →
    ∀ v : ℝ, 0 ≤ v → v < 1/2 → (∑ z, traceNorm (hs z)) ≤ 2*v →
    |cq s P g M - cq s Q h N| ≤
      2*v*(log (Fintype.card Z) / log 2) + (1+v)*bitH (v/(1+v))

lemma cq_ideal [Nonempty Z] (s : Entropy) (D : State I) :
    cq s (flat Z) id (fun _ => D) = log (Fintype.card Z) / log 2 := by
  have ha {X : Type} [Fintype X] (P : Law X) : average P (fun _ => D) = D := by
    ext i j; simp [average,QGapNoise.Law.E_const]
  have hm (x : Z) : (flat Z).mass ((symbolCell id).cell x) = (Fintype.card Z : ℝ)⁻¹ := by
    simp only [symbolCell,QGapNoise.Law.mass,flat,mass,sum_filter,id_eq]
    simp
  simp [cq,hm,ha,QGapNoise.Law.E_const]

omit [Fintype I] [DecidableEq I] in
lemma ideal_block [Nonempty Z] (D : State I) (z : Z) (i j : Basis I) :
    cqBlock (flat Z) id (fun _ => D) z i j = mass Z * D i j := by
  simp [cqBlock,QGapNoise.Law.E,QGapNoise.Law.raw,flat,hit]

lemma rho_entry {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (γ : ℝ) (x i j : Bit) :
    rho u γ x i j = singleDensity u (γ * polarity x) i j := by
  rw [single_entries hu.1 hu.2]
  have h : ∀ i j : Fin 2, (if i = j then if i = 0 then 1-u else u
      else γ * polarity x * √(u*(1-u))) = block (1-u) u (γ * polarity x * √(u*(1-u))) i j := by
    intro r c
    fin_cases r <;> fin_cases c <;> simp [block]
  exact h i j

/-- A tensor of the single-site states is a mixture of normalized real
projectors, even before the classical hash has been disclosed. -/
lemma state_physical {u γ : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hg : |γ| ≤ 1)
    (x : QGapHash.Bits I) : Physical (state u γ x) := by
  have h (i : I) : |γ * polarity (x i)| ≤ 1 := by
    rw [abs_mul]
    simp [polarity,apply_ite abs, hg]
  let p := fun i => binaryLaw (h i)
  let P : Law (I → Bool) := {
    p := fun b => ∏ i, (p i).p (b i)
    nn := fun _ => prod_nonneg fun i _ => (p i).nn _
    total := by
      rw [← Fintype.prod_sum (fun i z => (p i).p z)]
      simp only [QGapNoise.Law.total,prod_const_one]
  }
  have ha : state u γ x = ensemble P (fun _ => u) (fun i b => b i) := by
    ext r c
    change (∏ i, rho u γ (x i) (r i) (c i)) = ∑ b : I → Bool, (∏ i, (p i).p (b i)) *
      ∏ i, component u (b i) (r i) (c i)
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => (p i).p b * component u b (r i) (c i))]
    refine prod_congr rfl fun i _ => ?_
    exact (rho_entry hu γ _ _ _).trans (binary_mean _ _ (h i) _ _)
  rw [ha]
  exact ensemble_physical _ _ _ fun _ => hu

lemma thermal_physical {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : Physical (thermal I u) := by
  have h : thermal I u = state u 0 (fun _ => (0 : Bit) : QGapHash.Bits I) := by
    ext i j
    simp only [thermal,Matrix.diagonal_apply,state,Matrix.of_apply,rho,zero_mul]
    by_cases hij : i = j
    · simp [hij]
    obtain ⟨b,hb⟩ := Function.ne_iff.mp hij
    rw [ite_eq_right hij,prod_eq_zero (mem_univ b) (ite_eq_right hb)]
  rw [h]
  exact state_physical hu (by norm_num) _

abbrev wire (u γ : ℝ) : QGapHash.Bits I → State I := state u γ

def oneCall (s : Entropy) (u γ : ℝ) (M : Code I J) :=
  cq s (flat (QGapHash.Bits I)) (applyCode M) (wire u γ)

lemma actual_block (u γ : ℝ) (M : Code I J) (z : QGapHash.Bits J) (i j : Basis I) :
    delta u γ M z i j =
      cqBlock (flat (QGapHash.Bits I)) (applyCode M) (wire u γ) z i j -
      cqBlock (flat (QGapHash.Bits J)) id (fun _ => thermal I u) z i j := by
  rw [ideal_block (I := I) (thermal I u) z i j,cqBlock,flat_E]
  rfl

theorem certified (s : Entropy) (hs : Winter s) {u γ v : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hg : |γ| ≤ 1) (M : Code I J)
    (hc : cost u γ M < v) (hv : 0 < v) (hv' : v < 1/2) :
    Fintype.card J - (2*v*Fintype.card J + (1+v)*bitH (v/(1+v))) ≤ oneCall s u γ M := by
  have hw := hs (flat (QGapHash.Bits I)) (flat (QGapHash.Bits J)) (applyCode M) id
    (wire u γ) (fun _ => thermal I u) (state_physical hu hg) (fun _ => thermal_physical hu)
    (delta u γ M) (delta_hermitian u γ M) (actual_block u γ M) v hv.le hv'
    (hc.le.trans (by linarith))
  have hh : log (Fintype.card (QGapHash.Bits J)) / log 2 = Fintype.card J := by
    rw [cards,log_pow,mul_div_cancel_right₀ _ (by positivity)]
  rw [cq_ideal (I := I) (Z := QGapHash.Bits J) s (thermal I u),hh] at hw
  unfold oneCall
  linarith only [(abs_le.mp hw).1]

#print axioms actual_block
#print axioms certified
end QGap.Perfect
