import QGapFlagBridgeDensity

/-!
# Two external matrix inputs suffice for the entropy interface of Q5

The complex matrices are finite mixtures of normalized projectors. The
two spectral values of singleDensity are identified by single_characteristic.

The second input is strong subadditivity with a classical label. A label
w of mass P.p w selects M w and belongs on the B side only. The entropy
of the label cancels between the two terms that retain it. Taking the
same state for every label gives ordinary strong subadditivity. Taking
A to contain B gives concavity of the conditional entropy.

No premise here refers to conditional observations or prediction.
-/
open Finset Real QGapSignals QGapNoise
noncomputable section
namespace QGap.Activity

variable {I W : Type} [DecidableEq I] [Fintype I] [Fintype W]

def Admissible (M : State I) : Prop :=
  Physical M ∧ ∀ A, Physical (reset A M)

lemma admissible_ensemble (P : Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) : Admissible (ensemble P t X) :=
  ⟨ensemble_physical P t X ht,reset_physical P t X ht⟩

abbrev ComplexState (I : Type) := Matrix (Basis I) (Basis I) ℂ

/-- The unproved matrix inputs are stated here. The first is the spectrum
rule for an isometric image of the specified two-by-two density matrix.
The second is SSA for a classical ensemble with a distinguished label.
The entropy is applied only to complexified real density matrices. -/
structure MatrixEntropy (I : Type) [Fintype I] [DecidableEq I] where
  bits : ComplexState I → ℝ
  qubit : ∀ (B : Frame I) (t x : ℝ), iso B → t ∈ Set.Icc (0:ℝ) 1 → |x| ≤ 1 →
    Physical (embed B (singleDensity t x)) →
    bits (complexify (embed B (singleDensity t x))) = singleH t x
  labelled : ∀ {W : Type} [Fintype W] (P : Law W) (M : W → State I),
    (∀ w, Admissible (M w)) → Admissible (average P M) → ∀ A B,
    P.E (fun w => bits (complexify (reset (A ∪ B) (M w)))) +
      bits (complexify (reset (A ∩ B) (average P M))) ≤
    bits (complexify (reset A (average P M))) +
      P.E (fun w => bits (complexify (reset B (M w))))

namespace MatrixEntropy
variable (H : MatrixEntropy I)

def S (M : State I) := H.bits (complexify M)

lemma on_frame (B : Frame I) (hb : iso B) (t x : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 1) :
    H.S (embed B (singleDensity t x)) = singleH t x :=
  H.qubit B t x hb ht hx (embed_physical B hb t x ht hx)

lemma on_pad (i : I) (t x : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : |x| ≤ 1) :
    H.S (pad i (singleDensity t x)) = singleH t x := by
  rw [← embed_pad]
  exact H.on_frame _ (frame_iso _ _ (fun _ => ⟨le_rfl,zero_le_one⟩) _ _) _ _ ht hx

lemma on_blank [Nonempty I] : H.S (blank I) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← embed_blank i,embed_pad,H.on_pad i 0 0 ⟨le_rfl,zero_le_one⟩ (by norm_num),zero_entropy]

lemma subadditive (P : Law W) (M : State I) (h : Admissible M) (A B : Finset I) :
    H.S (reset (A ∪ B) M) + H.S (reset (A ∩ B) M) ≤
      H.S (reset A M) + H.S (reset B M) := by
  have he : average P (fun _ => M) = M := by ext r c; simp [average,Law.E_const]
  have hs := H.labelled P (fun _ => M) (fun _ => h) (he.symm ▸ h) A B
  rw [he,P.E_const,P.E_const] at hs
  exact hs

theorem observed (P : Law W) (t : I → ℝ) (X : I → W → Bool)
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (A : Finset I) (i : I) (Z : Obs W)
    (hi : i ∉ A) (hz : ∀ w u, u ∈ Z.cell w → ∀ j ∈ A, X j u = X j w) :
    P.E (fun w => singleH (t i) (P.bias (Z.cell w) (X i))) ≤
      H.S (reset (insert i A) (ensemble P t X)) - H.S (reset A (ensemble P t X)) := by
  let M (w : W) := ensemble (restrict P Z w) t X
  have havg : average P M = ensemble P t X := recover P Z t X
  have ha : Admissible (average P M) := havg.symm ▸ admissible_ensemble P t X ht
  have hs := H.labelled P M (fun _ => admissible_ensemble _ _ _ ht) ha (insert i A) A
  have hi₁ : P.E (fun w => H.bits (complexify (reset (insert i A) (M w)))) =
      P.E (fun w => singleH (t i) (P.bias (Z.cell w) (X i))) := by
    refine P.E_congr fun w hw => ?_
    unfold M
    rw [add_site P Z t X ht A i hz hw]
    exact H.on_frame _ (frame_iso _ _ ht _ _) _ _ (ht i) (abs_le.mpr (P.bias_bound ..))
  have hi₂ : P.E (fun w => H.bits (complexify (reset A (M w)))) = 0 := by
    apply Eq.trans _ (P.E_const 0)
    refine P.E_congr fun w hw => ?_
    unfold M
    rw [fixed_side P Z t X ht A i hz hi hw]
    exact (H.on_frame _ (frame_iso _ _ ht _ _) 0 0 ⟨le_rfl,zero_le_one⟩
      (by norm_num)).trans zero_entropy
  rw [havg,union_eq_left.mpr (subset_insert ..),inter_eq_right.mpr (subset_insert ..),
    hi₁,hi₂,add_zero] at hs
  exact le_sub_iff_add_le.mpr hs

/-- The ordinary entropy principles used by Probe. The site index in
the capacity application is a nonempty disjoint union of two copies
of the edge index set. -/
def principles [Nonempty I] : Principles I where
  entropy := H.S
  vacuum := H.on_blank
  single := H.on_pad
  ssa P t X ht A B := H.subadditive P _ (admissible_ensemble P t X ht) A B
  dpi := H.observed

#print axioms observed
#print axioms principles
end MatrixEntropy
end QGap.Activity
