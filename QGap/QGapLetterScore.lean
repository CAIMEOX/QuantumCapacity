import QGapLetterCQ
import QGapPerfectEntropy

/-!
# Entropy of the public and private orthogonal blocks

The physical record includes both masks, even on Bob's side. Its law
is the same on the two margins, so the public Shannon terms cancel.
-/
open Matrix Finset QGapCompiler QGap.Activity QGapNoise
open QGap.Small (Plan γ β)
set_option synthInstance.maxSize 8192
open QGap.FlagBridge (Experiment rateOf weightOf)
open QGap.Resampling (Flags)
open scoped ComplexOrder
noncomputable section
namespace QGap.Letter

section PublicCancel
variable {B E L : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype L] [DecidableEq L]

lemma public_cancel (p : L → ℝ) (hp : ∀ l, 0 ≤ p l)
    (A : L → Mat B) (D : L → Mat E)
    (ha : ∀ l, (A l).PosSemidef) (hd : ∀ l, (D l).PosSemidef)
    (ht : ∀ l, (A l).trace = (D l).trace) :
    bits (vn (bundle p A) - vn (bundle p D)) =
      ∑ l, p l * (bits (vn (A l)) - bits (vn (D l))) := by
  rw [bundle,bundle,vn_blocks _ (fun l => (ha l).smul
    (Complex.nonneg_iff.mpr ⟨hp l,rfl⟩)),vn_blocks _ (fun l => (hd l).smul
    (Complex.nonneg_iff.mpr ⟨hp l,rfl⟩)),bits,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun l _ => ?_
  rcases (hp l).eq_or_lt with h|h
  · rw [← h,Complex.ofReal_zero,zero_smul,zero_smul,QGapFee.vn_zero,QGapFee.vn_zero,
      zero_mul,sub_zero,zero_div]
  rw [vn_scale _ (ha l) h,vn_scale _ (hd l) h,ht l,bits,bits]
  ring

end PublicCancel

section Expectations
variable {Ω : Type} [Fintype Ω] (P : Law Ω) (g : Ω → ℝ)
lemma bits_mean : bits (P.E g) = P.E (fun w => bits (g w)) := by
  simp only [bits,Law.E,Law.raw,sum_div,mul_div_assoc]

lemma bits_mean_log : -(P.E g)/Real.log 2 = -(P.E (fun w => bits (g w))) := by
  rw [← bits_mean,bits,neg_div]

end Expectations

section Record
variable {I Ω L : Type} [LinearOrder I] [Fintype I] [Fintype Ω] [DecidableEq L]
  (a : Plan) (e : Experiment I Ω)

def publicLaw (z : Public I) := e.W.p z.1 * masks a z.1 z.2.1 z.2.2

def posted (bob : Bool) (Y : Ω → L) (z : Public I) : Mat (Reg I × L) :=
  mean (e.given z.1) (fun w => tag (Y w) (selected a bob (e.X w) (e.Y w) z))

def assembled (bob : Bool) (Y : Ω → L) : Mat (Packet I L) :=
  bundle (publicLaw a e) (posted a e bob Y)

variable [Fintype L]

lemma posted_pos (bob : Bool) (Y : Ω → L) (z : Public I) :
    (posted a e bob Y z).PosSemidef :=
  mean_pos _ (fun _ => (tag_valid _ (weak_valid ..)).1)

lemma posted_trace (bob : Bool) (Y : Ω → L) (z : Public I) :
    (posted a e bob Y z).trace = 1 :=
  mean_trace _ (fun _ => (tag_valid _ (weak_valid ..)).2.1)

lemma public_expect (g : Flags I → ℝ) (h : Flags I → Finset I → Finset I → ℝ) :
    (∑ z : Public I, publicLaw a e z * (g z.1 - h z.1 z.2.1 z.2.2)) =
      e.W.E g - e.W.E (fun f => QGapMasks.ev univ (rateOf f)
        (fun J => QGapMasks.ev univ (active a f) (h f J))) := by
  rw [← e.W.E_sub,Fintype.sum_prod_type]
  refine sum_congr rfl fun f _ => ?_
  simp only [publicLaw,masks,Fintype.sum_prod_type,mul_assoc,← mul_sum]
  congr 1
  simp only [QGapMasks.ev,powerset_univ,mul_sub,sum_sub_distrib,← sum_mul,mask_total,one_mul]

variable [Nonempty I] (hg : e.γ = γ a.x) (hτ : e.τ = a.τ)
  (M : MatrixEntropy (I ⊕ I)) (hm : ∀ A, M.bits A = bits (vn A))

include hg hm in
lemma bob_block (Y : Ω → L) (z : Public I) :
    let q := a.probe e hτ M.principles
    bits (vn (posted a e true Y z)) =
      (e.given z.1).E (fun w => q.H.entropy (average
        (QGap.Activity.restrict (e.given z.1) (symbolCell Y) w) (q.perInput ∅ univ))) -
      (e.given z.1).E (fun w => bits (Real.log
        ((e.given z.1).mass ((symbolCell Y).cell w)))) := by
  let q := a.probe e hτ M.principles
  change bits (vn (mean (e.given z.1) (fun w =>
    tag (Y w) (weak a (e.X w) (e.Y w) ∅ univ)))) = _
  rw [cq_entropy (e.given z.1) Y (fun w => weak a (e.X w) (e.Y w) ∅ univ)
    (fun w => weak_valid ..)]
  have split (x y : ℝ) : bits (x-y) = bits x - bits y := sub_div _ _ _
  rw [split,bits_mean,bits_mean]
  congr 1
  refine Law.E_congr _ fun w _ => ?_
  simp_rw [weak_eq a e hg hτ M.principles]
  rw [mean_complex]
  exact (hm _).symm

include hg hm in
lemma eve_block (z : Public I) :
    let q := a.probe e hτ M.principles
    bits (vn (posted a e false (fun _ => ()) z)) =
      q.H.entropy (average (e.given z.1) (q.perInput z.2.2 z.2.1)) := by
  change bits (vn (mean (e.given z.1) (fun w =>
    tag () (weak a (e.X w) (e.Y w) z.2.2 z.2.1)))) = _
  rw [cq_unit (e.given z.1) (fun w => weak a (e.X w) (e.Y w) z.2.2 z.2.1)
    (fun w => weak_valid ..)]
  simp_rw [weak_eq a e hg hτ M.principles]
  rw [mean_complex]
  exact (hm _).symm

include hg hm in
theorem assembled_score (Y : Ω → L) :
    let q := a.probe e hτ M.principles
    bits (vn (assembled a e true Y) - vn (assembled a e false (fun _ => ()))) =
      q.bob Y - q.eve := by
  let q := a.probe e hτ M.principles
  let g := fun f => (e.given f).E (fun w => q.H.entropy (average
    (QGap.Activity.restrict (e.given f) (symbolCell Y) w) (q.perInput ∅ univ)))
  let k := fun f => (e.given f).E (fun w => bits (Real.log
    ((e.given f).mass ((symbolCell Y).cell w))))
  let h := fun f J A => q.H.entropy (average (e.given f) (q.perInput A J))
  have hp (z : Public I) : 0 ≤ publicLaw a e z := mul_nonneg (e.W.nn _) (masks_nn ..)
  dsimp only
  rw [assembled,assembled,public_cancel _ hp _ _ (posted_pos a e true Y) (posted_pos a e false (fun _ => ()))
    (fun z => (posted_trace a e true Y z).trans (posted_trace a e false (fun _ => ()) z).symm)]
  simp_rw [bob_block a e hg hτ M hm Y,eve_block a e hg hτ M hm]
  rw [public_expect a e (fun f => g f - k f) h, e.W.E_sub]
  have he : e.entropyF Y = -e.W.E k := by
    rw [QGap.Perfect.entropyF_formula,bits_mean_log]
    simp only [k,bits_mean]
  have hh : q.activation = active a := by
    funext f i
    change e.τ * (1+β a.x * weightOf f i) = a.τ * _
    rw [hτ]
  change e.W.E g - e.W.E k - _ = e.entropyF Y + e.W.E g - q.eve
  rw [he,QGap.FlagBridge.Experiment.Probe.eve,hh]
  simp only [h]
  ring

#print axioms assembled_score
end Record
end QGap.Letter
