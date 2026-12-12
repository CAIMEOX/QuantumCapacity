import QGapFlagBridgeBudget

/-!
# From the fourth moment rule to a resampling rule

Recover the initial cell from U and its readout. Padding the other two
readouts by zero gives exactly the visible vector used to select the
partial matching. Neither the hidden input nor J occurs in the rule.
-/
open Finset Real QGap.Resampling QGap.Readback QGap.Readback.Tags
open scoped Classical
noncomputable section
namespace QGap.FlagBridge

variable {ι Ω A : Type}

def xorSign (r : ℝ) : Bool := decide (r = -1)

lemma miss_le (x y : Bool) (r : ℝ) :
    miss x (y ^^ xorSign r) ≤ QGapFourth.err (QGapNoise.spin x) (r * QGapNoise.spin y) := by
  by_cases h : r = -1
  · subst r
    cases x <;> cases y <;> norm_num [miss,xorSign,QGapFourth.err,QGapNoise.spin]
  have h' : (1 : ℝ) ≠ -r := by intro he; apply h; linarith
  cases x <;> cases y <;>
    simp [miss,xorSign,QGapFourth.err,QGapNoise.spin,h,Ne.symm h,h'] <;>
    split_ifs <;> norm_num

def padded [DecidableEq ι] (a : Finset ι) (v : ↥a → Bool) : ι → ℝ :=
  fun i => if h : i ∈ a then QGapNoise.spin (v ⟨i,h⟩) else 0

lemma padded_eq [DecidableEq ι] (a : Finset ι) (v : ι → Bool) :
    padded a (fun i => v i) = QGapFourth.Data.masked a (fun i => QGapNoise.spin (v i)) := by
  funext i
  by_cases hi : i ∈ a <;> simp [hi,padded,QGapFourth.Data.masked]

namespace Experiment

variable [Fintype Ω] [LinearOrder ι] [Fintype ι] (e : Experiment ι Ω)

def decode (z : Extra ι × Flags ι) : View ι Ω :=
  ((z.2, univ.filter (fun u : Raw ι Ω =>
    u.2 = U z.1.1 ∧ ∀ i : ↥(U z.1.1), e.X u.1 i = z.1.2.1 i)),
    S z.1.1, T z.1.1, padded (S z.1.1) z.1.2.2.1, padded (T z.1.1) z.1.2.2.2)

def current (s : Point ι Ω) :=
  e.D.data s.2 (S (masks s.1)) (T (masks s.1)) ∅ (body s)

lemma decode_eq (s : Point ι Ω) :
    e.decode (e.Z s) = (e.current s).view := by
  let u := U (masks s.1)
  let c := univ.filter (fun w : Raw ι Ω =>
    w.2 = u ∧ ∀ i : ↥u, e.X w.1 i = e.x s.1 i)
  have hc : c = e.initial.cell (body s).1 := by
    ext w
    simp [c,initial,x,u,body,masks,U]
  change ((s.2,c),S (masks s.1), T (masks s.1),
    padded (S (masks s.1)) (fun i => e.x s.1 i),
    padded (T (masks s.1)) (fun i => e.noisy s.1 i)) = _
  rw [hc,padded_eq _ (e.x s.1),padded_eq _ (e.noisy s.1)]
  rfl

def rule (R : Rule ι Ω) (z : Extra ι × Flags ι) : Match ι where
  perm := (R (e.decode z)).complete
  sign i := xorSign ((R (e.decode z)).polarity i)

lemma perm_eq (R : Rule ι Ω) (s : Point ι Ω) :
    (e.rule R (e.Z s)).perm = (R (e.current s).view).complete := by
  simp only [rule,e.decode_eq]

lemma rate_reward (R : Rule ι Ω) [Nonempty ι] :
    E e.jointLaw (fun s => ∑ i, weightOf s.2 i *
      rateOf s.2 ((e.rule R (e.Z s)).perm i)) = e.D.reward e.draw R weightOf := by
  simp_rw [e.perm_eq]
  rw [e.disintegrate]
  rfl

variable [Nonempty ι]

lemma mistakes_bound (R : Rule ι Ω) (s : Point ι Ω) :
    mistakes (e.rule R (e.Z s)) (e.x s.1) (e.y s.1) ≤
      (Fintype.card ι : ℝ) * (e.current s).finalPenalty R := by
  let p := R (e.current s).view
  let loss (i : ι) := miss (e.x s.1 i) (e.y s.1 (p.complete i) ^^ xorSign (p.polarity i))
  rw [QGapFourth.Data.finalPenalty, mul_div_cancel₀ _ (QGapFourth.Data.card_pos_real ι).ne']
  simp only [mistakes,rule,e.decode_eq]
  change (∑ i, loss i) ≤ _
  rw [← sum_add_sum_compl p.good,add_comm]
  refine add_le_add ?_ (sum_le_sum fun i _ => miss_le (e.x s.1 i)
    (e.y s.1 (p.complete i)) (p.polarity i))
  calc
    _ ≤ ∑ _i ∈ p.goodᶜ, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      unfold loss miss
      split <;> norm_num
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

lemma from_penalty (R : Rule ι Ω) {η : ℝ}
    (h : e.D.observed e.ρ (fun f a b w => (e.D.data f a b ∅ w).finalPenalty R) ≤ η) :
    E e.jointLaw (fun s => mistakes (e.rule R (e.Z s)) (e.x s.1) (e.y s.1)) ≤
      η * Fintype.card ι := by
  apply (E_mono e.jointLaw (e.mistakes_bound R)).trans
  rw [E_mul,e.disintegrate,mul_comm η]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

def ruleError (R : Rule ι Ω) :=
  e.D.observed e.ρ (fun f a b w => (e.D.data f a b ∅ w).finalPenalty R)

omit [Nonempty ι] in
lemma remaining_prod [DecidableEq (Extra ι)] :
    condH e.jointLaw e.Z (fun s => e.x s.1) = e.D.remaining e.ρ := by
  have h := e.remaining_identity
  have hd : (inferInstance : DecidableEq (Extra ι × Flags ι)) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim ..
  exact (congrArg (fun d => @condH _ _ _ _ _ _ _ d e.jointLaw e.Z (fun s => e.x s.1)) hd).trans h

lemma entropy_for_rule [DecidableEq (Extra ι)] {δ β : ℝ}
    (hx : (1-δ)*Fintype.card ι ≤ e.entropyF e.X - 2*e.τ*Fintype.card ι) :
    (1-e.uniformError δ β)*Fintype.card ι ≤
      condH e.jointLaw e.Z (fun s => e.x s.1) := by
  rw [e.remaining_prod]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (le_max_right (e.error δ β) _) 1) (Nat.cast_nonneg (Fintype.card ι))).trans
      (e.D.remaining_lower e.draw (e.delta_bound hx))

/-- Selection bias (29), for the very rule used to evaluate (28). -/
theorem bias [DecidableEq (Extra ι)] (R : Rule ι Ω) {δ β : ℝ}
    (hx : (1-δ)*Fintype.card ι ≤ e.entropyF e.X - 2*e.τ*Fintype.card ι)
    (h26 : e.ruleError R ≤ e.error δ β)
    (hη : 0 < e.uniformError δ β) (hη' : 3*e.uniformError δ β ≤ 1/2) :
    |e.D.reward e.draw R weightOf -
      E e.jointLaw (fun s => ∑ i, meanFlag (e.u s.1.1 i) *
        meanRate (e.v s.1.1 ((e.rule R (e.Z s)).perm i)))| ≤
      e5 (e.uniformError δ β) * Fintype.card ι := by
  have hx' := e.entropy_for_rule (β := β) hx
  have he := e.from_penalty R (h26.trans (le_max_left _ (δ + 2*e.ρ + 2*e.ρ*e.D.C)))
  have h := q11 e.base e.extra e.t (e.rule R) e.x e.y hη hη' hx' he
  have h' := h.trans (mul_le_mul_of_nonneg_right (e5_leeway hη hη') (Nat.cast_nonneg _))
  simp only [t,flags,Bool.false_eq_true,ite_false,ite_true] at h'
  rw [← e.rate_reward R]
  unfold weightOf rateOf jointLaw t flags Z meanRate
  exact h'

end Experiment

#print axioms Experiment.decode_eq
#print axioms Experiment.rate_reward
#print axioms Experiment.bias
end QGap.FlagBridge
