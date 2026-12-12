import QGapActivityHigh

/-!
# Entropy caps for the root key and the hash

The auxiliary bits are a deterministic pair (K,H(X)). One external
subadditivity bound by the entropy of this pair given the flags suffices
for the three separate caps of the score. The hash need not be injective
or full rank, and its law need not be close to uniform.
-/
open Finset Real QGap.Resampling QGap.Readback
open scoped Classical
noncomputable section
namespace QGap.Activity
variable {Ω Z A B C : Type} [Fintype Ω] [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]

/-- Suppose knowledge of x plus n extra bits determines y. This holds
without any independence of the side information z. -/
theorem prefix_bound (P : Law Ω) (z : Ω → Z) (x : Ω → A) (y : Ω → B)
    (enc : A → C → B) (n : ℕ) (hcard : Fintype.card C ≤ 2^n)
    (henc : ∀ w, ∃ c, enc (x w) c = y w) :
    condH P z y ≤ condH P z x + n := by
  let r (v : Z) (b : B) (a : A) (c : C) :=
    if enc a c = b then posterior P z x v a else 0
  let q (v : Z) (b : B) := (∑ a, ∑ c, r v b a c) / (2:ℝ)^n
  have rn (v b a c) : 0 ≤ r v b a c := by
    unfold r
    split
    · exact posterior_nn ..
    exact le_rfl
  have qn (v b) : 0 ≤ q v b :=
    div_nonneg (sum_nonneg fun a _ => sum_nonneg fun c _ => rn v b a c) (by positivity)
  have qt (v : Z) : ∑ b, q v b ≤ 1 := by
    rw [show ∑ b, q v b = (∑ a, ∑ c, ∑ b, r v b a c) / (2:ℝ)^n by
      unfold q
      rw [← sum_div,sum_comm]
      exact congrArg (· / (2:ℝ)^n) (sum_congr rfl fun a _ => sum_comm)]
    rw [div_le_one (by positivity : 0 < (2:ℝ)^n)]
    simp only [r,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (posterior_sum P z x v)).trans
      (by exact_mod_cast hcard)
  have dom (w : Ω) : posterior P z x (z w) (x w) / (2:ℝ)^n ≤ q (z w) (y w) := by
    obtain ⟨c,hc⟩ := henc w
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (single_le_sum (f := fun a => ∑ c, r (z w) (y w) a c)
      (fun a _ => sum_nonneg fun c _ => rn _ _ a c) (mem_univ (x w)))
    apply le_trans _ (single_le_sum (f := fun c => r (z w) (y w) (x w) c)
      (fun c _ => rn _ _ _ c) (mem_univ c))
    simp [r,hc]
  have hp (w : Ω) (hw : 0 < P.mass w) :
      0 < posterior P z x (z w) (x w) / (2:ℝ)^n := div_pos (posterior_pos P z x w hw) (by positivity)
  have lower (w : Ω) (hw : 0 < P.mass w) :
      log (posterior P z x (z w) (x w)) - n*log 2 ≤ log (q (z w) (y w)) := by
    have h := log_le_log (hp w hw) (dom w)
    rw [log_div (posterior_pos P z x w hw).ne' (by positivity : 0 < (2:ℝ)^n).ne',log_pow] at h
    exact h
  have h := (E_mono_support P lower).trans
    (subprob_score P z y q qn qt (fun w hw => (hp w hw).trans_le (dom w)))
  rw [E_sub,entropy_log,E_const] at h
  apply le_of_mul_le_mul_left _ ln2
  linarith only [h]

theorem support_bound (P : Law Ω) (z : Ω → Z) (y : Ω → B) (n : ℕ)
    (hcard : Fintype.card B ≤ 2^n) : condH P z y ≤ n := by
  let q := fun (_ : Z) (_ : B) => ((2:ℝ)^n)⁻¹
  have qt (v : Z) : ∑ b, q v b ≤ 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    change _ * ((2:ℝ)^n)⁻¹ ≤ 1
    rw [← div_eq_mul_inv,div_le_one (by positivity : 0 < (2:ℝ)^n)]
    exact_mod_cast hcard
  have h := subprob_score P z y q (fun _ _ => by unfold q; positivity) qt
    (fun _ _ => by unfold q; positivity)
  simp only [q,E_const,log_inv,log_pow] at h
  apply le_of_mul_le_mul_left _ ln2
  linarith only [h]

end QGap.Activity

namespace QGap.FlagBridge.Experiment
open QGap.Activity
variable {Ω ι A B : Type} [Fintype Ω] [LinearOrder ι] [Fintype ι] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (e : Experiment ι Ω)

theorem caps (Y : Ω → A) (hash : (ι → Bool) → B) {mk length : ℕ}
    (hk : Fintype.card A ≤ 2^mk) (hl : Fintype.card B ≤ 2^length)
    {Hextra : ℝ} (hex : Hextra ≤ e.entropyF (fun w => (Y w,hash (e.X w)))) :
    Hextra ≤ (mk:ℝ) + length ∧ Hextra ≤ (mk:ℝ) + e.entropyF e.X ∧
      Hextra ≤ e.entropyF Y + length := by
  let P := sample e.P e.flags
  let pair (w : Ω × Flags ι) := (Y w.1,hash (e.X w.1))
  have hK : Hextra ≤ e.entropyF Y + length := hex.trans
    (prefix_bound P Prod.snd (fun w => Y w.1) pair (fun k h => (k,h)) length hl
      (fun w => ⟨hash (e.X w.1),rfl⟩))
  have hY : e.entropyF Y ≤ mk :=
    support_bound P Prod.snd (fun w => Y w.1) mk hk
  refine ⟨hK.trans (add_le_add hY le_rfl),?_,hK⟩
  rw [add_comm]
  exact hex.trans (prefix_bound P Prod.snd (fun w => e.X w.1) pair
    (fun x k => (k,hash x)) mk hk (fun w => ⟨Y w.1,rfl⟩))


/-- A single upper bound from conditional subadditivity with the classical
pair gives all three caps. The root and hash lengths may be block lengths. -/
theorem Probe.high_pair [Nonempty ι] (q : Probe e) (Y : Ω → A) (hash : (ι → Bool) → B)
    {mk length : ℕ} (hk : Fintype.card A ≤ 2^mk) (hl : Fintype.card B ≤ 2^length)
    {δ θ Hextra : ℝ} (hrho : 3*e.ρ ≤ 1/2) (hg : 0 < e.γ) (hsmall : e.γ^2 ≤ 1/12)
    (hδ : δ ≤ 6*(e.γ^2)^3) (hb : 0 < q.β) (hb' : q.β ≤ e.γ^2) (hθ : θ ≤ 1)
    (hhash : (1-δ + 2*e.τ*QGapSignals.bitH q.t + 2*e.τ)*Fintype.card ι ≤ length)
    (hex : Hextra ≤ e.entropyF (fun w => (Y w,hash (e.X w))))
    (h14 : (mk:ℝ) + length - θ*(e.τ*QGapSignals.bitH q.t)*(q.β*e.γ^2)*Fintype.card ι ≤
      q.adjusted Hextra) :
    e.High Y q.F mk length (QGapSignals.bitH q.t) δ q.β θ Hextra := by
  obtain ⟨h,hX,hY⟩ := e.caps Y hash hk hl hex
  exact q.high Y hrho hg hsmall hδ hb hb' hθ hhash h hX hY h14

#print axioms caps
#print axioms Probe.high_pair

end QGap.FlagBridge.Experiment
