import QGapLetterLayout
import QGapLetterScore

/-!
# Exact identification of (2) with the score before charging

The input law may have any correlations across the letters. Public
records, key, hash and the padded quantum registers are all physical
basis indices. Equality of matrices is entrywise after a permutation.
-/
noncomputable section
open Matrix Finset QGapCompiler QGap.Activity
open QGap.Small (Plan γ)
open QGap.FlagBridge (Experiment)
open QGap.Resampling (Law pmass)
open scoped ComplexOrder
namespace QGap.Letter

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

section Bayes
variable {I Ω L : Type} [LinearOrder I] [Fintype I] [Fintype Ω] [DecidableEq L]
  (a : Plan) (e : Experiment I Ω)

lemma public_bayes (w : Ω) (z : Public I) :
    e.P.mass w * publicProb a (e.u w) (e.v w) z =
      publicLaw a e z * (e.given z.1).p w := by
  have h := e.bayes w z.1
  change e.W.p z.1 * (e.given z.1).p w =
    e.P.mass w * pmass (flagProb (e.u w) (e.v w)) z.1 at h
  rw [publicProb,publicLaw,← mul_assoc,← h]
  ring

lemma assembled_entry (bob : Bool) (Y : Ω → L) (r c : Packet I L) :
    assembled a e bob Y r c =
    ∑ w, (e.P.mass w : ℂ) * bundle (publicProb a (e.u w) (e.v w))
      (fun z => tag (Y w) (selected a bob (e.X w) (e.Y w) z)) r c := by
  simp only [assembled,bundle,blockDiagonal_apply,posted,mean,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : r.2 = c.2
  · simp only [h,ite_true,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_assoc,← Complex.ofReal_mul,← public_bayes,
      Complex.ofReal_mul,mul_assoc]
  simp [h]

end Bayes

section Label
variable {N S K Z : Type}
def splitMessage : ((N × S → K) × (N → Z)) ≃ (N → (S → K) × Z) where
  toFun x n := (fun s => x.1 (n,s),x.2 n)
  invFun y := (fun i => (y i.1).1 i.2,fun n => (y n).2)
  left_inv _ := rfl
  right_inv _ := rfl

def splitUnit : Unit ≃ (N → Unit) where
  toFun _ _ := ()
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := rfl
end Label

namespace Data
variable {N S G K Z X Ω L D : Type}
  [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [Fintype N] [DecidableEq N] [LinearOrder ((N × S) × G)] [Fintype Ω]
  (d : Data X S G K Z) (a : Plan)
  (e : Experiment ((N × S) × G) Ω) (enc : Ω → N → X) (h : d.Realizes e enc)

local instance (priority := high) edgeEq : DecidableEq ((N × S) × G) :=
  (inferInstance : LinearOrder ((N × S) × G)).toDecidableEq

section Rearrange
variable [DecidableEq L] [DecidableEq D]
  (bob : Bool) (y : X → L) (Y : Ω → D) (l : D ≃ (N → L))
  (hl : ∀ w n, l (Y w) n = y (enc w n))

include h hl
omit [DecidableEq N] in
lemma product_entry (w : Ω) (r c : Packet ((N × S) × G) D) :
    let p := splitPacket (Equiv.prodAssoc N S G).symm l
    product (d.signal a bob y) (enc w) (p r) (p c) =
      bundle (publicProb a (e.u w) (e.v w))
        (fun z => tag (Y w) (selected a bob (e.X w) (e.Y w) z)) r c := by
  have hp := prod_bundle (Equiv.prodAssoc N S G).symm l a bob (e.u w) (e.v w)
    (e.X w) (e.Y w) (Y w) r c
  simp only [Equiv.prodAssoc_symm_apply,h.x_eq,h.y_eq,h.u_eq,h.v_eq,hl] at hp
  exact hp

variable [Fintype X] [DecidableEq X]

theorem mixture_entry (r c : Packet ((N × S) × G) D) :
    let p := splitPacket (Equiv.prodAssoc N S G).symm l
    mixture (push e.P enc).mass (d.signal a bob y) (p r) (p c) =
      assembled a e bob Y r c := by
  let p := splitPacket (Equiv.prodAssoc N S G).symm l
  dsimp only
  rw [assembled_entry]
  simp only [mixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine (push_eq e.P enc (fun x => product (d.signal a bob y) x (p r) (p c))).trans ?_
  refine sum_congr rfl fun w _ => congrArg ((e.P.mass w : ℂ) * ·) ?_
  exact d.product_entry a e enc h bob y Y l hl w r c

theorem vn_mixture [Fintype L] [Fintype D] :
    vn (mixture (push e.P enc).mass (d.signal a bob y)) = vn (assembled a e bob Y) := by
  let p := splitPacket (Equiv.prodAssoc N S G).symm l
  let F := mixture (push e.P enc).mass (d.signal a bob y)
  have hF : F.PosSemidef := QGapFee.sum_pos _
    (QGapFee.pieces_pos (push e.P enc).nonneg (d.signal_states a bob y)) _
  have he : reindex p.symm p.symm F = assembled a e bob Y := by
    ext r c
    exact d.mixture_entry a e enc h bob y Y l hl r c
  exact (QGapFee.vn_reindex p.symm F hF).symm.trans (congrArg vn he)

end Rearrange

variable [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
  [Nonempty N] [Nonempty S] [Nonempty G]
  (hg : e.γ = γ a.x) (hτ : e.τ = a.τ)
  (M : MatrixEntropy (((N × S) × G) ⊕ ((N × S) × G)))
  (hm : ∀ A, M.bits A = bits (vn A))

include h hg hm in
/-- Scores of both literal n-fold mixtures for an arbitrary encoded source. -/
theorem bits_ideal :
    let q := a.probe e hτ M.principles
    bits (ideal (push e.P enc).mass (d.xi a) (d.zeta a)) =
      q.bob (fun w => d.message (enc w)) - q.eve := by
  dsimp only
  rw [ideal,xi,zeta,d.vn_mixture a e enc h true d.label (fun w => d.message (enc w))
    splitMessage (fun _ _ => rfl),d.vn_mixture a e enc h false (fun _ => ())
    (fun _ => ()) splitUnit (fun _ _ => rfl)]
  exact assembled_score a e hg hτ M hm _

include hm in
/-- In particular this holds for every law on all strings of the alphabet. -/
theorem bits_ideal_law (P : Law (N → X)) :
    let e := d.experiment a P
    let q := a.probe e rfl M.principles
    bits (ideal P.mass (d.xi a) (d.zeta a)) = q.bob d.message - q.eve := by
  have hh := d.bits_ideal a (d.experiment a P) id (d.realizes_id a P) rfl rfl M hm
  change bits (ideal (push P id).mass _ _) = _ at hh
  rw [push_id] at hh
  exact hh

#print axioms mixture_entry
#print axioms bits_ideal
#print axioms bits_ideal_law
end Data
end QGap.Letter
