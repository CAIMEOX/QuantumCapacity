import QGapLetterQubit

/-!
# The two finite signal families of Q3 and Q4

Both sides contain the entire classical public record (F,J,A).
Their weak state is chosen after fixing that record. Only the receiver
is given a nontrivial private classical label.
-/
noncomputable section
open Matrix Finset QGapCompiler QGap.Small
open QGap.FlagBridge (flag_range weightOf weight_bounds rateOf)
open QGap.Resampling (Flags coin pmass rate_unit)
open QGap.Readback.Tags (meanFlag)
open scoped ComplexOrder
namespace QGap.Letter

section Blocks
variable {B L : Type} [Fintype B] [DecidableEq L] [Fintype L]

lemma blocks_pos (A : L → Mat B) (h : ∀ l, (A l).PosSemidef) :
    (blockDiagonal A).PosSemidef := by
  classical
  let V := fun l => rootFactor (A l)
  have he : blockDiagonal V * (blockDiagonal V)ᴴ = blockDiagonal A := by
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun i => rootFactor_gram (h i))
  rw [← he]
  exact posSemidef_self_mul_conjTranspose _

omit [Fintype L] [Fintype B] in
lemma blocks_alg (A : L → Mat B) (h : ∀ l, algebraic (A l)) :
    algebraic (blockDiagonal A) := by
  intro i j
  rw [blockDiagonal_apply]
  split
  · exact h _ _ _
  exact isAlgebraic_zero

def tag (l : L) (A : Mat B) : Mat (B × L) :=
  blockDiagonal fun j => if l = j then A else 0

lemma tag_valid (l : L) {A : Mat B} (h : Valid A) : Valid (tag l A) := by
  refine ⟨blocks_pos _ ?_,?_,blocks_alg _ ?_⟩
  · intro j
    split
    · exact h.1
    exact PosSemidef.zero
  · rw [tag,trace_blockDiagonal,sum_eq_single l]
    · simp [h.2.1]
    · intro j _ hj
      simp [Ne.symm hj]
    simp
  intro j
  split
  · exact h.2.2
  exact fun _ _ => isAlgebraic_zero

def bundle (p : L → ℝ) (A : L → Mat B) : Mat (B × L) :=
  blockDiagonal fun l => (p l : ℂ) • A l

lemma bundle_valid {p : L → ℝ} (hp : ∀ l, 0 ≤ p l)
    (ht : ∑ l, p l = 1) (halg : ∀ l, Alg (p l))
    {A : L → Mat B} (h : ∀ l, Valid (A l)) : Valid (bundle p A) := by
  refine ⟨blocks_pos _ (fun l => (h l).1.smul (Complex.nonneg_iff.mpr ⟨hp l,rfl⟩)),?_,
    blocks_alg _ ?_⟩
  · simp only [bundle,trace_blockDiagonal,trace_smul,fun l => (h l).2.1,
      smul_eq_mul,mul_one,← Complex.ofReal_sum,ht,Complex.ofReal_one]
  intro l i j
  rw [Matrix.smul_apply,smul_eq_mul]
  exact IsAlgebraic.mul (halg l) ((h l).2.2 i j)
end Blocks

section Public
variable {I : Type}

abbrev Public (I : Type) := Flags I × Finset I × Finset I
abbrev Packet (I L : Type) := (Reg I × L) × Public I

def active (a : Plan) (f : Flags I) (i : I) :=
  a.τ * (1 + β a.x * weightOf f i)

def flagProb (u v : I → ℚ) (j : Bool × I) :=
  meanFlag (if j.1 then v j.2 else u j.2)

lemma active_valid (a : Plan) (f : Flags I) : QGapMasks.Valid (active a f) := by
  intro i
  have hb : β a.x ≤ 1 := a.tiny.hβ.2.trans (a.tiny.hsmall.trans (by norm_num))
  have ht : 2*a.τ ≤ 1 := by
    have h : (γ a.x)^6 ≤ (γ a.x)^2 :=
      pow_le_pow_of_le_one a.tiny.hγ.le (by nlinarith only [a.tiny.hsmall]) (by decide)
    linarith only [h,a.τ_bounds.2,a.tiny.hsmall]
  have hw := weight_bounds f i
  have hl := mul_nonneg a.tiny.hβ.1 hw.1
  have hh := (mul_le_of_le_one_left hw.1 hb).trans hw.2
  unfold active
  exact ⟨mul_nonneg a.τ_bounds.1.le (by linarith),
    (mul_le_mul_of_nonneg_left (show 1 + β a.x * weightOf f i ≤ 2 by linarith)
      a.τ_bounds.1.le).trans (by linarith)⟩

lemma alg_active (a : Plan) (f : Flags I) (i : I) : Alg (active a f i) := by
  refine ((alg_rat a.t).pow 2).mul (alg_one.add (((alg_rat a.base).pow 65).mul ?_))
  unfold weightOf QGap.Resampling.flag
  split
  · exact alg_one
  exact alg_zero

lemma alg_rate (f : Flags I) (i : I) : Alg (rateOf f i) := by
  unfold rateOf QGap.Resampling.rate
  split
  · simpa using alg_rat (2/3)
  simpa using alg_rat (1/3)

lemma alg_coin (u v : I → ℚ) (f : Flags I) (j : Bool × I) :
    Alg (coin (flagProb u v j) (f j)) := by
  have ha : Alg (flagProb u v j) := by
    let q := if j.1 then v j.2 else u j.2
    exact alg_one.half.add ((show Alg (1/16) by simpa using alg_rat (1/16)).mul (alg_rat q))
  unfold coin
  split
  · exact ha
  exact alg_one.sub ha

variable [Fintype I] [DecidableEq I]

def masks (a : Plan) (f : Flags I) (J A : Finset I) :=
  QGapMasks.wt univ (rateOf f) J * QGapMasks.wt univ (active a f) A

def publicProb (a : Plan) (u v : I → ℚ) (z : Public I) :=
  pmass (flagProb u v) z.1 * masks a z.1 z.2.1 z.2.2

lemma masks_nn (a : Plan) (f : Flags I) (J A : Finset I) :
    0 ≤ masks a f J A :=
  mul_nonneg (QGapMasks.wt_nonneg (fun _ => rate_unit _) _ _)
    (QGapMasks.wt_nonneg (active_valid a f) _ _)

lemma public_nn (a : Plan) (u v : I → ℚ) (hu : ∀ i, u i ∈ Set.Icc 0 1)
    (hv : ∀ i, v i ∈ Set.Icc 0 1) (z : Public I) :
    0 ≤ publicProb a u v z := by
  apply mul_nonneg _ (masks_nn ..)
  apply prod_nonneg
  intro j _
  have hp : 1/4 ≤ flagProb u v j ∧ flagProb u v j ≤ 3/4 :=
    flag_range (by split; exact hv _; exact hu _)
  exact (QGap.Resampling.coin_pos (by linarith) (by linarith) _).le

lemma mask_total (p : I → ℝ) : ∑ s, QGapMasks.wt univ p s = 1 := by
  simpa using QGapMasks.wt_sum univ p

lemma public_total (a : Plan) (u v : I → ℚ) :
    ∑ z, publicProb a u v z = 1 := by
  simp only [publicProb,Fintype.sum_prod_type,masks,← mul_sum,mask_total,mul_one]
  exact QGap.Resampling.product_normalized (flagProb u v) id Function.injective_id

lemma alg_mask (p : I → ℝ) (h : ∀ i, Alg (p i)) (A : Finset I) :
    Alg (QGapMasks.wt univ p A) := by
  apply alg_rprod
  intro i
  split
  · exact h i
  exact alg_one.sub (h i)

lemma public_alg (a : Plan) (u v : I → ℚ) (z : Public I) :
    Alg (publicProb a u v z) :=
  (alg_rprod (alg_coin u v z.1)).mul ((alg_mask _ (alg_rate z.1) _).mul
    (alg_mask _ (alg_active a z.1) _))

def selected (a : Plan) (bob : Bool) (x y : I → Bool) (z : Public I) : Mat (Reg I) :=
  weak a x y (if bob then ∅ else z.2.2) (if bob then univ else z.2.1)

end Public

namespace Data
variable {X S G K Z L : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    (d : Data X S G K Z) (a : Plan)

def signal [DecidableEq L] (bob : Bool) (Y : X → L) (x : X) : Mat (Packet (S × G) L) :=
  bundle (publicProb a (d.u x) (d.v x)) fun z =>
    tag (Y x) (selected a bob (d.Xbit x) (d.Ybit x) z)

theorem signal_states [Fintype L] [DecidableEq L] (bob : Bool) (Y : X → L) :
    States (d.signal a bob Y) :=
  fun x => bundle_valid (public_nn a _ _ (d.u_mem x) (d.v_mem x)) (public_total ..)
    (public_alg a _ _) (fun _ => tag_valid _ (weak_valid ..))

def label (x : X) : (S → K) × Z := (d.root x,d.hash (d.Xbit x))

def xi [DecidableEq K] [DecidableEq Z] := d.signal a true d.label
def zeta := d.signal a false (fun _ => ())

theorem xi_states [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] :
    States (d.xi a) := d.signal_states a true d.label

theorem zeta_states : States (d.zeta a) := d.signal_states a false (fun _ => ())

#print axioms xi_states
#print axioms zeta_states
end Data
end QGap.Letter
