import QuantumCapacity.Signal.Charge

/-! Implement the rounded fee by one additional finite output at Bob.
The same integer shift and degree of rounding apply to every letter. -/
namespace QuantumCapacity.Signal

open QGap.Small QGap.Letter QGapCompiler QGap.Resampling Finset
open scoped Matrix
set_option synthInstance.maxSize 8192

variable {X S G C Z : Type} [Fintype S] [Fintype G]
  (a : Plan) (d : Data X S G C Z)

def sites (S G : Type) [Fintype S] [Fintype G] := Fintype.card (S × G)
def shift (S G : Type) [Fintype S] [Fintype G] := 3 * sites S G
def sector (S G : Type) [Fintype S] [Fintype G] := 6 * sites S G

def rounded (x : X) : ℚ :=
  ∑ i, siteApprox a (4 * sites S G) (d.u x i) (d.v x i)

def sectorWeight (x : X) : ℚ :=
  (rounded a d x + (shift S G : ℚ)) / sector S G

variable [Nonempty S] [Nonempty G]

theorem count_pos (S G : Type) [Fintype S] [Fintype G] [Nonempty S] [Nonempty G] :
    0 < sites S G := Fintype.card_pos

theorem rounded_bound (x : X) : |(rounded a d x : ℝ)| ≤ (shift S G : ℝ) := by
  have hr := Nat.mul_pos (show 0 < 4 by decide) (count_pos S G)
  unfold rounded
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (site_control a hr (d.u_mem x i) (d.v_mem x i)).1).trans_eq ?_)
  simp [shift,sites,mul_comm]

theorem rounded_error (x : X) : |(rounded a d x : ℝ) - d.fee a x| ≤ 1 := by
  have hpos := count_pos S G
  have hr := Nat.mul_pos (show 0 < 4 by decide) hpos
  rw [rounded, Rat.cast_sum, Data.fee, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (site_control a hr (d.u_mem x i) (d.v_mem x i)).2).trans ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold sites
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (S × G))]

theorem sector_pos (S G : Type) [Fintype S] [Fintype G] [Nonempty S] [Nonempty G] :
    0 < sector S G := Nat.mul_pos (by decide) (count_pos S G)

theorem weight_range (x : X) : (sectorWeight a d x : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  have h : (0:ℝ) < sector S G := by exact_mod_cast sector_pos S G
  have h' : (sector S G : ℝ) = 2 * shift S G := by unfold shift sector; push_cast; ring
  obtain ⟨hlo,hhi⟩ := abs_le.mp (rounded_bound a d x)
  rw [sectorWeight]
  push_cast
  exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).mpr (by linarith)⟩

theorem weight_correct (x : X) :
    (sectorWeight a d x : ℝ) * sector S G = rounded a d x + (shift S G : ℝ) := by
  have h : (0:ℝ) < sector S G := by exact_mod_cast sector_pos S G
  rw [sectorWeight]
  push_cast
  exact div_mul_cancel₀ _ h.ne'

variable {N : Type} [Fintype X] [Fintype N] [DecidableEq N]

theorem fee_aggregate (P : Law (N → X)) :
    let f := (∑ x, P.mass x * ∑ i, (sectorWeight a d (x i) : ℝ)) * sector S G
    let r := (∑ x, P.mass x * ∑ i, d.fee a (x i)) + Fintype.card N * (shift S G : ℝ)
    |f-r| ≤ Fintype.card N := by
  dsimp only
  have he : (∑ x, P.mass x * ∑ i, (sectorWeight a d (x i) : ℝ)) * sector S G =
      E P (fun x => ∑ i, ((rounded a d (x i) : ℝ) - d.fee a (x i))) +
      (E P (fun x => ∑ i, d.fee a (x i)) + Fintype.card N * (shift S G : ℝ)) := by
    rw [sum_mul]
    simp_rw [mul_assoc, sum_mul, weight_correct]
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_sub_distrib]
    change E P (fun x => (∑ i, (rounded a d (x i):ℝ)) + Fintype.card N * (shift S G : ℝ)) = _
    rw [E_add,E_const,E_sub]
    ring
  rw [he, E, E, add_sub_cancel_right]
  refine (abs_E P (fun x => ∑ i, ((rounded a d (x i) : ℝ) - d.fee a (x i)))).trans ?_
  refine le_trans (E_mono P (g := fun _ => (Fintype.card N : ℝ)) ?_) (E_const _ _).le
  intro x
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => rounded_error a d (x i)).trans_eq
    (by simp))

abbrev BobBasis (S G C Z : Type) [Fintype S] [Fintype G] :=
  QGapFee.Charged (Packet (S × G) ((S → C) × Z)) (sector S G)
abbrev EveBasis (S G : Type) := Packet (S × G) Unit

variable [DecidableEq X] [DecidableEq S] [DecidableEq G] [Fintype C] [DecidableEq C]
    [Fintype Z] [DecidableEq Z]

noncomputable def receiver := QGapFee.charged (d.xi a) (sector S G) (sectorWeight a d)

omit [Fintype X] [DecidableEq X] in
theorem receiver_states : States (receiver a d) :=
  QGapFee.charged_states (d.xi_states a) _ _ (weight_range a d)

omit [DecidableEq X] in
theorem charged_score (P : Law (N → X)) :
    let f := bits (ideal P.mass (receiver a d) (d.zeta a))
    let r := d.score a P + Fintype.card N * (shift S G : ℝ)
    r - Fintype.card N ≤ f ∧ f ≤ r + 2 * Fintype.card N := by
  dsimp only [Data.score]
  have h := QGapFee.shifted P.nonneg P.total (d.xi_states a) (d.zeta a) (sector S G) _ (weight_range a d)
  have hu := fee_aggregate a d P
  dsimp only at h hu
  unfold receiver
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  constructor <;> linarith only [h.1, h.2, hl, hr]

end QuantumCapacity.Signal
