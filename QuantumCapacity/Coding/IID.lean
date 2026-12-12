import QuantumCapacity.Coding.Tensor
import QuantumCapacity.Coding.Smoothing
import QuantumCapacity.Coding.Converse

/-! Rates below one-copy coherent information are achievable at every
sufficiently large block length. The smoothing projectors are proof
devices; the code still uses exactly n copies of the given channel. -/
noncomputable section
namespace QuantumCapacity.Coding

open QIT Filter
open scoped ComplexOrder MatrixOrder Topology
universe u v w
variable {A : Type u} {B : Type v} {R : Type w}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

lemma exp_budget {r a b ε : ℝ} (he : 0 < ε) (h : r + b < a) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ) ^ ((n:ℝ) * r) * 2 ^ ((n:ℝ) * b) *
      (4 * 2 ^ (-((n:ℝ) * a))) ≤ ε ^ 2 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (r + b - a))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h))
  filter_upwards [ht.eventually (eventually_lt_nhds (show (0:ℝ) < ε ^ 2 / 4 by positivity))]
    with n hn
  have h2 : (0:ℝ) < 2 := by norm_num
  change ((2:ℝ) ^ (r + b - a)) ^ n < ε ^ 2 / 4 at hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le] at hn
  rw [show (r + b - a) * (n:ℝ) = n * r + n * b + -(n*a) by ring,
    Real.rpow_add h2, Real.rpow_add h2] at hn
  linarith

theorem environment_rate (V : ReferenceIsometry A (B × R))
    (ψ : PureVector (A × A)) :
    let ρ := right V.complementaryChannel ψ.state
    V.outputChannel.coherentInformationFor ψ = ρ.vonNeumann - ρ.marginalB.vonNeumann := by
  dsimp only
  rw [environment_entropy, right, State.marginalB_applyState_prod, coherent_dilation]

theorem iid_codes (V : ReferenceIsometry A (B × R)) (ψ : PureVector (A × A))
    {r ε : ℝ} (hr : r < V.outputChannel.coherentInformationFor ψ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Type u) [Fintype M] [DecidableEq M] [Nonempty M],
      (Fintype.card M : ℝ) ≤ 2 ^ ((n : ℝ) * r) →
      ∃ code : EntanglementTransmissionCode (V.outputChannel.tensorPower n) M M M,
        code.error ≤ ε := by
  let ρ := right V.complementaryChannel ψ.state
  have hr' : r < ρ.vonNeumann - ρ.marginalB.vonNeumann := (environment_rate V ψ) ▸ hr
  let a := (ρ.vonNeumann - ρ.marginalB.vonNeumann - r) / 3
  have ha : 0 < a := by unfold a; linarith
  have hgap : r + (ρ.marginalB.vonNeumann + a) < ρ.vonNeumann - a := by unfold a; linarith
  let δ := min (1/2 : ℝ) (ε^2 / 32)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have h₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h₂ : 4 * √(2 * δ) ≤ ε := by
    have hs : √(2 * δ) ≤ ε/4 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [show δ ≤ ε^2/32 from min_le_right _ _]⟩
    linarith
  have hb := exp_budget (show 0 < δ/2 by positivity) hgap
  filter_upwards [smooth_iid ρ ha (show 0 < δ/4 by positivity), hb] with n hsm hsmall
  intro M _ _ _ hm
  obtain ⟨σ, P, hp, hi, hx, hd, hdim, hpur⟩ := hsm
  have hcost : (Fintype.card M : ℝ) * P.trace.re * hilbertSchmidtSq σ.matrix ≤ (δ/2)^2 := by
    have ht := (Complex.nonneg_iff.mp hp.trace_nonneg).1
    have hh := hilbertSchmidtSq_nonneg σ.matrix
    rw [mul_sub (n : ℝ) ρ.vonNeumann a] at hsmall
    exact (mul_le_mul (mul_le_mul hm hdim ht (by positivity)) hpur hh (by positivity)).trans hsmall
  have hd' : 2 * dist (right (repeated V n).complementaryChannel (iidVector ψ n).state) σ +
      δ/2 ≤ δ := by
    rw [repeated_complement, iid_output]
    change 2 * dist (ρ.tensorPowerBipartite n) σ + _ ≤ _
    linarith
  rw [← repeated_output]
  obtain ⟨C,hC⟩ := coding_of_smoothing M (repeated V n) (iidVector ψ n)
    σ P hp hi hx (by positivity) h₁ hd' hcost
  exact ⟨C, hC.trans h₂⟩

theorem rate_floor {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, r - δ ≤ log2 ((2:ℝ) ^ ⌊(n:ℝ)*r⌋₊) / n ∧
      ((2:ℝ)^⌊(n:ℝ)*r⌋₊) ≤ 2 ^ ((n:ℝ) * r) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ))] with n hn hd
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [log2, Real.log_pow, mul_div_cancel_right₀ _ hlog.ne', le_div_iff₀ ht]
    have h₁ := (div_le_iff₀ hδ).mp hd
    linarith [Nat.lt_floor_add_one ((n:ℝ) * r)]
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))

theorem direct_for_pure (N : Channel A B) [Nonempty A] (ψ : PureVector (A × A)) :
    N.IsAchievableQuantumRate (N.coherentInformationFor ψ) := by
  set r := N.coherentInformationFor ψ
  by_cases h : r ≤ 0
  · exact (zero_achievable N).mono h
  have hr : 0 < r := lt_of_not_ge h
  intro δ hδ ε hε
  let q := max (r - δ/2) 0
  have hq : q < N.krausStinespring.outputChannel.coherentInformationFor ψ := by
    rw [Channel.krausStinespring_outputChannel]
    exact max_lt (by change r - δ/2 < r; linarith) hr
  have hcode := iid_codes N.krausStinespring ψ hq hε
  rw [Channel.krausStinespring_outputChannel] at hcode
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    (hcode.and (rate_floor (r := q) (le_max_right _ _) (show 0 < δ/2 by positivity)))
  refine ⟨n₀, fun n hn _ => ?_⟩
  obtain ⟨hc, hl, hu⟩ := hn₀ n hn
  let k := ⌊(n:ℝ)*q⌋₊
  let M := ULift.{u} (Fin (2^k))
  have hM : (Fintype.card M : ℝ) = (2:ℝ)^k := by simp [M]
  have hpos : 0 < Fintype.card M := by simp [M]
  let : Nonempty M := Fintype.card_pos_iff.mp hpos
  obtain ⟨C, hC⟩ := hc M (by rw [hM]; exact hu)
  refine ⟨M, inferInstance, inferInstance, inferInstance, C, ?_, hC⟩
  change r - δ ≤ log2 (Fintype.card M) / n
  rw [hM]
  refine le_trans ?_ hl
  have : r - δ/2 ≤ q := le_max_left _ _
  linarith

theorem direct_one_copy (N : Channel A B) [Nonempty A] :
    N.coherentInformation ≤ N.quantumCapacity := by
  apply csSup_le N.coherentInformationValues_nonempty
  rintro _ ⟨ψ,rfl⟩
  exact achievable_le_capacity N (direct_for_pure N ψ)

end QuantumCapacity.Coding
end
