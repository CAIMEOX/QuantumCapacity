import QuantumCapacity.Coding.IID
import QuantumCapacity.Coding.Grouping

/-! The finite-dimensional memoryless quantum coding theorem in the
unassisted entanglement transmission model of Lean-QIT. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT Filter

universe u v
variable {A : Type u} {B : Type v} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma padding_rate {r δ x : ℝ} {m n : ℕ}
    (hr : 0 ≤ r) (hd : 0 < δ) (hm : 0 < m) (hn : 0 < n) (hk : 0 < m / n)
    (hlarge : 2*r/δ ≤ m) (hx : r - n * δ / 2 ≤ x / ((m / n : ℕ) : ℝ)) :
    r / (n:ℝ) - δ ≤ x / m := by
  let k := ((m/n : ℕ) : ℝ)
  have h₁ : k * n ≤ (m : ℝ) := by unfold k; exact_mod_cast Nat.div_mul_le_self m n
  have h₂ : (m:ℝ) < k*n + n := by unfold k; exact_mod_cast Nat.lt_div_mul_add (a := m) hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by unfold k; exact_mod_cast hk
  have hcost := (le_div_iff₀ hk').mp hx
  have hmargin := (div_le_iff₀ hd).mp hlarge
  rw [le_div_iff₀ (by positivity : 0 < (m : ℝ)), sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add,
    div_le_iff₀ hn']
  have h₃ : r * k + r ≤ x + δ * m := by
    linarith [mul_le_mul_of_nonneg_left h₁ hd.le]
  linarith [mul_le_mul_of_nonneg_right h₃ hn'.le, mul_le_mul_of_nonneg_left h₂.le hr]

/-- A code family for a superchannel gives a family for every sufficiently
large physical length, not merely a subsequence of multiples. -/
theorem ungroup (N : Channel A B) [Nonempty A] {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : (N.tensorPower n).IsAchievableQuantumRate r) :
    N.IsAchievableQuantumRate (r / n) := by
  by_cases h : r ≤ 0
  · exact (zero_achievable N).mono (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
  intro δ hδ ε hε
  obtain ⟨k₀, hk₀⟩ := hr (n * δ / 2) (by positivity) ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (2*r/δ)
  refine ⟨max m₀ ((k₀ + 1) * n), fun m hm hmpos => ?_⟩
  have hk : k₀ + 1 ≤ m / n := (Nat.le_div_iff_mul_le hn).mpr ((le_max_right _ _).trans hm)
  have hlarge : 2*r/δ ≤ m :=
    hm₀.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hm))
  obtain ⟨M, iF, iD, iN, C, hrate, herr⟩ := hk₀ (m/n) (by omega) (by omega)
  obtain ⟨c, he⟩ := (simulate_blocks N m n).pullback C
  refine ⟨M, iF, iD, iN, c, ?_, he.le.trans herr⟩
  exact padding_rate (x := log2 (Fintype.card M)) (le_of_not_ge h) hδ hmpos hn (by omega)
    hlarge hrate

/-- Each physical input/reference witness of any fixed block length
gives a lower bound on the operational capacity. -/
theorem block_direct (N : Channel A B) [Nonempty A] {n : ℕ} (hn : 0 < n)
    (ψ : PureVector (TensorPower A n × TensorPower A n)) :
    (N.tensorPower n).coherentInformationFor ψ / n ≤ N.quantumCapacity := by
  let : Nonempty (TensorPower A n) := tensorPower_nonempty_of_nonempty n
  exact achievable_le_capacity N (ungroup N hn (direct_for_pure _ ψ))

theorem direct (N : Channel A B) [Nonempty A] :
    N.regularizedCoherentInformation ≤ N.quantumCapacity := by
  apply csSup_le N.regularizedCoherentInformationValues_nonempty
  rintro _ ⟨n, hn, rfl⟩
  let : Nonempty (TensorPower A n) := tensorPower_nonempty_of_nonempty n
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  apply csSup_le (N.tensorPower n).coherentInformationValues_nonempty
  rintro _ ⟨ψ, rfl⟩
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp (block_direct N hn ψ)

/-- Q1. The operational supremum equals the supremum of all normalized
coherent-information optima. No assumption of finite attainment. -/
theorem capacity_eq_regularized (N : Channel A B) [Nonempty A] :
    N.quantumCapacity = N.regularizedCoherentInformation :=
  le_antisymm (weak_converse N) (direct N)

theorem capacity_le_iff (N : Channel A B) [Nonempty A] (q : ℝ) :
    N.quantumCapacity ≤ q ↔
      ∀ n : ℕ, 0 < n → (N.tensorPower n).coherentInformation / (n : ℝ) ≤ q :=
  by rw [capacity_eq_regularized, regularized_le_iff_blocks]

theorem capacity_lower (N : Channel A B) [Nonempty A] {n : ℕ} (hn : 0 < n)
    {E : Type*} [Fintype E] [DecidableEq E]
    (V : ReferenceIsometry (TensorPower A n) (TensorPower B n × E))
    (hV : V.outputChannel = N.tensorPower n) (ρ : State (TensorPower A n)) :
    ((V.outputChannel.applyState ρ).vonNeumann -
      (V.complementaryChannel.applyState ρ).vonNeumann) / n ≤ N.quantumCapacity := by
  have h := coherent_rate_le V ρ
  have hblock := (capacity_le_iff N _).mp le_rfl n hn
  rw [← hV] at hblock
  exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans hblock

#print axioms capacity_eq_regularized

end QuantumCapacity.Coding

/-- Operational block criterion with no external coding assumption. -/
theorem QuantumCapacity.capacity_le_iff_blocks {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (N : QIT.Channel A B) [Nonempty A] (q : ℝ) :
    N.quantumCapacity ≤ q ↔
      ∀ n : ℕ, 0 < n → (N.tensorPower n).coherentInformation / (n : ℝ) ≤ q :=
  QuantumCapacity.Coding.capacity_le_iff N q

end
