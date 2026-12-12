import QGapCompilerQ19
import QuantumCapacity.Coding.Theorem
import QuantumCapacity.Entropy.Basic

/-!
The compiler evaluates unnormalized Choi matrices and the coding theorem
evaluates trace-preserving completely positive maps. We identify both
optimization sets exactly, for arbitrary finite input and output spaces.
-/
noncomputable section
namespace QGapCompiler
open QIT QuantumCapacity

variable {A B R R' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R'] {J : Choi A B}

/-- The unnormalized input-first Choi matrix induces the full CPTP map. -/
def Channel.toQIT (h : Channel J) : QIT.Channel A B where
  map := MatrixMap.ofChoiMatrix J
  completelyPositive := MatrixMap.ofChoiMatrix_isCompletelyPositive h.positive
  tracePreserving := by
    rw [MatrixMap.isTracePreserving_iff_partialTraceB_choi, MatrixMap.choi_ofChoiMatrix]
    ext i j
    rw [Matrix.one_apply]
    exact h.tp i j
  mapsPositive := MatrixMap.isCompletelyPositive_mapsPositive _
    (MatrixMap.ofChoiMatrix_isCompletelyPositive h.positive)

@[simp] theorem Channel.toQIT_choi (h : Channel J) : h.toQIT.map.choi = J :=
  MatrixMap.choi_ofChoiMatrix J

theorem channel_of_qit (N : QIT.Channel A B) : Channel N.map.choi := by
  refine ⟨N.completelyPositive, fun i j => ?_⟩
  have ht := (MatrixMap.isTracePreserving_iff_partialTraceB_choi N.map).mp N.tracePreserving
  change partialTraceB N.map.choi i j = _
  rw [ht, Matrix.one_apply]

theorem Channel.toQIT_unique (h : Channel J) (N : QIT.Channel A B) (he : N.map.choi = J) :
    N = h.toQIT := by
  apply Coding.channel_ext
  intro i j b d
  exact congrArg (fun K : Choi A B => K (i,b) (j,d)) (he.trans h.toQIT_choi.symm)

namespace Operational

abbrev pack (A : Type*) (n : ℕ) : (Fin n → A) ≃ TensorPower A n :=
  (tensorPowerEquiv n).symm

/-- Read a tensor-power Choi matrix in the compiler's word order. -/
theorem choi_power (N : QIT.Channel A B) (n : ℕ) (x y : Fin n → A) (b c : Fin n → B) :
    (N.tensorPower n).map.choi (pack A n x, pack B n b) (pack A n y, pack B n c) =
    stack (fun _ : Fin n => N.map.choi) (x,b) (y,c) := by
  change Coding.entry (N.tensorPower n) (pack A n x) (pack A n y) (pack B n b) (pack B n c) =
    ∏ i, Coding.entry N (x i) (y i) (b i) (c i)
  induction n with
  | zero =>
    rw [Finset.prod_of_isEmpty]
    change Matrix.single PUnit.unit PUnit.unit (1:ℂ) PUnit.unit PUnit.unit = 1
    simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    refine (Coding.entry_prod N (N.tensorPower n) (pack A (n+1) x) (pack A (n+1) y)
      (pack B (n+1) b) (pack B (n+1) c)).trans ?_
    exact congrArg (fun z => Coding.entry N (x 0) (y 0) (b 0) (c 0) * z)
      (ih (Fin.tail x) (Fin.tail y) (Fin.tail b) (Fin.tail c))

omit [Fintype R] [DecidableEq R] in
/-- For an arbitrary joint state, the output on the right wire agrees
entry by entry, including all off-diagonal reference blocks. -/
theorem act_power (N : QIT.Channel A B) (n : ℕ) (e : R ≃ R')
    (ρ : QIT.State (R' × TensorPower A n)) :
    act (stack (fun _ : Fin n => N.map.choi))
        (ρ.matrix.submatrix (e.prodCongr (pack A n)) (e.prodCongr (pack A n))) =
      (Coding.right (N.tensorPower n) ρ).matrix.submatrix
        (e.prodCongr (pack B n)) (e.prodCongr (pack B n)) := by
  ext ⟨r,b⟩ ⟨s,c⟩
  rw [Matrix.submatrix_apply, Coding.right_matrix]
  rw [← MatrixMap.ofChoiMatrix_choi (N.tensorPower n).map]
  change (∑ x, ∑ y, ρ.matrix (e r, pack A n x) (e s, pack A n y) *
      stack (fun _ : Fin n => N.map.choi) (x,b) (y,c)) =
    ∑ x, ∑ y, ρ.matrix (e r,x) (e s,y) *
      (N.tensorPower n).map.choi (x,pack B n b) (y,pack B n c)
  rw [← (pack A n).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (pack A n).sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun z => ρ.matrix (e r, pack A n x) (e s, pack A n y) * z)
    (choi_power N n x y b c).symm

omit [DecidableEq R] in
/-- The discarded reference is represented by a unit factor. -/
theorem S_discard (ρ : QIT.State (R' × B)) (e : R ≃ R') (f : A ≃ B) :
    Entropy.S (discard (ρ.matrix.submatrix (e.prodCongr f) (e.prodCongr f))) =
      ρ.marginalB.vonNeumann := by
  let g : Unit × A ≃ B := (Equiv.punitProd A).trans f
  refine Eq.trans ?_ (Entropy.S_reindex ρ.marginalB g)
  apply congrArg Entropy.S
  ext i j
  exact e.sum_comp (fun r => ρ.matrix (r,f i.2) (r,f j.2))

/-- The entropy conversion from nats to bits has the same sign and scale
on both sides. The reference can be independently indexed. -/
theorem referenceInfo_eq (N : QIT.Channel A B) (n : ℕ) (e : R ≃ R')
    (ψ : PureVector (R' × TensorPower A n)) :
    referenceInfo N.map.choi
      (ψ.state.matrix.submatrix (e.prodCongr (pack A n)) (e.prodCongr (pack A n))) =
      (N.tensorPower n).coherentInformationFor ψ := by
  unfold referenceInfo
  dsimp only
  rw [act_power, bits, sub_div]
  change Entropy.S _ - Entropy.S _ = (Coding.right (N.tensorPower n) ψ.state).coherentInformation
  rw [S_discard, Entropy.S_reindex, QIT.State.coherentInformation_eq]

/-- All normalized rank-one tests are represented by pure vectors and every
pure vector gives a test. No choice of phases is needed across tests. -/
theorem tests_iff (e : A ≃ B) (M : Square A) :
    Density M ∧ Pure M ↔
      ∃ ψ : PureVector B, M = ψ.state.matrix.submatrix e e := by
  constructor
  · rintro ⟨hd, u, hu⟩
    have hm : M = rankOneMatrix u := by
      ext i j
      rw [rankOneMatrix_apply, hu]
    let φ : PureVector A := ⟨u, hm ▸ hd.total⟩
    refine ⟨φ.reindex e, ?_⟩
    rw [PureVector.reindex_state, QIT.State.reindex_matrix]
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact congrArg (fun Y : Square A => Y i j) hm
  · rintro ⟨ψ, rfl⟩
    have h : Density (ψ.state.reindex e.symm).matrix :=
      ⟨(ψ.state.reindex e.symm).pos, (ψ.state.reindex e.symm).trace_eq_one⟩
    refine ⟨h, fun i => ψ.amp (e i), ?_⟩
    exact fun i j => ψ.state_matrix_apply (e i) (e j)

/-- Equality of the complete optimization domains of values, before
taking any supremum. Both references have the full input dimension. -/
theorem block_values (N : QIT.Channel A B) (n : ℕ) :
    Set.range (fun M : Inputs n A => referenceInfo N.map.choi M.val) =
      (N.tensorPower n).coherentInformationValues := by
  let e := (pack A n).prodCongr (pack A n)
  ext z
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨ψ,hψ⟩ := (tests_iff e M.val).mp M.property
    refine ⟨ψ, ?_⟩
    dsimp only
    rw [hψ]
    exact (referenceInfo_eq N n (pack A n) ψ).symm
  · rintro ⟨ψ, rfl⟩
    refine ⟨⟨ψ.state.matrix.submatrix e e, (tests_iff e _).mpr ⟨ψ,rfl⟩⟩, ?_⟩
    exact referenceInfo_eq N n (pack A n) ψ

theorem block_eq (N : QIT.Channel A B) (n : ℕ) :
    a N.map.choi n = (N.tensorPower n).coherentInformation :=
  congrArg sSup (block_values N n)

/-- Successor indexing lists exactly the positive block lengths. -/
theorem rate_values (N : QIT.Channel A B) :
    Set.range (fun n : ℕ => a N.map.choi (n + 1) / ((n:ℝ) + 1)) =
      N.regularizedCoherentInformationValues := by
  ext z
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n+1, Nat.succ_pos n, by simp only [block_eq, Nat.cast_succ]⟩
  · rintro ⟨n, hn, rfl⟩
    cases n with
    | zero => exact False.elim (lt_irrefl 0 hn)
    | succ n => exact ⟨n, by simp only [block_eq, Nat.cast_succ]⟩

theorem regularized_eq (N : QIT.Channel A B) :
    regularized N.map.choi = N.regularizedCoherentInformation :=
  congrArg sSup (rate_values N)

theorem capacity_eq [Nonempty A] (N : QIT.Channel A B) :
    N.quantumCapacity = regularized N.map.choi :=
  (Coding.capacity_eq_regularized N).trans (regularized_eq N).symm

end Operational

theorem Channel.block_eq (h : Channel J) (n : ℕ) :
    a J n = (h.toQIT.tensorPower n).coherentInformation := by
  simpa only [h.toQIT_choi] using Operational.block_eq h.toQIT n

/-- Agreement for every valid complex Choi matrix of a finite channel
with nonempty input. No restriction to the construction of Q14–Q19. -/
theorem Channel.regularized_eq_quantumCapacity [Nonempty A] (h : Channel J) :
    regularized J = h.toQIT.quantumCapacity := by
  rw [Operational.capacity_eq, h.toQIT_choi]

#print axioms Channel.toQIT_choi
#print axioms Operational.block_values
#print axioms Channel.block_eq
#print axioms Channel.regularized_eq_quantumCapacity

end QGapCompiler
end
