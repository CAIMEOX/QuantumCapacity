import QuantumCapacity.Coding.Coherent

/-! Local channels, marginalization and distance on a bipartite state. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped Matrix

variable {A B C R S : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

abbrev dist (ρ σ : State A) := ρ.normalizedTraceDistance σ

def left (D : Channel A B) (ρ : State (A × R)) : State (B × R) :=
  (D.prod (Channel.idChannel R)).applyState ρ

def right (D : Channel A B) (ρ : State (R × A)) : State (R × B) :=
  ((Channel.idChannel R).prod D).applyState ρ

def swap (ρ : State (R × A)) := ρ.reindex (Equiv.prodComm R A)

theorem left_matrix (D : Channel A B) (ρ : State (A × R)) (i j : B × R) :
    (left D ρ).matrix i j = D.map (fun k l => ρ.matrix (k, i.2) (l, j.2)) i.1 j.1 :=
  MatrixMap.kron_idChannel_apply_slice D.map ρ.matrix i j

theorem right_matrix (D : Channel A B) (ρ : State (R × A)) (i j : R × B) :
    (right D ρ).matrix i j = D.map (fun k l => ρ.matrix (i.1, k) (j.1, l)) i.2 j.2 :=
  MatrixMap.kron_idChannel_left_apply_slice D.map ρ.matrix i j

theorem left_comp (D : Channel A B) (F : Channel B C) (ρ : State (A × R)) :
    left (F.comp D) ρ = left F (left D ρ) := by
  apply State.ext
  ext i j
  simp only [left_matrix]
  rfl

theorem right_comp (D : Channel A B) (F : Channel B C) (ρ : State (R × A)) :
    right (F.comp D) ρ = right F (right D ρ) := by
  apply State.ext
  ext i j
  simp only [right_matrix]
  rfl

theorem left_right (D : Channel A B) (F : Channel R S) (ρ : State (A × R)) :
    left D (right F ρ) = right F (left D ρ) := by
  apply State.ext
  change D.map.kron (Channel.idChannel S).map (((Channel.idChannel A).map.kron F.map) ρ.matrix) =
    ((Channel.idChannel B).map.kron F.map) (D.map.kron (Channel.idChannel R).map ρ.matrix)
  rw [MatrixMap.kron_comp_apply_general, MatrixMap.kron_comp_apply_general]
  simp only [Channel.idChannel_map_eq_linearMap_id, LinearMap.comp_id, LinearMap.id_comp]

theorem swap_left (D : Channel A B) (ρ : State (A × R)) :
    swap (left D ρ) = right D (swap ρ) := by
  apply State.ext
  ext i j
  rw [right_matrix]
  change (left D ρ).matrix (i.2, i.1) (j.2, j.1) = _
  rw [left_matrix]
  rfl

theorem swap_swap (ρ : State (A × B)) : swap (swap ρ) = ρ := State.ext rfl
theorem swap_marginal (ρ : State (A × B)) : (swap ρ).marginalB = ρ.marginalA := State.ext rfl

theorem dist_reindex (e : A ≃ B) (ρ σ : State A) :
    dist (ρ.reindex e) (σ.reindex e) = dist ρ σ := by
  unfold dist State.normalizedTraceDistance normalizedTraceDistance traceNormDistance
  rw [State.reindex_matrix, State.reindex_matrix]
  exact congrArg ((1/2 : ℝ) * ·) (traceNorm_submatrix_equiv e.symm (ρ.matrix - σ.matrix))

theorem dist_left (D : Channel A B) (ρ σ : State (A × R)) :
    dist (left D ρ) (left D σ) ≤ dist ρ σ :=
  Channel.normalizedTraceDistance_applyState_le _ _ _

theorem dist_right (D : Channel A B) (ρ σ : State (R × A)) :
    dist (right D ρ) (right D σ) ≤ dist ρ σ :=
  Channel.normalizedTraceDistance_applyState_le _ _ _

theorem dist_marginalA (ρ σ : State (R × A)) :
    dist ρ.marginalA σ.marginalA ≤ dist ρ σ := by
  simpa only [Channel.traceOutRight_applyState] using
    (Channel.traceOutRight R A).normalizedTraceDistance_applyState_le ρ σ

theorem dist_marginalB (ρ σ : State (R × A)) :
    dist ρ.marginalB σ.marginalB ≤ dist ρ σ := by
  simpa only [Channel.traceOutLeft_applyState] using
    (Channel.traceOutLeft R A).normalizedTraceDistance_applyState_le ρ σ

theorem left_isometry (V : ReferenceIsometry A B) (ψ : PureVector (A × R)) :
    left (Channel.ofReferenceIsometry V) ψ.state = (V.applyPureVector ψ).state := by
  apply State.ext
  rw [left, Channel.ofReferenceIsometry_prod_id_applyState_matrix]
  exact (V.rankOne_applyAmp ψ.amp).symm

theorem right_isometry (V : ReferenceIsometry A B) (ψ : PureVector (R × A)) :
    right (Channel.ofReferenceIsometry V) ψ.state = (V.applyPureVectorRight ψ).state := by
  apply State.ext
  rw [V.rankOne_applyPureVectorRight]
  exact MatrixMap.kron_id_ofReferenceIsometry_apply_eq_applyMatrixRight V _

theorem left_discard (ρ : State (R × (A × B))) :
    left (Channel.traceOutLeft R A) (ρ.reindex (Equiv.prodAssoc R A B).symm) =
      ρ.marginalB := by
  apply State.ext
  ext i j
  rw [left_matrix]
  rfl

end QuantumCapacity.Coding
end
