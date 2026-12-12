import QuantumCapacity.Coding.Local

/-! Exact tensor-power bookkeeping. The zero power is the unit system;
every higher power has one new factor on the left. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped Matrix Kronecker

variable {A B E C D F R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]

def entry (N : Channel A B) (i j : A) (b d : B) : ℂ :=
  N.map (Matrix.single i j (1:ℂ)) b d

theorem channel_ext {N N' : Channel A B} (h : ∀ i j b d, entry N i j b d = entry N' i j b d) :
    N = N' := by
  have hm : N.map = N'.map := by
    rw [← MatrixMap.ofChoiMatrix_choi N.map, ← MatrixMap.ofChoiMatrix_choi N'.map]
    congr 1
    ext p q
    exact h p.1 q.1 p.2 q.2
  cases N
  cases N'
  cases hm
  rfl

theorem entry_prod (N : Channel A B) (N' : Channel C D) (i j : A × C) (b d : B × D) :
    entry (N.prod N') i j b d = entry N i.1 j.1 b.1 d.1 * entry N' i.2 j.2 b.2 d.2 := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  rw [entry, single_prod_eq_kronecker_single, Channel.prod_map_kronecker]
  rfl

omit [DecidableEq B] [Fintype B] in
theorem lift_entry (W : Matrix B A ℂ) (i j : A) (b d : B) :
    (W * Matrix.single i j (1:ℂ) * Wᴴ) b d = W b i * star (W d j) := by
  simp [Matrix.mul_apply, Matrix.single, ite_and, mul_ite, ite_mul]

theorem entry_output (V : ReferenceIsometry A (B × E)) (i j : A) (b d : B) :
    entry V.outputChannel i j b d = ∑ e, V.matrix (b,e) i * star (V.matrix (d,e) j) := by
  rw [entry, ReferenceIsometry.outputChannel_map]
  simp only [partialTraceB, lift_entry]

theorem entry_complement (V : ReferenceIsometry A (B × E)) (i j : A) (e f : E) :
    entry V.complementaryChannel i j e f = ∑ b, V.matrix (b,e) i * star (V.matrix (b,f) j) := by
  rw [entry, ReferenceIsometry.complementaryChannel_map]
  simp only [partialTraceA, lift_entry]

def paired (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) :
    ReferenceIsometry (A × C) ((B × D) × E × F) :=
  (V.prod W).reindexOutput (Equiv.prodProdProdComm B E D F)

theorem paired_entry (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (y : (B × D) × E × F) (x : A × C) :
    (paired V W).matrix y x = V.matrix (y.1.1, y.2.1) x.1 * W.matrix (y.1.2, y.2.2) x.2 := rfl

theorem paired_output (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) :
    (paired V W).outputChannel = V.outputChannel.prod W.outputChannel := by
  apply channel_ext
  intro i j b d
  simp only [entry_prod, entry_output, Fintype.sum_prod_type, paired_entry, star_mul,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

theorem paired_complement (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F)) :
    (paired V W).complementaryChannel = V.complementaryChannel.prod W.complementaryChannel := by
  apply channel_ext
  intro i j e f
  simp only [entry_prod, entry_complement, Fintype.sum_prod_type, paired_entry, star_mul,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

/-- Every n-fold isometry has the expected two product channels. -/
def repeated (V : ReferenceIsometry A (B × E)) (n : ℕ) :
    ReferenceIsometry (TensorPower A n) (TensorPower B n × TensorPower E n) :=
  (V.tensorPower n).reindexOutput (tensorPowerProdEquiv B E n)

theorem repeated_succ (V : ReferenceIsometry A (B × E)) (n : ℕ) :
    repeated V (n+1) = paired V (repeated V n) := by
  have hm : (repeated V (n+1)).matrix = (paired V (repeated V n)).matrix := by
    ext i j; rfl
  cases h : repeated V (n+1)
  cases h' : paired V (repeated V n)
  rw [h, h'] at hm
  cases hm
  rfl

theorem channel_subsingleton [Subsingleton B] [Nonempty B] (N N' : Channel A B) :
    N = N' := by
  apply channel_ext
  intro i j b d
  let : Unique B := ⟨⟨b⟩, fun _ => Subsingleton.elim _ _⟩
  have h := (N.tracePreserving (Matrix.single i j 1)).trans
    (N'.tracePreserving (Matrix.single i j 1)).symm
  rw [Matrix.trace, Matrix.trace, Fintype.sum_unique, Fintype.sum_unique,
    Matrix.diag_apply, Matrix.diag_apply] at h
  rw [Subsingleton.elim b default, Subsingleton.elim d default]
  exact h

theorem repeated_output (V : ReferenceIsometry A (B × E)) (n : ℕ) :
    (repeated V n).outputChannel = V.outputChannel.tensorPower n := by
  induction n with
  | zero =>
    let : Unique (TensorPower B 0) := inferInstanceAs (Unique PUnit)
    exact channel_subsingleton _ _
  | succ n ih =>
    rw [repeated_succ]
    exact (paired_output V (repeated V n)).trans (congrArg (V.outputChannel.prod) ih)

theorem repeated_complement (V : ReferenceIsometry A (B × E)) (n : ℕ) :
    (repeated V n).complementaryChannel = V.complementaryChannel.tensorPower n := by
  induction n with
  | zero =>
    let : Unique (TensorPower E 0) := inferInstanceAs (Unique PUnit)
    exact channel_subsingleton _ _
  | succ n ih =>
    rw [repeated_succ]
    exact (paired_complement V (repeated V n)).trans (congrArg (V.complementaryChannel.prod) ih)


theorem state_unique [Unique A] (ρ σ : State A) : ρ = σ := by
  have h := ρ.trace_eq_one.trans σ.trace_eq_one.symm
  rw [Matrix.trace, Matrix.trace, Fintype.sum_unique, Fintype.sum_unique,
    Matrix.diag_apply, Matrix.diag_apply] at h
  apply State.ext
  ext i j
  rwa [Subsingleton.elim i default, Subsingleton.elim j default]

/-- A product of entangled reference-input states, with wires grouped by
party. The channel acts only on the inputs. -/
theorem right_tensor (N : Channel A B) (ρ : State (R × A)) (n : ℕ) :
    right (N.tensorPower n) (ρ.tensorPowerBipartite n) =
      (right N ρ).tensorPowerBipartite n := by
  induction n with
  | zero =>
    let : Unique (TensorPower R 0 × TensorPower B 0) :=
      ⟨⟨(PUnit.unit, PUnit.unit)⟩, by rintro ⟨⟨⟩,⟨⟩⟩; rfl⟩
    exact state_unique _ _
  | succ n ih =>
    apply State.ext
    ext p q
    have h (i j : TensorPower R n × TensorPower B n) :
        (N.tensorPower n).map (ReferenceIsometry.rightBlock
          (ρ.tensorPowerBipartite n).matrix i.1 j.1) i.2 j.2 =
        ((right N ρ).tensorPowerBipartite n).matrix i j := by
      rw [← ih, right_matrix]
      rfl
    rw [right_matrix]
    change (R × TensorPower R n) × (B × TensorPower B n) at p q
    let u := (p.1.1,p.2.1)
    let v := (q.1.1,q.2.1)
    let z := (p.1.2,p.2.2)
    let w := (q.1.2,q.2.2)
    let X := ReferenceIsometry.rightBlock ρ.matrix u.1 v.1
    let Y := ReferenceIsometry.rightBlock (ρ.tensorPowerBipartite n).matrix z.1 w.1
    change (N.prod (N.tensorPower n)).map (Matrix.kronecker X Y) (u.2,z.2) (v.2,w.2) =
      (right N ρ).matrix u v * ((right N ρ).tensorPowerBipartite n).matrix z w
    rw [Channel.prod_map_kronecker, right_matrix]
    exact congrArg (fun x => N.map X u.2 v.2 * x) (h z w)

def iidVector (ψ : PureVector (R × A)) (n : ℕ) :
    PureVector (TensorPower R n × TensorPower A n) :=
  (ψ.tensorPower n).reindex (tensorPowerProdEquiv R A n)

theorem iid_output (N : Channel A B) (ψ : PureVector (R × A)) (n : ℕ) :
    right (N.tensorPower n) (iidVector ψ n).state =
      (right N ψ.state).tensorPowerBipartite n := by
  rw [iidVector, PureVector.reindex_state, PureVector.tensorPower_state]
  exact right_tensor N _ n

end QuantumCapacity.Coding
end
