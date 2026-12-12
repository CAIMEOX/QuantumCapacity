import QuantumCapacity.Coding.Tensor

/-! Physical regrouping and padding of memoryless channels. The unused
inputs are prepared privately, their outputs are traced out. -/
noncomputable section
namespace QuantumCapacity.Coding
open QIT
open scoped Matrix

variable {A B C D E F X Y : Type*}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The input and output basis can both be permuted. -/
def Relabel (N : Channel A B) (P : Channel X Y) : Prop :=
  ∃ (a : X ≃ A) (b : Y ≃ B), ∀ i j k l,
    entry N (a i) (a j) (b k) (b l) = entry P i j k l

theorem Relabel.refl (N : Channel A B) : Relabel N N :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ _ => rfl⟩

theorem Relabel.trans {N : Channel A B} {P : Channel C D} {Q : Channel E F}
    (h : Relabel N P) (h' : Relabel P Q) : Relabel N Q := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨a',b',e'⟩ := h'
  exact ⟨a'.trans a, b'.trans b, fun i j k l =>
    (e (a' i) (a' j) (b' k) (b' l)).trans (e' i j k l)⟩

theorem Relabel.prod {N : Channel A B} {P : Channel C D} {S : Channel E F} {Q : Channel X Y}
    (h : Relabel N P) (h' : Relabel S Q) : Relabel (N.prod S) (P.prod Q) := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨a',b',e'⟩ := h'
  refine ⟨Equiv.prodCongr a a', Equiv.prodCongr b b', fun i j k l => ?_⟩
  rw [entry_prod, entry_prod]
  exact congrArg₂ (· * ·) (e _ _ _ _) (e' _ _ _ _)

theorem relabel_assoc (N : Channel A B) (P : Channel C D) (Q : Channel E F) :
    Relabel (N.prod (P.prod Q)) ((N.prod P).prod Q) := by
  refine ⟨Equiv.prodAssoc _ _ _, Equiv.prodAssoc _ _ _, fun i j k l => ?_⟩
  simp only [entry_prod, Equiv.prodAssoc_apply, mul_assoc]

theorem relabel_add (N : Channel A B) (m n : ℕ) :
    Relabel (N.tensorPower (m + n)) ((N.tensorPower m).prod (N.tensorPower n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    refine ⟨Equiv.punitProd _, Equiv.punitProd _, fun i j k l => ?_⟩
    rw [entry_prod]
    have h : entry (N.tensorPower 0) i.1 j.1 k.1 l.1 = 1 := by
      change Matrix.single i.1 j.1 (1:ℂ) PUnit.unit PUnit.unit = 1
      cases i.1
      cases j.1
      exact Matrix.single_apply_same (PUnit.unit : TensorPower A 0) PUnit.unit 1
    rw [h, one_mul]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact ((Relabel.refl N).prod ih).trans (relabel_assoc N (N.tensorPower m) (N.tensorPower n))

theorem relabel_mul (N : Channel A B) (k n : ℕ) :
    Relabel (N.tensorPower (k * n)) ((N.tensorPower n).tensorPower k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact Relabel.refl _
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (relabel_add N n (k*n)).trans ((Relabel.refl _).prod ih)

def embedding (f : A → B) (hf : Function.Injective f) : Channel A B :=
  Channel.ofReferenceIsometry (ReferenceIsometry.ofInjective f hf)

theorem embedding_single (f : A → B) (hf : Function.Injective f) (i j : A) :
    (embedding f hf).map (Matrix.single i j 1) = Matrix.single (f i) (f j) 1 :=
  MatrixMap.ofReferenceIsometry_ofInjective_single _ _ _ _

theorem embedding_equiv (a : A ≃ B) (X : CMatrix B) (i j : A) :
    (embedding a.symm a.symm.injective).map X i j = X (a i) (a j) := by
  rw [MatrixMap.map_eq_sum_single]
  simp [embedding_single, Matrix.sum_apply, Matrix.single_apply,
    Equiv.symm_apply_eq, ite_and]

/-- Simulation with a local encoder and a local decoder, without assistance. -/
def Simulates (N : Channel A B) (P : Channel X Y) : Prop :=
  ∃ (enc : Channel X A) (dec : Channel B Y), dec.comp (N.comp enc) = P

theorem Relabel.simulates {N : Channel A B} {P : Channel X Y} (h : Relabel N P) :
    Simulates N P := by
  obtain ⟨a,b,e⟩ := h
  refine ⟨embedding a a.injective, embedding b.symm b.symm.injective, ?_⟩
  apply channel_ext
  intro i j k l
  change (embedding b.symm b.symm.injective).map
    (N.map ((embedding a a.injective).map (Matrix.single i j 1))) k l = _
  rw [embedding_single, embedding_equiv]
  exact e _ _ _ _

theorem Simulates.trans {N : Channel A B} {P : Channel C D} {Q : Channel E F}
    (h : Simulates N P) (h' : Simulates P Q) : Simulates N Q := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨c,d,rfl⟩ := h'
  exact ⟨a.comp c,d.comp b,rfl⟩

theorem discard_extra (N : Channel A B) (P : Channel C D) [Nonempty C] :
    Simulates (N.prod P) N := by
  obtain ⟨c⟩ := ‹Nonempty C›
  let f : A → A × C := fun i => (i,c)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  refine ⟨embedding f hf, Channel.traceOutRight B D, ?_⟩
  apply channel_ext
  intro i j k l
  change partialTraceB ((N.prod P).map ((embedding f hf).map (Matrix.single i j 1))) k l = _
  rw [embedding_single]
  change ∑ d, entry (N.prod P) (i,c) (j,c) (k,d) (l,d) = _
  simp only [entry_prod, ← Finset.mul_sum]
  change entry N i j k l * (P.map (Matrix.single c c 1)).trace = _
  rw [P.tracePreserving]
  simp

theorem simulate_blocks (N : Channel A B) [Nonempty A] (m n : ℕ) :
    Simulates (N.tensorPower m) ((N.tensorPower n).tensorPower (m / n)) := by
  let : Nonempty (TensorPower A (m % n)) := tensorPower_nonempty_of_nonempty _
  have h : Relabel (N.tensorPower m)
      ((N.tensorPower (m / n * n)).prod (N.tensorPower (m % n))) := by
    have e := relabel_add N (m / n * n) (m % n)
    rwa [Nat.div_add_mod' m n] at e
  exact (h.simulates.trans (discard_extra _ _)).trans (relabel_mul N _ _).simulates


theorem Simulates.pullback {N : Channel A B} {P : Channel C D} (h : Simulates N P)
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (code : EntanglementTransmissionCode P M M M) :
    ∃ c : EntanglementTransmissionCode N M M M, c.error = code.error := by
  obtain ⟨enc, dec, rfl⟩ := h
  let c : EntanglementTransmissionCode N M M M :=
    ⟨enc.comp code.encoder, code.decoder.comp dec, code.inputPairing, code.targetPairing⟩
  let ρ := State.maximallyEntangled code.inputPairing
  have he : (EntanglementGenerationCode.ofTransmission c).outputState =
      (EntanglementGenerationCode.ofTransmission code).outputState := by
    change right (code.decoder.comp dec) (right N (right (enc.comp code.encoder) ρ)) =
      right code.decoder (right (dec.comp (N.comp enc)) (right code.encoder ρ))
    simp only [right_comp]
  refine ⟨c, ?_⟩
  change 1 - (EntanglementGenerationCode.ofTransmission c).outputState.squaredFidelity
    (State.maximallyEntangled code.targetPairing) = _
  rw [he]
  rfl

end QuantumCapacity.Coding
end
