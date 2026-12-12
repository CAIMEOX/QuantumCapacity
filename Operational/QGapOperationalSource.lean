import QGapOperationalConversion
import QGapOperationalTable
import QuantumCapacity.Source.Instance

/-!
Any serialization of the prescribed rounded table separates the two
source promises at precision zero (one qubit). No running-time or
computability assertion about selection of the table is made here.
-/
noncomputable section
namespace QuantumCapacity.QGapTable
open QGap QGapCompiler Source
open scoped ComplexOrder

variable (p : Source.Problem)

def trial (m : p.Hash) : Trial :=
  convert p.W p.checks p.weights p.gap p.gap_pos m

theorem trial_gap (m : p.Hash) (hm : p.plan.HashOK m) :
    (trial p m).gap (Perfect p.T) (Sound p.T p.K) := by
  have h := convert_gap p.W p.checks p.weights p.gap p.gap_pos
    (le_refl p.H) m hm
  refine ⟨h.1, h.2.1, fun y => h.2.2.1 (perfect_action p.property.1 y), ?_⟩
  intro z
  apply h.2.2.2
  intro n hn π
  let : NeZero n := ⟨hn.ne'⟩
  change (p.gap : ℝ) ≤ _
  rw [Source.Problem.gap]
  push_cast
  exact sound_rejection p.property.1 z π

/-- The criterion concerns the actual table and its cut. No promised
source action or extra side information is encoded. -/
theorem separation {t : Trial} (h : t.gap (Perfect p.T) (Sound p.T p.K))
    (b : t.channel.B) {x : ChoiCode}
    (hx : Supplies x (t.channel.round b).value)
    {c : Fraction} (hc : c.value = (t.midpoint : ℝ)) :
    Separates p.T p.K ((x,0), c) := by
  obtain ⟨P,hP,hv⟩ := hx
  obtain ⟨N,_,_,_,_,_,_,hr⟩ := h.operational
  obtain ⟨K,he,_,_,_,hy,hn,_⟩ := hr b
  have hk : K.quantumCapacity = (t.channel.round b).value := by
    rw [Operational.capacity_eq, he]
    rfl
  refine ⟨P,hP,?_,?_⟩
  · intro y
    change c.value + tolerance 0 ≤ P.quantumCapacity
    rw [hc,hv,← hk]
    norm_num [tolerance]
    linarith only [hy y]
  intro z
  change P.quantumCapacity + tolerance 0 < c.value
  rw [hc,hv,← hk]
  norm_num [tolerance]
  linarith only [hn z]

/-- Every exact listing, in any basis order, is a valid separating
query. An implementation need only match the matrix entries. -/
theorem query_of_entries (m : p.Hash) (hm : p.plan.HashOK m)
    (b : (trial p m).channel.B)
    (u : Listing (trial p m).channel.A) (v : Listing (trial p m).channel.B)
    (f : (trial p m).channel.A → (trial p m).channel.B →
      (trial p m).channel.A → (trial p m).channel.B → ScalarCode)
    (hf : ∀ i k j l, ScalarCode.value (f i k j l) =
      ((trial p m).channel.round b).matrix (i,k) (j,l)) :
    Separates p.T p.K ((Serialize.table u v f, 0), fraction (trial p m).midpoint) := by
  have h := trial_gap p m hm
  have hK : Channel ((trial p m).channel.round b).matrix :=
    ((trial p m).channel.rounded h.1 b).1.2.2
  exact separation p h b (supplies_matrix hK u v f hf) (fraction_value _)

/-- Exact representability by rational pairs of the specific rounded
channel. The table itself is positive definite, with separation in the
operational model. This quantifies separately over each finite problem. -/
theorem rational_query (m : p.Hash) (hm : p.plan.HashOK m)
    (b : (trial p m).channel.B)
    (u : Listing (trial p m).channel.A) (v : Listing (trial p m).channel.B) :
    ∃ coeffs : (trial p m).channel.A → (trial p m).channel.B →
      (trial p m).channel.A → (trial p m).channel.B → Fraction × Fraction,
      let f := fun i k j l => pairCode (coeffs i k j l)
      let x := Serialize.table u v f
      (∀ i k j l, ScalarCode.value (f i k j l) =
        ((trial p m).channel.round b).matrix (i,k) (j,l)) ∧
      x.matrix.PosDef ∧ (∀ i j, Rational.Pair (x.matrix i j)) ∧
      Separates p.T p.K ((x, 0), fraction (trial p m).midpoint) := by
  have h := trial_gap p m hm
  obtain ⟨⟨hp,hr,hK⟩,_⟩ := (trial p m).channel.rounded h.1 b
  obtain ⟨p',hf,hx,hpos,hpair⟩ := rational_table hK hp hr u v
  exact ⟨p',hf,hpos,hpair,separation p h b hx (fraction_value _)⟩

#print axioms query_of_entries
#print axioms rational_query

end QuantumCapacity.QGapTable
end
