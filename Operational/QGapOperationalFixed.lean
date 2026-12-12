import QGapOperationalPower

/-!
Fixed one-qubit approximation on positive definite rational inputs is
equivalent to ordinary uniform approximation, given sign tests for the
finite scalar language. The forward reduction uses one answer from a
partial program, with no promises needed on malformed inputs.
-/
noncomputable section
namespace QuantumCapacity.Grid
open scoped ComplexOrder

/-- The algorithm receives just dimensions minus one and signed rational
pairs. It need only halt on positive definite channel descriptions. -/
def FixedApproximation : Prop :=
  ∃ f : RationalCode →. Fraction, Partrec f ∧
    ∀ (x : RationalCode) (N : (embed x).System), (embed x).Presents N →
      (embed x).matrix.PosDef →
      ∃ r ∈ f x, |r.value - N.quantumCapacity| ≤ 1

def count (k : ℕ) := 2 * (k + 1)
def query (x : ChoiCode × ℕ) := round (power x.1 (count x.2))
def rescale (x : ChoiCode × ℕ) (r : Fraction) : Fraction :=
  (r.1,r.2.1,(r.2.2 + 1)*count x.2 - 1)

theorem count_pos (k : ℕ) : 0 < count k := by unfold count; positivity

theorem count_primrec : Primrec count :=
  Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ

theorem query_primrec (h : PrimrecPred (fun s : ScalarCode => 0 ≤ (ScalarCode.value s).re)) :
    Primrec query :=
  (round_primrec h).comp (power_primrec.comp Primrec.fst (count_primrec.comp Primrec.snd))

theorem rescale_primrec : Primrec₂ rescale := by
  open Primrec in
  exact ((fst.comp snd).pair (((fst.comp snd).comp snd).pair
    (nat_sub.comp (nat_mul.comp (succ.comp ((snd.comp snd).comp snd))
      (count_primrec.comp (snd.comp fst))) (const 1)))).to₂

theorem rescale_value (x : ChoiCode × ℕ) (r : Fraction) :
    (rescale x r).value = r.value / count x.2 := by
  have h := Nat.mul_pos (Nat.succ_pos r.2.2) (count_pos x.2)
  rw [rescale, Fraction.value, Fraction.value]
  dsimp only
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h, Nat.cast_mul,
    Nat.cast_succ, div_div]

/-- The queried code represents an actual channel. Its operational
capacity differs from the scaled target by strictly less than one. -/
theorem query_correct {x : ChoiCode} {N : x.System} (hx : x.Presents N) (k : ℕ) :
    let y := embed (query (x,k))
    y.matrix.PosDef ∧ (∀ i j, QGapCompiler.Rational.Pair (y.matrix i j)) ∧
    ∃ K : y.System, y.Presents K ∧
      |K.quantumCapacity - N.quantumCapacity * count k| < 1 := by
  have hs : Supplies x N.quantumCapacity := ⟨N,hx,rfl⟩
  obtain ⟨hp,hr,w,⟨K,hK,hv⟩,hd⟩ := transfer (power_supplies hs (count_pos k))
  exact ⟨hp,hr,K,hK,hv.symm ▸ hd⟩

theorem rescale_correct (x : ChoiCode × ℕ) {r : Fraction} {v w : ℝ}
    (hv : |w - v * count x.2| < 1) (hr : |r.value - w| ≤ 1) :
    |(rescale x r).value - v| ≤ tolerance x.2 := by
  have hn : (0:ℝ) < count x.2 := by exact_mod_cast count_pos x.2
  have hd := (abs_sub_le r.value w (v * count x.2)).trans (add_le_add hr hv.le)
  rw [rescale_value, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn,
    mul_comm (count x.2 : ℝ) v]
  refine hd.trans_eq ?_
  unfold tolerance count
  push_cast
  field_simp
  ring

theorem uniform_of_fixed
    (hs : PrimrecPred (fun s : ScalarCode => 0 ≤ (ScalarCode.value s).re))
    (hf : FixedApproximation) : UniformApproximation := by
  obtain ⟨f, hrec, hok⟩ := hf
  refine ⟨fun x => (f (query x)).map (rescale x),
    (hrec.comp (query_primrec hs).to_comp).map rescale_primrec.to_comp, ?_⟩
  intro x N hx k
  obtain ⟨hp,_,K,hK,hd⟩ := query_correct hx k
  obtain ⟨r,hr,he⟩ := hok (query (x,k)) K hK hp
  exact ⟨_,Part.mem_map _ hr,rescale_correct (x,k) hd he⟩

theorem fixed_of_uniform (hu : UniformApproximation) : FixedApproximation := by
  obtain ⟨f, hrec, hok⟩ := hu
  refine ⟨fun x => f (embed x,0), hrec.comp (embed_primrec.pair (Primrec.const 0)).to_comp, ?_⟩
  intro x N hx _
  simpa only [tolerance, Nat.cast_zero,zero_add,div_one] using hok _ N hx 0

theorem fixed_iff_uniform
    (hs : PrimrecPred (fun s : ScalarCode => 0 ≤ (ScalarCode.value s).re)) :
    FixedApproximation ↔ UniformApproximation :=
  ⟨uniform_of_fixed hs, fixed_of_uniform⟩

#print axioms query_correct
#print axioms fixed_iff_uniform

end QuantumCapacity.Grid
end
