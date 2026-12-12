import QCCutProgramFull
import QGapCompilerTransfer
import Mathlib.Computability.Halting

/-! A nonadaptive upper reduction. The list of machines depends only
on the description and requested precision. The answer is a rational
obtained by counting the yes bits. Even correctness of the oracle away
from this one finite list is unnecessary. -/
noncomputable section
namespace QuantumCapacity
open Nat.Partrec
open scoped Classical

namespace Oracle

def bound (x : ChoiCode) : ℕ := 2 * (x.2.1 + 1)

theorem interval {x : ChoiCode} (N : x.System) :
    0 ≤ N.quantumCapacity ∧ N.quantumCapacity ≤ bound x := by
  have hn := Coding.achievable_le_capacity N (Coding.zero_achievable N)
  have hh := (Coding.weak_converse N).trans N.regularizedCoherentInformation_le_log_card
  refine ⟨hn,hh.trans ?_⟩
  change QIT.log2 (Fintype.card (Fin (x.2.1+1))) ≤ _
  rw [QIT.log2, Fintype.card_fin,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < ((x.2.1 + 1:ℕ):ℝ))
  have ht := mul_le_mul_of_nonneg_left QGapCompiler.log2_half
    (by positivity : 0 ≤ (bound x:ℝ))
  unfold bound at *
  push_cast at *
  linarith

/-- Specializing a single semidecision program is primitive recursive. -/
theorem requests :
    ∃ f : ChoiCode × Fraction → Code, Primrec f ∧
    ∀ (x : ChoiCode) (N : x.System), x.Presents N → ∀ r : Fraction,
      ((f (x,r)).eval 0).Dom ↔ r.value < N.quantumCapacity := by
  let P := fun p : ChoiCode × Fraction =>
    ∃ N : p.1.System, p.1.Presents N ∧ N.quantumCapacity > p.2.value
  have h : REPred P := QCut.all_re
  have hh := (Partrec.nat_iff.mpr h).comp (Primrec.fst.comp Primrec.unpair).to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hh)
  refine ⟨fun p => c.curry (Encodable.encode p),
    Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode,fun x N hx r => ?_⟩
  have he : ((c.curry (Encodable.encode (x,r))).eval 0).Dom ↔ P (x,r) := by
    rw [Code.eval_curry,hc]
    simp only [Nat.unpair_pair,Encodable.encodek]
    simp [Part.assert]
  rw [he]
  exact ⟨fun ⟨K,hK,ht⟩ => ChoiCode.Presents.unique hK hx ▸ ht,fun ht => ⟨N,hx,ht⟩⟩

def queries (f : ChoiCode × Fraction → Code) (p : ChoiCode × ℕ) : List Code :=
  (List.range (bound p.1 * (p.2 + 1))).map fun j => f (p.1,j,0,p.2)

def result (k : ℕ) (bits : List Bool) : Fraction := (bits.count true,0,k)

theorem queries_primrec {f : ChoiCode × Fraction → Code} (hf : Primrec f) :
    Primrec (queries f) := by
  open Primrec in
  have h : Primrec bound := nat_mul.comp (const 2) (succ.comp (fst.comp snd))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp
    (h.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))
    (hf.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair
      ((Primrec.const 0).pair (Primrec.snd.comp Primrec.fst))))).to₂

theorem result_primrec : Primrec₂ result := by
  let step := fun (b : Bool) (n : ℕ) => n + if b then 1 else 0
  have hs : Primrec₂ step :=
    (Primrec.nat_add.comp Primrec.snd
      ((Primrec.dom_bool (fun b => if b then 1 else 0)).comp Primrec.fst)).to₂
  have h := (Effective.Track.input (id : List Bool → _)).foldr (.const 0) hs
  have hc : Primrec (fun l : List Bool => l.count true) := by
    apply Effective.Track.primitive
    refine h.congr fun l => ?_
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [id_eq,List.foldr_cons, List.count_cons] at ih ⊢
      rw [ih]
      simp [step]
  exact ((hc.comp Primrec.snd).pair ((Primrec.const 0).pair Primrec.fst)).to₂

private theorem counting (K n : ℕ) :
    (List.range n).countP (fun j => decide (j < K)) = min n K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : n < K
    · simp [h, min_eq_left h.le]
    · simp [h,min_eq_right (le_of_not_gt h),min_eq_right ((le_of_not_gt h).trans (Nat.le_succ n))]

theorem accurate {x : ChoiCode} (N : x.System) (k : ℕ) (f : ChoiCode × Fraction → Code)
    (oracle : Code → Bool) (ho : ∀ j : ℕ, j < bound x * (k+1) →
      (oracle (f (x,j,0,k)) = true ↔ Fraction.value (j,0,k) < N.quantumCapacity)) :
    |(result k ((queries f (x,k)).map oracle)).value - N.quantumCapacity| ≤ tolerance k := by
  let q := N.quantumCapacity
  let K := ⌈q * (k+1:ℝ)⌉₊
  have hk : (0:ℝ) < k+1 := by positivity
  have he : K ≤ bound x * (k+1) := by
    unfold K
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_right (interval N).2 hk.le
  have hc : ((queries f (x,k)).map oracle).count true = K := by
    rw [queries,List.count_eq_countP,List.countP_map,List.countP_map]
    refine (List.countP_congr (q := fun j => decide (j < K)) ?_).trans
      ((counting K _).trans (min_eq_right he))
    intro j hj
    simpa only [Function.comp_apply,beq_iff_eq,decide_eq_true_iff,K,Nat.lt_ceil,q,
      Fraction.value,Nat.cast_zero,sub_zero,div_lt_iff₀ hk] using
      (ho j (List.mem_range.mp hj))
  change |Fraction.value (_,0,k) - q| ≤ _
  rw [hc,Fraction.value,Nat.cast_zero,sub_zero,tolerance,abs_le]
  have hu : q * (k+1:ℝ) ≤ K := Nat.le_ceil _
  have hv : (K:ℝ) < q * (k+1:ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg (interval N).1 hk.le)
  constructor <;> field_simp <;> linarith

end Oracle

/-- One batch of empty-input halting questions suffices at every precision.
The answer function receives the precision and the list of response bits. -/
theorem computable_with_halting :
    ∃ (ask : ChoiCode × ℕ → List Code) (answer : ℕ → List Bool → Fraction),
      Primrec ask ∧ Primrec₂ answer ∧ ∀ (x : ChoiCode) (N : x.System), x.Presents N →
        ∀ (k : ℕ) (oracle : Code → Bool), (∀ c ∈ ask (x,k), oracle c = true ↔ (c.eval 0).Dom) →
          |(answer k ((ask (x,k)).map oracle)).value - N.quantumCapacity| ≤ tolerance k := by
  obtain ⟨f,hf,he⟩ := Oracle.requests
  refine ⟨_,_,Oracle.queries_primrec hf,Oracle.result_primrec,fun x N hx k oracle ho => ?_⟩
  refine Oracle.accurate N k f oracle fun j hj => ?_
  exact (ho _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)).trans (he x N hx _)

#print axioms computable_with_halting
end QuantumCapacity
end
