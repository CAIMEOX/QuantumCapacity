import QuantumCapacity.Description
import QuantumCapacity.Compiler.List
import QuantumCapacity.Coding.Grouping
import Mathlib.Data.List.GetD

/-! Exact row-major serialization. Relabeling a system preserves the
operational capacity by code transport in both directions. -/
noncomputable section
namespace QuantumCapacity

variable {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

namespace Coding.Relabel
open QIT
variable {N : Channel A B} {P : Channel X Y}

theorem symm (h : Relabel N P) : Relabel P N := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.symm,b.symm,fun i j k l => ?_⟩
  rw [← h, a.apply_symm_apply, a.apply_symm_apply, b.apply_symm_apply, b.apply_symm_apply]

theorem tensor (h : Relabel N P) (n : ℕ) : Relabel (N.tensorPower n) (P.tensorPower n) := by
  induction n with
  | zero => exact Relabel.refl _
  | succ n ih => exact h.prod ih

theorem pull_rate (h : Relabel N P) {r : ℝ} (hr : P.IsAchievableQuantumRate r) :
    N.IsAchievableQuantumRate r := by
  intro δ hδ ε hε
  obtain ⟨m, hm⟩ := hr δ hδ ε hε
  refine ⟨m, fun n hn hp => ?_⟩
  obtain ⟨M, iF, iD, iN, C, hrate, herr⟩ := hm n hn hp
  obtain ⟨C', he⟩ := (h.tensor n).simulates.pullback C
  exact ⟨M,iF,iD,iN,C',hrate,he.le.trans herr⟩

theorem capacity (h : Relabel N P) : N.quantumCapacity = P.quantumCapacity := by
  unfold Channel.quantumCapacity
  refine congrArg sSup (Set.ext fun r => ?_)
  exact ⟨fun hr => h.symm.pull_rate hr, fun hr => h.pull_rate hr⟩

end Coding.Relabel

/-- A number denoted by a concrete input table. -/
def Supplies (x : ChoiCode) (v : ℝ) : Prop :=
  ∃ N : x.System, x.Presents N ∧ N.quantumCapacity = v

namespace Serialize

def table (a : Listing A) (b : Listing B) (f : A → B → A → B → ScalarCode) : ChoiCode :=
  (a.items.length - 1,b.items.length - 1,
    a.items.flatMap fun i => b.items.flatMap fun k =>
      a.items.flatMap fun j => b.items.map (f i k j))

private theorem flat_length {C D : Type} (l : List C) (f : C → List D) (n : ℕ)
    (hn : ∀ c, (f c).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,hn,Nat.succ_mul,add_comm]

private theorem flat_at {C D : Type} [DecidableEq C] (l : List C) (f : C → List D) (n : ℕ)
    (hn : ∀ c, (f c).length = n) {c : C} (hc : c ∈ l) (j : ℕ) (hj : j < n) (d : D) :
    (l.flatMap f).getD (l.idxOf c * n + j) d = (f c).getD j d := by
  induction l with
  | nil => simp at hc
  | cons x l ih =>
    rw [List.flatMap_cons]
    by_cases h : x = c
    · subst x
      rw [List.idxOf_cons_self, zero_mul, zero_add, List.getD_append _ _ _ _ (by rw [hn]; exact hj)]
    rw [List.idxOf_cons_ne _ h, Nat.succ_mul, List.getD_append_right _ _ _ _ (by rw [hn]; omega),
      hn, show l.idxOf c * n + n + j - n = l.idxOf c * n + j by omega]
    exact ih (by simpa [Ne.symm h] using hc)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem size (a : Listing A) (b : Listing B) (f : A → B → A → B → ScalarCode) :
    (table a b f).2.2.length = (a.items.length * b.items.length)^2 := by
  simp only [table]
  rw [flat_length _ _ (b.items.length * (a.items.length * b.items.length))]
  · ring
  intro i
  apply flat_length
  intro k
  apply flat_length
  intro j
  exact List.length_map _

omit [Fintype A] [Fintype B] in
theorem table_get (a : Listing A) (b : Listing B) (f : A → B → A → B → ScalarCode)
    (i : A) (k : B) (j : A) (l : B) :
    (table a b f).2.2.getD (((a.items.idxOf i * b.items.length + b.items.idxOf k) *
     a.items.length + a.items.idxOf j) * b.items.length + b.items.idxOf l) 0 = f i k j l := by
  let m := a.items.length
  let n := b.items.length
  have hl : b.items.idxOf l < n := List.idxOf_lt_length_iff.mpr (b.full l)
  have hsmall {x j : ℕ} (hx : x < m) (hj : j < n) : x*n + j < m*n :=
    lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : x*n + j < x.succ*n)
      (Nat.mul_le_mul_right _ hx)
  have hj := hsmall (List.idxOf_lt_length_iff.mpr (a.full j)) hl
  have hk : b.items.idxOf k * (m*n) + (a.items.idxOf j * n + b.items.idxOf l) < n*(m*n) := by
    have hk' : b.items.idxOf k < n := List.idxOf_lt_length_iff.mpr (b.full k)
    exact lt_of_lt_of_le (by rw [Nat.succ_mul]; omega :
      _ < (b.items.idxOf k).succ*(m*n)) (Nat.mul_le_mul_right _ hk')
  let row := fun i k => a.items.flatMap fun j => b.items.map (f i k j)
  have hr (i k) : (row i k).length = m*n := flat_length _ _ n (fun _ => List.length_map _)
  have hr' (i) : (b.items.flatMap (row i)).length = n*(m*n) := flat_length _ _ _ (hr i)
  change (a.items.flatMap fun i => b.items.flatMap (row i)).getD
    (((a.items.idxOf i * n + b.items.idxOf k) * m + a.items.idxOf j) * n + b.items.idxOf l) 0 = _
  rw [show ((a.items.idxOf i * n + b.items.idxOf k) * m + a.items.idxOf j) * n + b.items.idxOf l =
    a.items.idxOf i * (n*(m*n)) + (b.items.idxOf k * (m*n) +
      (a.items.idxOf j*n + b.items.idxOf l)) by ring]
  rw [flat_at _ _ _ hr' (a.full i) _ hk, flat_at _ _ _ (hr i) (b.full k) _ hj]
  unfold row
  rw [flat_at _ (fun j => b.items.map (f i k j)) n (fun _ => List.length_map _) (a.full j) _ hl]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf (b.full l)]
  rfl


omit [DecidableEq A] in
private theorem landing [Nonempty A] (a : Listing A) :
    a.items.length - 1 + 1 = Fintype.card A := by
  rw [a.length]
  exact Nat.sub_add_cancel Fintype.card_pos

theorem supplies [Nonempty A] [Nonempty B] (N : QIT.Channel A B)
    (a : Listing A) (b : Listing B) (f : A → B → A → B → ScalarCode)
    (hf : ∀ i k j l, ScalarCode.value (f i k j l) = Coding.entry N i j k l) :
    Supplies (table a b f) N.quantumCapacity := by
  let x := table a b f
  let u : A ≃ x.In := a.index.trans (finCongr (landing a).symm)
  let v : B ≃ x.Out := b.index.trans (finCongr (landing b).symm)
  let P := (Coding.embedding v v.injective).comp
    (N.comp (Coding.embedding u.symm u.symm.injective))
  have he (i j : x.In) (k l : x.Out) :
      Coding.entry P i j k l = Coding.entry N (u.symm i) (u.symm j) (v.symm k) (v.symm l) := by
    change (Coding.embedding v v.injective).map
      (N.map ((Coding.embedding u.symm u.symm.injective).map (Matrix.single i j 1))) k l = _
    rw [Coding.embedding_single]
    exact Coding.embedding_equiv v.symm _ k l
  have hrel : Coding.Relabel N P := ⟨u.symm, v.symm, fun i j k l => (he i j k l).symm⟩
  refine ⟨P, ⟨?_,?_⟩, hrel.capacity.symm⟩
  · change (table a b f).2.2.length = ((a.items.length-1+1)*(b.items.length-1+1))^2
    rw [size, landing, landing, a.length, b.length]
  ext ⟨i,k⟩ ⟨j,l⟩
  obtain ⟨i,rfl⟩ := u.surjective i
  obtain ⟨j,rfl⟩ := u.surjective j
  obtain ⟨k,rfl⟩ := v.surjective k
  obtain ⟨l,rfl⟩ := v.surjective l
  change Coding.entry P (u i) (u j) (v k) (v l) = x.matrix (u i,v k) (u j,v l)
  rw [he, u.symm_apply_apply, u.symm_apply_apply, v.symm_apply_apply, v.symm_apply_apply,
    ← hf, ChoiCode.matrix, Matrix.of_apply]
  have ha : x.1 + 1 = a.items.length := (landing a).trans a.length.symm
  have hb : x.2.1 + 1 = b.items.length := (landing b).trans b.length.symm
  have hu (y : A) : (u y).val = a.items.idxOf y := rfl
  have hv (y : B) : (v y).val = b.items.idxOf y := rfl
  simp only [ChoiCode.index,ha,hb,hu,hv]
  exact congrArg ScalarCode.value (table_get a b f i k j l).symm

#print axioms supplies
end Serialize
end QuantumCapacity
end
