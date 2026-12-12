import QuantumCapacity.Computability.RatCode
import QuantumCapacity.Computability.Enumeration
import Mathlib.Data.Nat.Log

/-! Uniform expressions with non-unique representations. The encoding
chosen by a finite sum or product may depend on the order of its inputs.
Only the decoded value is required to be independent of the enumeration. -/
namespace QuantumCapacity.Effective
open scoped Classical
variable {ι κ A B C D R S T : Type} [Primcodable A] [Primcodable B]
  [Primcodable C] [Primcodable D] {s : ι → A} {t : κ → D}
  {U : ι → Type} [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]

theorem items_sum {X : Type} [Catalogue X] [Fintype X] [AddCommMonoid R] (f : X → R) :
    ((items X).map f).sum = ∑ x, f x := by
  have h : (items X).toFinset = Finset.univ := by ext; simp [mem_items]
  rw [← List.sum_toFinset f (show (items X).Nodup from (order X).nodup)]
  exact congrArg (fun s => Finset.sum s f) h

theorem items_prod {X : Type} [Catalogue X] [Fintype X] [CommMonoid R] (f : X → R) :
    ((items X).map f).prod = ∏ x, f x := by
  have h : (items X).toFinset = Finset.univ := by ext; simp [mem_items]
  rw [← List.prod_toFinset f (show (items X).Nodup from (order X).nodup)]
  exact congrArg (fun s => Finset.prod s f) h

theorem Enum.addUp (h : Enum s U) {f : ∀ i, U i → ℕ}
    (hf : Track (extend s U) (fun z => f z.1 z.2)) :
    Track s (fun i => ∑ x, f i x) := (h.tabulate f hf).sum.congr (fun i => items_sum (f i))

theorem Enum.multiply (h : Enum s U) {f : ∀ i, U i → ℕ}
    (hf : Track (extend s U) (fun z => f z.1 z.2)) :
    Track s (fun i => ∏ x, f i x) := (h.tabulate f hf).prod.congr (fun i => items_prod (f i))

theorem Track.log2 {x : ι → ℕ} (h : Track s x) : Track s (fun i => (x i).log2) := by
  have hp : PrimrecRel (fun n k : ℕ => 2 ^ k ≤ n) :=
    Primrec.nat_le.comp ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (Primrec.const 2) Primrec.snd) Primrec.fst
  refine (h.map (Primrec.nat_findGreatest Primrec.id hp)).congr fun i => ?_
  by_cases h0 : x i = 0
  · rw [h0]; rfl
  exact Nat.findGreatest_eq_iff.mpr ⟨Nat.log2_le_self _, fun _ => (Nat.le_log2 h0).mp le_rfl,
      fun _ hl _ hle => hl.not_ge ((Nat.le_log2 h0).mpr hle)⟩

def Written (v : B → R) (s : ι → A) (x : ι → R) : Prop :=
  ∃ c : ι → B, Track s c ∧ ∀ i, v (c i) = x i

namespace Written

variable {v : B → R} {w : C → S} {x y : ι → R} {P : ι → Prop}
theorem congr (h : Written v s x) (he : ∀ i, x i = y i) : Written v s y := funext he ▸ h

theorem const (b : B) : Written v s (fun _ => v b) := ⟨_,Track.const b, fun _ => rfl⟩

theorem pull (h : Written v s x) {f : κ → ι} (hf : Track t (fun i => s (f i))) :
    Written v t (fun i => x (f i)) := by
  obtain ⟨c,hc,e⟩ := h
  exact ⟨_,hc.pull hf,fun i => e _⟩

omit [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)] in
theorem up (h : Written v s x) (U : ι → Type) [∀ i, Numbering (U i)] :
    Written v (extend s U) (fun z => x z.1) :=
  h.pull (f := Sigma.fst) (outer s U)

theorem subdomain (h : Written v s x) (P : ι → Prop) :
    Written v (fun i : Subtype P => s i.1) (fun i => x i.1) :=
  h.pull (f := Subtype.val) ((Track.input s).subdomain P)

theorem map (h : Written v s x) {g : B → C} (hg : Primrec g) {f : R → S}
    (he : ∀ b, w (g b) = f (v b)) : Written w s (fun i => f (x i)) := by
  obtain ⟨c,hc,e⟩ := h
  exact ⟨_,hc.map hg, fun i => by rw [he,e]⟩

theorem app (h : Written v s x) (k : Written v s y) {g : B → B → B}
    (hg : Primrec₂ g) {f : R → R → R} (he : ∀ a b, v (g a b) = f (v a) (v b)) :
    Written v s (fun i => f (x i) (y i)) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  exact ⟨_,ha.app hb hg, fun i => by rw [he,ea,eb]⟩

theorem ite [DecidablePred P] (hp : Decides s P) (h : Written v s x) (k : Written v s y) :
    Written v s (fun i => if P i then x i else y i) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  exact ⟨_, hp.ite ha hb, fun i => by by_cases hh : P i <;> simp [hh,ea,eb]⟩

theorem split (hp : Decides s P)
    (h : Written v (fun i : Subtype P => s i.1) (fun i => x i.1))
    (k : Written v (fun i : {i // ¬ P i} => s i.1) (fun i => x i.1)) :
    Written v s x := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  refine ⟨fun i => if h : P i then a ⟨i,h⟩ else b ⟨i,h⟩, hp.split ?_ ?_, fun i => ?_⟩
  · exact ha.congr (fun i => by simp [i.2])
  · exact hb.congr (fun i => by simp [i.2])
  · dsimp only
    split
    · next h => exact ea ⟨i,h⟩
    · next h => exact eb ⟨i,h⟩

variable {f : ∀ i, U i → R}

theorem addUp [AddCommMonoid R] (e : Enum s U)
    (h : Written v (extend s U) (fun z => f z.1 z.2)) {z : B} (hz : v z = 0)
    {g : B → B → B} (hg : Primrec₂ g) (he : ∀ a b, v (g a b) = v a + v b) :
    Written v s (fun i => ∑ x, f i x) := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨_,(e.tabulate (fun i x => a ⟨i,x⟩) ha).foldr (Track.const z) hg,fun i => ?_⟩
  dsimp only
  rw [← items_sum (f i)]
  induction items (U i) with
  | nil => exact hz
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, he, ih, ea, List.sum_cons]

theorem multiply [CommMonoid R] (e : Enum s U)
    (h : Written v (extend s U) (fun z => f z.1 z.2)) {z : B} (hz : v z = 1)
    {g : B → B → B} (hg : Primrec₂ g) (he : ∀ a b, v (g a b) = v a * v b) :
    Written v s (fun i => ∏ x, f i x) := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨_,(e.tabulate (fun i x => a ⟨i,x⟩) ha).foldr (Track.const z) hg,fun i => ?_⟩
  dsimp only
  rw [← items_prod (f i)]
  induction items (U i) with
  | nil => exact hz
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, he, ih, ea, List.prod_cons]

end Written
end QuantumCapacity.Effective
