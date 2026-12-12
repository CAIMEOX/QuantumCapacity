import QuantumCapacity.Computability.Written

/-! Effective rational values and comparisons with a single uniform
program, including variable finite sums, products and exponents. -/
namespace QuantumCapacity.Effective
open scoped Classical
variable {ι A : Type} [Primcodable A] {s : ι → A} {x y : ι → ℚ} {n : ι → ℕ}
  {U : ι → Type} [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]

abbrev RatExpr (s : ι → A) := Written RatCode.value s

theorem Track.rat (h : Track s n) : RatExpr s (fun i => (n i : ℚ)) :=
  ⟨_,h.pair (Track.const (0,0)),fun i => by simp [RatCode.value]⟩

namespace RatExpr
open RatCode

theorem const (r : ℚ) : RatExpr s (fun _ => r) := by
  obtain ⟨a,e⟩ := value_surj r
  exact ⟨_,Track.const a,fun _ => e⟩

theorem add (h : RatExpr s x) (k : RatExpr s y) : RatExpr s (fun i => x i + y i) :=
  Written.app h k prim_plus value_plus
theorem mul (h : RatExpr s x) (k : RatExpr s y) : RatExpr s (fun i => x i * y i) :=
  Written.app h k prim_times value_times
theorem neg (h : RatExpr s x) : RatExpr s (fun i => -x i) :=
  Written.map h prim_flip value_flip
theorem inv (h : RatExpr s x) : RatExpr s (fun i => (x i)⁻¹) :=
  Written.map h prim_recip value_recip
theorem sub (h : RatExpr s x) (k : RatExpr s y) : RatExpr s (fun i => x i - y i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm
theorem div (h : RatExpr s x) (k : RatExpr s y) : RatExpr s (fun i => x i / y i) :=
  (h.mul k.inv).congr fun _ => (div_eq_mul_inv ..).symm

theorem le (h : RatExpr s x) (k : RatExpr s y) : Decides s (fun i => x i ≤ y i) := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  have u := ha.snd.snd.succ
  have v := hb.snd.snd.succ
  have H : Decides s (fun i => below (a i) (b i)) :=
    ((ha.fst.mul v).add (hb.snd.fst.mul u)).le ((hb.fst.mul u).add (ha.snd.fst.mul v))
  exact H.congr fun i => by rw [below_iff,ea,eb]

theorem lt (h : RatExpr s x) (k : RatExpr s y) : Decides s (fun i => x i < y i) :=
  (k.le h).not.congr (fun _ => not_le)

theorem floor (h : RatExpr s x) : Track s (fun i => ⌊x i⌋₊) := by
  obtain ⟨a,ha,ea⟩ := h
  exact (ha.map prim_floor).congr fun i => by rw [floor_correct,ea]

theorem ceil (h : RatExpr s x) : Track s (fun i => ⌈x i⌉₊) := by
  obtain ⟨a,ha,ea⟩ := h
  exact (ha.map prim_ceil).congr fun i => by rw [ceil_correct,ea]

variable {f : ∀ i, U i → ℚ}

theorem sum (e : Enum s U) (h : RatExpr (extend s U) (fun z => f z.1 z.2)) :
    RatExpr s (fun i => ∑ a, f i a) :=
  Written.addUp e h value_zero prim_plus value_plus

theorem prod (e : Enum s U) (h : RatExpr (extend s U) (fun z => f z.1 z.2)) :
    RatExpr s (fun i => ∏ a, f i a) :=
  Written.multiply e h value_one prim_times value_times

theorem pow (h : RatExpr s x) (k : Track s n) : RatExpr s (fun i => x i ^ n i) :=
  (prod (f := fun i _ => x i) (Enum.fin k) (h.up _)).congr (by simp)

end RatExpr
end QuantumCapacity.Effective
