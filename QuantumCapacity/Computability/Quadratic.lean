import QuantumCapacity.Computability.Predicates
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.LinearCombination

/-! Exact comparison in a variable real quadratic extension. Coefficient
pairs need not be unique. The order test also works for a square radicand
and for zero, and never asks a real comparison oracle. -/
noncomputable section
namespace QuantumCapacity.Effective
open scoped Classical
variable {ι κ A B : Type} [Primcodable A] [Primcodable B] {s : ι → A} {t : κ → B}
  {d : ι → ℚ} {x y : ι → ℝ} {n : ι → ℕ} {P : ι → Prop}
  {U : ι → Type} [∀ i, Numbering (U i)] [∀ i, Catalogue (U i)] [∀ i, Fintype (U i)]

def quadratic (d a b : ℚ) : ℝ := a + b * Real.sqrt (d:ℝ)

theorem quadratic_mul {d : ℚ} (hd : 0 ≤ d) (a b r t : ℚ) :
    quadratic d (a*r + b*t*d) (a*t + b*r) = quadratic d a b * quadratic d r t := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ d by exact_mod_cast hd)
  unfold quadratic
  push_cast
  linear_combination -(b:ℝ) * (t:ℝ) * h

private theorem sign_real {D : ℝ} (hd : 0 ≤ D) (a b : ℝ) :
    0 < a + b * Real.sqrt D ↔
      (0 < a ∧ (0 ≤ b ∨ b^2*D < a^2)) ∨ (0 < b ∧ a^2 < b^2*D) := by
  have he : (b*Real.sqrt D)^2 = b^2*D := by rw [mul_pow,Real.sq_sqrt hd]
  rw [← he]
  have hn := Real.sqrt_nonneg D
  constructor
  · intro h
    by_cases ha : 0 < a
    · left
      refine ⟨ha,or_iff_not_imp_left.mpr fun hb => ?_⟩
      have hu := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hb).le hn
      nlinarith only [h,ha,hu]
    · have ht : 0 < b * Real.sqrt D := by linarith
      exact Or.inr ⟨pos_of_mul_pos_left ht hn,by nlinarith only [h,ht,not_lt.mp ha]⟩
  · rintro (⟨ha,hb|hb⟩|⟨hb,h⟩)
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg hb hn)
    · nlinarith only [ha,hb]
    · nlinarith only [mul_nonneg hb.le hn,h]

theorem quadratic_pos {d : ℚ} (hd : 0 ≤ d) (a b : ℚ) :
    0 < quadratic d a b ↔
      (0 < a ∧ (0 ≤ b ∨ b^2*d < a^2)) ∨ (0 < b ∧ a^2 < b^2*d) := by
  rw [quadratic,sign_real (by exact_mod_cast hd)]
  norm_cast

structure Root (s : ι → A) (d : ι → ℚ) : Prop where
  rat : RatExpr s d
  nn : ∀ i, 0 ≤ d i

def Radical (s : ι → A) (d : ι → ℚ) (x : ι → ℝ) : Prop :=
  ∃ a b, RatExpr s a ∧ RatExpr s b ∧ ∀ i, quadratic (d i) (a i) (b i) = x i

theorem Root.up (h : Root s d) (U : ι → Type) [∀ i, Numbering (U i)] :
    Root (extend s U) (fun z => d z.1) := ⟨h.rat.up U,fun _ => h.nn _⟩

namespace Radical

theorem congr (h : Radical s d x) (he : ∀ i, x i = y i) : Radical s d y := funext he ▸ h

theorem pull (h : Radical s d x) {u : κ → ι} (hu : Track t (fun i => s (u i))) :
    Radical t (fun j => d (u j)) (fun j => x (u j)) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨_,_,ha.pull hu,hb.pull hu,fun j => e _⟩

theorem up (h : Radical s d x) (U : ι → Type) [∀ i, Numbering (U i)] :
    Radical (extend s U) (fun z => d z.1) (fun z => x z.1) :=
  h.pull (u := Sigma.fst) (outer s U)

theorem rat {r : ι → ℚ} (h : RatExpr s r) :
    Radical s d (fun i => (r i : ℝ)) :=
  ⟨_,_,h,.const 0,fun _ => by simp [quadratic]⟩

theorem nat (h : Track s n) : Radical s d (fun i => (n i:ℝ)) :=
  (rat h.rat).congr (fun _ => by simp)

theorem sqrt : Radical s d (fun i => Real.sqrt (d i : ℝ)) :=
  ⟨_,_,.const 0,.const 1,fun _ => by simp [quadratic]⟩

theorem zero : Radical s d (fun _ => 0) := (rat (.const 0)).congr (by simp)
theorem one : Radical s d (fun _ => 1) := (rat (.const 1)).congr (by simp)
theorem two : Radical s d (fun _ => 2) := (rat (.const 2)).congr (by simp)

theorem ite [DecidablePred P] (hp : Decides s P) (h : Radical s d x) (k : Radical s d y) :
    Radical s d (fun i => if P i then x i else y i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨r,t,hr,ht,f⟩ := k
  exact ⟨_,_,Written.ite hp ha hr,Written.ite hp hb ht,fun i => by
    by_cases hi : P i <;> simp [hi,e,f]⟩

theorem neg (h : Radical s d x) : Radical s d (fun i => -x i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨_,_,ha.neg,hb.neg,fun i => ?_⟩
  dsimp only
  rw [← e]
  simp [quadratic,add_comm]

theorem add (h : Radical s d x) (k : Radical s d y) :
    Radical s d (fun i => x i + y i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨r,t,hr,ht,f⟩ := k
  refine ⟨_,_,ha.add hr,hb.add ht,fun i => ?_⟩
  dsimp only
  rw [← e,← f]
  unfold quadratic
  push_cast
  ring

theorem sub (h : Radical s d x) (k : Radical s d y) :
    Radical s d (fun i => x i - y i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem mul (h : Radical s d x) (k : Radical s d y) (hd : Root s d) :
    Radical s d (fun i => x i * y i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨r,t,hr,ht,f⟩ := k
  refine ⟨_,_,(ha.mul hr).add ((hb.mul ht).mul hd.rat), (ha.mul ht).add (hb.mul hr),?_⟩
  intro i
  dsimp only
  rw [quadratic_mul (hd.nn i),e,f]

theorem sq (h : Radical s d x) (hd : Root s d) : Radical s d (fun i => x i ^ 2) :=
  (h.mul h hd).congr fun _ => (_root_.sq _).symm

theorem pos (h : Radical s d x) (hd : Root s d) : Decides s (fun i => 0 < x i) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have z := RatExpr.const (s := s) 0
  have u := ha.pow (Track.const 2)
  have v := (hb.pow (Track.const 2)).mul hd.rat
  refine (((z.lt ha).and ((z.le hb).or (v.lt u))).or ((z.lt hb).and (u.lt v))).congr ?_
  intro i
  rw [← e,quadratic_pos (hd.nn i)]

theorem lt (h : Radical s d x) (k : Radical s d y) (hd : Root s d) :
    Decides s (fun i => x i < y i) := ((k.sub h).pos hd).congr fun _ => sub_pos

theorem sum {f : ∀ i, U i → ℝ} (e : Enum s U)
    (h : Radical (extend s U) (fun z => d z.1) (fun z => f z.1 z.2)) :
    Radical s d (fun i => ∑ x, f i x) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  refine ⟨_,_,RatExpr.sum (f := fun i x => a ⟨i,x⟩) e ha,
    RatExpr.sum (f := fun i x => b ⟨i,x⟩) e hb,fun i => ?_⟩
  simp only [quadratic,Rat.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => he ⟨i,x⟩

/- Each multiplication in a product uses the same radicand. It is
attached to the factors before the primitive-recursive fold. -/
private abbrev Coeff := RatCode × RatCode

private def times (v : RatCode × Coeff) (c : Coeff) : Coeff :=
  let (d,a,b) := v
  let (r,t) := c
  ((a.times r).plus ((b.times t).times d), (a.times t).plus (b.times r))

private theorem prim_times : Primrec₂ times := by
  apply Track.primitive₂
  have p := Track.input (id : (RatCode × Coeff) × Coeff → (RatCode × Coeff) × Coeff)
  have a := p.fst.snd.fst
  have b := p.fst.snd.snd
  have r := p.snd.fst
  have t := p.snd.snd
  exact ((a.app r RatCode.prim_times).app
    ((b.app t RatCode.prim_times).app p.fst.fst RatCode.prim_times) RatCode.prim_plus).pair
    ((a.app t RatCode.prim_times).app (b.app r RatCode.prim_times) RatCode.prim_plus)

theorem prod {f : ∀ i, U i → ℝ} (e : Enum s U)
    (h : Radical (extend s U) (fun z => d z.1) (fun z => f z.1 z.2)) (hd : Root s d) :
    Radical s d (fun i => ∏ x, f i x) := by
  obtain ⟨a,b,⟨ac,ha,ea⟩,⟨bc,hb,eb⟩,he⟩ := h
  obtain ⟨dc,hc,ec⟩ := hd.rat
  have ht := e.tabulate (fun i x => (dc i, ac ⟨i,x⟩, bc ⟨i,x⟩)) ((hc.up U).pair (ha.pair hb))
  have hr := ht.foldr (Track.const (RatCode.one,RatCode.zero)) prim_times
  refine ⟨_,_,⟨_,hr.fst,fun _ => rfl⟩,⟨_,hr.snd,fun _ => rfl⟩,fun i => ?_⟩
  dsimp only
  rw [← items_prod (f i)]
  induction items (U i) with
  | nil => simp [RatCode.value_zero,RatCode.value_one,quadratic]
  | cons x xs ih =>
    simp only [List.map_cons,List.foldr_cons,times,RatCode.value_plus,RatCode.value_times,
      ec,ea,eb,List.prod_cons]
    rw [quadratic_mul (hd.nn i),ih]
    exact congrArg (· * (xs.map (f i)).prod) (he ⟨i,x⟩)

theorem pow (h : Radical s d x) (k : Track s n) (hd : Root s d) :
    Radical s d (fun i => x i ^ n i) :=
  (prod (f := fun i _ => x i) (Enum.fin k) (h.up _) hd).congr (by simp)

end Radical
end QuantumCapacity.Effective
end
