import QGapOperationalTable
import QGapCompilerTransfer
import QuantumCapacity.Computability.Lists

/-!
Rounding Choi entries on a bounded grid. Sign tests only see expressions
from the existing scalar language. Every search is bounded by input
dimension times grid size, since this dimension bounds the entry norm.
-/
noncomputable section
namespace QuantumCapacity.Grid
open QGapCompiler Effective ScalarCode

def RealSign : Prop := PrimrecPred (fun s : ScalarCode => 0 ≤ (value s).re)

abbrev Input := ScalarCode × ℕ × ℕ
def test (p : Input) (k : ℕ) :=
  0 ≤ (value (node 2
    (node 1 (node 3 p.1 (node 0 p.2.1 0)) (node 0 (p.2.1 * p.2.2) 0))
    (node 0 k 0))).re

theorem test_iff (s n d k : ℕ) :
    test (s,n,d) k ↔ (k:ℝ) ≤ (value s).re * n + ↑(n*d : ℕ) := by
  simp only [test, value_node, applyOp, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero, sub_nonneg]

open scoped Classical in
def largest (p : Input) :=
  Nat.findGreatest (test p) (p.2.1 * p.2.2 + p.2.1 * p.2.2)

theorem largest_primrec (h : RealSign) : Primrec largest := by
  open Primrec in
  have hm : Primrec (fun p : Input => p.2.1 * p.2.2) :=
    nat_mul.comp (fst.comp snd) (snd.comp snd)
  open Primrec in
  have hp : PrimrecRel test :=
    PrimrecPred.comp (p := fun s : ScalarCode => 0 ≤ (value s).re) h (node_primrec 2
      (node_primrec 1
        (node_primrec 3 (fst.comp fst) (node_primrec 0 (fst.comp (snd.comp fst)) (const 0)))
        (node_primrec 0 (hm.comp fst) (const 0)))
      (node_primrec 0 snd (const 0)))
  classical
  exact Primrec.nat_findGreatest (Primrec.nat_add.comp hm hm) hp

abbrev Signed := ℕ × ℕ
abbrev Gaussian := Signed × Signed

def num (s : Signed) : ℝ := (s.1:ℝ) - s.2
def val (z : Gaussian) : ℂ := (num z.1 : ℂ) + num z.2 * Complex.I

def floorGrid (s n d : ℕ) : Signed := (largest (s,n,d), n*d)

theorem floorGrid_eq (s n d : ℕ) (h : |(value s).re| ≤ d) :
    num (floorGrid s n d) = (⌊(value s).re * n⌋ : ℤ) := by
  classical
  let k := largest (s,n,d)
  let m := n * d
  have hb : -(m:ℝ) ≤ (value s).re * n ∧ (value s).re * n ≤ m := by
    unfold m
    push_cast
    have h₀ := Nat.cast_nonneg (α := ℝ) n
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h).1 h₀]
    · linarith only [mul_le_mul_of_nonneg_right (abs_le.mp h).2 h₀]
  have h0 : test (s,n,d) 0 := (test_iff _ _ _ _).mpr (by
    rw [Nat.cast_zero]
    exact neg_le_iff_add_nonneg.mp hb.1)
  have hk : (k:ℝ) ≤ (value s).re * n + m :=
    (test_iff _ _ _ _).mp (Nat.findGreatest_spec (n := m + m) (Nat.zero_le _) h0)
  have hk' : (value s).re * n + m < (k:ℝ) + 1 := by
    by_cases hl : k+1 ≤ m+m
    · have hnot : ¬test (s,n,d) (k+1) :=
        Nat.findGreatest_is_greatest (show k < k+1 from Nat.lt_succ_self _) hl
      simpa only [Nat.cast_add, Nat.cast_one] using
        lt_of_not_ge (mt (test_iff _ _ _ _).mpr hnot)
    have hm : (m:ℝ)+m < (k:ℝ)+1 := by exact_mod_cast lt_of_not_ge hl
    linarith only [hm,hb.2]
  have he : ⌊(value s).re * n⌋ = (k:ℤ) - m := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith only [hk,hk']
  rw [he]
  push_cast
  rfl

def plus (x y : Gaussian) : Gaussian :=
  ((x.1.1 + y.1.1, x.1.2 + y.1.2), (x.2.1 + y.2.1, x.2.2 + y.2.2))
def neg (x : Gaussian) : Gaussian := ((x.1.2,x.1.1),(x.2.2,x.2.1))
def scale (k : ℕ) (x : Gaussian) : Gaussian :=
  ((k*x.1.1,k*x.1.2),(k*x.2.1,k*x.2.2))
def nat (k : ℕ) : Gaussian := ((k,0),(0,0))
def sum (l : List Gaussian) : Gaussian := l.foldr plus (nat 0)
def divide (x : Gaussian) (k : ℕ) : Fraction × Fraction :=
  ((x.1.1,x.1.2,k-1),(x.2.1,x.2.2,k-1))

theorem val_plus (x y : Gaussian) : val (plus x y) = val x + val y := by
  simp [plus, val, num]
  ring

theorem val_neg (x : Gaussian) : val (neg x) = -val x := by
  simp [neg, val, num]
  ring

theorem val_scale (k : ℕ) (x : Gaussian) : val (scale k x) = k * val x := by
  simp [scale, val, num]
  ring

theorem val_nat (k : ℕ) : val (nat k) = k := by simp [nat, val, num]

theorem val_sum (l : List Gaussian) : val (sum l) = (l.map val).sum := by
  induction l with
  | nil => simp [sum,val_nat]
  | cons x l ih => simp only [sum, List.foldr_cons, val_plus, List.map_cons, List.sum_cons]
                   exact congrArg (val x + ·) ih

theorem val_divide (x : Gaussian) (k : ℕ) (hk : 0 < k) :
    value (QGapTable.pairCode (divide x k)) = val x / k := by
  rw [QGapTable.pairCode_value, divide, Fraction.value, Fraction.value]
  dsimp only
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  simp only [val,num,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast]
  ring

def nearby (s n d : ℕ) : Gaussian :=
  let re := floorGrid s n d
  let im := floorGrid (node 3 s (node 7 3 1)) n d
  let im' := floorGrid (node 2 0 (node 3 s (node 7 3 1))) n d
  ((re.1 + re.1, re.2 + re.2), (im'.1 + im.2, im'.2 + im.1))

theorem nearby_eq (s n d : ℕ) (hs : ‖value s‖ ≤ d) (hn : 0 < n) :
    val (nearby s n d) = ↑(2*n : ℕ) * Rational.nearby n (value s) := by
  have h1 := floorGrid_eq s n d ((Complex.abs_re_le_norm _).trans hs)
  have hm : (value (node 3 s (node 7 3 1))).re = -(value s).im := by
    rw [value_node, QGapTable.fourth_root]
    simp [applyOp]
  have hp : (value (node 2 0 (node 3 s (node 7 3 1)))).re = (value s).im := by
    rw [value_node]
    simp [applyOp,hm]
  have h2 := floorGrid_eq (node 3 s (node 7 3 1)) n d (by
    rw [hm,abs_neg]
    exact (Complex.abs_im_le_norm _).trans hs)
  have h3 := floorGrid_eq (node 2 0 (node 3 s (node 7 3 1))) n d (by
    rw [hp]
    exact (Complex.abs_im_le_norm _).trans hs)
  rw [hm] at h2
  rw [hp] at h3
  unfold num at h1 h2 h3
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [mul_comm (value s).re] at h1
  rw [neg_mul, mul_comm (value s).im] at h2
  rw [mul_comm (value s).im] at h3
  apply Complex.ext <;>
    simp [nearby,val,num,Rational.nearby,Rational.cut] <;>
    field_simp <;> linarith only [h1,h2,h3]

section Recursion
variable {ι A B : Type} [Primcodable A] [Primcodable B] {s : ι → A}

private theorem primitive {f : A → B} (h : Track (id : A → A) f) : Primrec f := by
  obtain ⟨F,hF,hf⟩ := h
  exact hF.of_eq hf

theorem plus_primrec : Primrec₂ plus := by
  apply Primrec₂.mk
  apply primitive
  have h := Track.input (id : Gaussian × Gaussian → Gaussian × Gaussian)
  have x := h.fst
  have y := h.snd
  exact ((x.fst.fst.add y.fst.fst).pair (x.fst.snd.add y.fst.snd)).pair
    ((x.snd.fst.add y.snd.fst).pair (x.snd.snd.add y.snd.snd))

theorem neg_primrec : Primrec neg := by
  apply primitive
  have x := Track.input (id : Gaussian → Gaussian)
  exact (x.fst.snd.pair x.fst.fst).pair (x.snd.snd.pair x.snd.fst)

theorem scale_primrec : Primrec₂ scale := by
  apply Primrec₂.mk
  apply primitive
  have h := Track.input (id : ℕ × Gaussian → ℕ × Gaussian)
  have k := h.fst
  have x := h.snd
  exact ((k.mul x.fst.fst).pair (k.mul x.fst.snd)).pair
    ((k.mul x.snd.fst).pair (k.mul x.snd.snd))

theorem nat_primrec : Primrec nat :=
  (Primrec.id.pair (Primrec.const 0)).pair (Primrec.const (0,0))

theorem sum_primrec : Primrec sum := by
  apply primitive
  exact (Track.input (id : List Gaussian → List Gaussian)).foldr (Track.const _) plus_primrec

theorem divide_primrec : Primrec₂ divide := by
  apply Primrec₂.mk
  apply primitive
  have h := Track.input (id : Gaussian × ℕ → Gaussian × ℕ)
  have x := h.fst
  have k := h.snd.sub (.const 1)
  exact (x.fst.fst.pair (x.fst.snd.pair k)).pair (x.snd.fst.pair (x.snd.snd.pair k))

theorem floor_track (h : RealSign) {z n d : ι → ℕ}
    (hz : Track s z) (hn : Track s n) (hd : Track s d) :
    Track s (fun i => floorGrid (z i) (n i) (d i)) :=
  ((hz.pair (hn.pair hd)).map (largest_primrec h)).pair (hn.mul hd)

theorem nearby_track (h : RealSign) {z n d : ι → ℕ}
    (hz : Track s z) (hn : Track s n) (hd : Track s d) :
    Track s (fun i => nearby (z i) (n i) (d i)) := by
  have hm := hz.app (Track.const (node 7 3 1))
    (show Primrec₂ (node 3) from (node_primrec 3 Primrec.fst Primrec.snd).to₂)
  have hp := (Track.const 0).app hm
    (show Primrec₂ (node 2) from (node_primrec 2 Primrec.fst Primrec.snd).to₂)
  have r := floor_track h hz hn hd
  have m := floor_track h hm hn hd
  have p := floor_track h hp hn hd
  exact ((r.fst.add r.fst).pair (r.snd.add r.snd)).pair
    ((p.fst.add m.snd).pair (p.snd.add m.fst))

end Recursion
#print axioms nearby_eq
#print axioms nearby_track
end QuantumCapacity.Grid
end
