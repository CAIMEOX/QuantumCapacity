import QGapFeeRate

/-!
# Uniform realization with a real letter price

The physical input and output types may depend on the finite test.
The model below contains the unnormalized Choi matrix itself. Both
the finite-block functional and its supremum are computed with the
same pure-reference definition as in Q19.
-/
noncomputable section
open Matrix Finset QGapCompiler
open QGap.Resampling (Law)
open scoped ComplexOrder
namespace QGap

structure Device where
  A : Type
  B : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [da : DecidableEq A]
  [db : DecidableEq B]
  [na : Nonempty A]
  [nb : Nonempty B]
  matrix : Choi A B

attribute [instance] Device.fa Device.fb Device.da Device.db Device.na Device.nb

namespace Device

def make {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (J : Choi A B) : Device where
  A := A
  B := B
  matrix := J

def value (d : Device) := regularized d.matrix
def block (d : Device) (n : ℕ) := a d.matrix n
def ok (d : Device) := Valid d.matrix

def rational (d : Device) := d.matrix.PosDef ∧
    (∀ i j, Rational.Pair (d.matrix i j)) ∧ Channel d.matrix

def round (d : Device) (b : d.B) : Device :=
  make (Rational.approx d.matrix b)

theorem rounded (d : Device) (hd : d.ok) (b : d.B) :
    (d.round b).rational ∧ |(d.round b).value - d.value| < 1 := by
  obtain ⟨hp,hq,hc,hv⟩ := Rational.transfer (valid_channel hd) b
  exact ⟨⟨hp,hq,hc⟩,hv⟩

theorem below (d : Device) (hd : d.ok) {n : ℕ} (hn : 0 < n) :
    d.block n / n ≤ d.value := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl _) hn)
  | succ n =>
    rw [block,Nat.cast_succ]
    exact le_ciSup (reg_bounded (valid_channel hd)) n

theorem above (d : Device) {c : ℝ} (h : ∀ n : ℕ, 0 < n → d.block n / n ≤ c) :
    d.value ≤ c := by
  apply ciSup_le
  intro n
  simpa only [block,Nat.cast_succ] using h (n+1) (Nat.succ_pos _)

end Device

namespace Build
attribute [local instance] QGapCompiler.outcomeDecidableEq
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {X B E : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype E] [DecidableEq E] [Nonempty E]

/-- Use the uniform comparison with error at most one bit per use. -/
def device (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) : Device :=
  let m := Fintype.card X
  let h := Fintype.card (E × B)
  let e := Fintype.card E * m
  let q := width m e h 1
  let _ : NeZero q := NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < 2) (width_two _ _ _ _))
  Device.make (choi (compiledCell (dimZ q) (grid (E × B) q) (numbering X) xi zeta))

def overhead (X B E : Type) [Fintype X] [Fintype B] [Fintype E] : ℕ :=
  let m := Fintype.card X
  let h := Fintype.card (E × B)
  let e := Fintype.card E * m
  let q := width m e h 1
  offset q (h*q)

theorem realizes {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta) :
    (device xi zeta).ok ∧
    ∀ n : ℕ, 0 < n →
      |(device xi zeta).block n / n - overhead X B E - opt xi zeta n / n| ≤ 1 := by
  have h := eq3 hxi hzeta 1 zero_lt_one
  simp only [Nat.cast_one,inv_one] at h
  exact h

omit [Nonempty B] [Nonempty E] [Nonempty X] [DecidableEq X] in
lemma laws {n : ℕ} (P : Law (Fin n → X)) :
    (∀ a, 0 ≤ P.mass a) ∧ ∑ a, P.mass a = 1 := ⟨P.nonneg,P.total⟩

def price (c : X → ℚ) (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ) :=
  device (QGapFee.adjust xi c) zeta

def gain (c : X → ℚ) (B E : Type) [Fintype B] [Fintype E] :=
  overhead X (QGapFee.Charged B (QGapFee.width c)) E

theorem price_valid {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (c : X → ℚ) (hxi : States xi) (hzeta : States zeta) :
    (price c xi zeta).ok := (realizes (QGapFee.adjust_valid hxi c) hzeta).1

theorem lower {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta)
    (fee : X → ℝ) (c : X → ℚ) (hc : ∀ x, |(c x:ℝ) - fee x| ≤ 1)
    {n : ℕ} (hn : 0 < n) (P : Law (Fin n → X)) :
    QGapFee.raw P.mass xi zeta fee / n + QGapFee.shift c + gain c B E - 2 ≤
      (price c xi zeta).block n / n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hh := QGapFee.adjust_valid hxi c
  have h1 := (abs_le.mp ((realizes hh hzeta).2 n hn)).1
  have h2 := (QGapFee.adjusted P.nonneg P.total hxi zeta c fee hc).1
  rw [Fintype.card_fin] at h2
  have h3 := le_ciSup (opt_bounded hh hzeta n) (⟨P.mass,laws P⟩ : Laws X n)
  have h4 := div_le_div_of_nonneg_right (h2.trans h3) hn'.le
  rw [add_div,mul_div_cancel_left₀ _ hn'.ne'] at h4
  change _ ≤ opt (QGapFee.adjust xi c) zeta n / n at h4
  unfold price gain
  linarith only [h1,h4]

theorem upper {xi : X → Matrix B B ℂ} {zeta : X → Matrix E E ℂ}
    (hxi : States xi) (hzeta : States zeta)
    (fee : X → ℝ) (c : X → ℚ) (hc : ∀ x, |(c x:ℝ) - fee x| ≤ 1)
    {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv : ∀ P : Law (Fin n → X), QGapFee.raw P.mass xi zeta fee ≤ (n:ℝ)*v) :
    (price c xi zeta).block n / n ≤ v + QGapFee.shift c + gain c B E + 3 := by
  have hh := QGapFee.adjust_valid hxi c
  have h1 := (abs_le.mp ((realizes hh hzeta).2 n hn)).2
  have h2 : opt (QGapFee.adjust xi c) zeta n / n ≤ v + QGapFee.shift c + 2 := by
    rw [div_le_iff₀' (by positivity : 0 < (n:ℝ))]
    apply ciSup_le
    intro p
    let P : Law (Fin n → X) := ⟨p.val,p.property.1,p.property.2⟩
    have h := (QGapFee.adjusted P.nonneg P.total hxi zeta c fee hc).2
    rw [Fintype.card_fin] at h
    apply h.trans
    calc
      _ ≤ n * v + n * ((QGapFee.shift c : ℝ) + 2) := add_le_add (hv P) le_rfl
      _ = _ := by ring
  unfold price gain
  linarith only [h1,h2]

#print axioms realizes
#print axioms price_valid
#print axioms lower
#print axioms upper

end Build
end QGap
