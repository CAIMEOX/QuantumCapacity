import QGapFeeProduct
import QGapCompilerComparison
import QGapCompilerTransfer
import QGapLetterRat

/-!
# From rational letter fees to one unpriced signal family

The shift and dimension below use only rational and natural operations.
The loss per use is at most 2 bits, including 1 bit for the public
sector. This suffices with the explicit packing from Q18.
-/
open Matrix Finset QGapCompiler
open scoped ComplexOrder
namespace QGapFee

variable {X : Type} [Fintype X]
def shift (c : X → ℚ) := ∑ x, ⌈|c x|⌉₊
def width (c : X → ℚ) := 2*shift c + 1
def rates (c : X → ℚ) (x : X) := (c x + shift c) / width c

lemma width_pos (c : X → ℚ) : 0 < width c := Nat.succ_pos _

lemma shift_ge (c : X → ℚ) (x : X) : |c x| ≤ shift c := by
  have hh : ⌈|c x|⌉₊ ≤ shift c :=
    single_le_sum (f := fun y => ⌈|c y|⌉₊) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hh)

lemma rates_valid (c : X → ℚ) (x : X) : (rates c x : ℝ) ∈ Set.Icc 0 1 := by
  have hg := abs_le.mp (shift_ge c x)
  have hw : 0 < (width c : ℚ) := by exact_mod_cast width_pos c
  have hl : 0 ≤ rates c x := div_nonneg (by linarith) hw.le
  have hu : rates c x ≤ 1 := by
    rw [rates, div_le_iff₀ hw,width]
    push_cast
    linarith
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

lemma rates_eq (c : X → ℚ) (x : X) :
    (rates c x : ℝ) * width c = (c x : ℝ) + shift c := by
  have hw : 0 < (width c : ℝ) := by exact_mod_cast width_pos c
  simp only [rates,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,div_mul_cancel₀ _ hw.ne']

noncomputable section

variable {N B E : Type} [Fintype N] [DecidableEq N] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

def adjust (xi : X → Matrix B B ℂ) (c : X → ℚ) :=
  charged xi (width c) (rates c)

theorem adjust_valid {xi : X → Matrix B B ℂ} (hxi : States xi) (c : X → ℚ) :
    States (adjust xi c) := charged_states hxi _ _ (rates_valid c)

lemma rate_total (c : X → ℚ) (p : (N → X) → ℝ) (hp : ∑ x, p x = 1) :
    (∑ x, p x * ∑ i, (rates c (x i) : ℝ)) * width c =
      (∑ x, p x * ∑ i, (c (x i) : ℝ)) + Fintype.card N * (shift c : ℝ) := by
  simp only [sum_mul,mul_assoc]
  have he (x : N → X) : (∑ i, (rates c (x i) : ℝ)) * width c =
      (∑ i, (c (x i) : ℝ)) + Fintype.card N * (shift c : ℝ) := by
    simp only [sum_mul,rates_eq,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [he,mul_add,sum_add_distrib,← sum_mul,hp,one_mul]

def raw (p : (N → X) → ℝ) (xi : X → Matrix B B ℂ) (zeta : X → Matrix E E ℂ)
    (fee : X → ℝ) := bits (ideal p xi zeta) + ∑ x, p x * ∑ i, fee (x i)

theorem adjusted {p : (N → X) → ℝ} (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    {xi : X → Matrix B B ℂ} (hxi : States xi) (zeta : X → Matrix E E ℂ)
    (c : X → ℚ) (fee : X → ℝ) (hc : ∀ x, |(c x:ℝ) - fee x| ≤ 1) :
    raw p xi zeta fee + Fintype.card N * ((shift c:ℝ) - 1) ≤
      bits (ideal p (adjust xi c) zeta) ∧
    bits (ideal p (adjust xi c) zeta) ≤
      raw p xi zeta fee + Fintype.card N * ((shift c:ℝ) + 2) := by
  have h := shifted hp ht hxi zeta (width c) (rates c) (rates_valid c)
  dsimp only at h
  rw [rate_total c p ht] at h
  have he : |(∑ x, p x * ∑ i, (c (x i):ℝ)) -
      (∑ x, p x * ∑ i, fee (x i))| ≤ Fintype.card N := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ x, p x * (Fintype.card N:ℝ) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sub,abs_mul,abs_of_nonneg (hp x),← sum_sub_distrib]
        apply mul_le_mul_of_nonneg_left _ (hp x)
        have hh := sum_le_sum (s := univ) fun i _ => hc (x i)
        exact (abs_sum_le_sum_abs ..).trans (by simpa using hh)
      _ = _ := by rw [← sum_mul,ht,one_mul]
  rw [abs_le] at he
  unfold raw adjust
  constructor <;> linarith only [h.1,h.2,he.1,he.2]

end
#print axioms adjust_valid
#print axioms adjusted
end QGapFee
