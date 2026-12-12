import QGapEquation

/-!
# Finite permutation tests and the gap conversion

Word evaluation is by a single family of permutations on a common
nonempty set, and all tests use the same uniform root. The
regularized coherent information uses every positive block length.
-/
open Finset QGap.Resampling QGap.Readback QGap.Small
open scoped Classical ComplexOrder
noncomputable section
namespace QGap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

section Sources
variable {G V U I T : Type} [Fintype T]
  (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)

/-- The two promises quantify over actions with no given size cutoff. -/
def PerfectCase :=
  ∃ n : ℕ, 0 < n ∧ ∃ π : Action (Fin n) G, rejection W test μ π = 0

def NegativeCase (g : ℚ) :=
  ∀ n : ℕ, 0 < n → ∀ π : Action (Fin n) G, (g : ℝ) ≤ rejection W test μ π

def relabel (e : V ≃ U) (π : Action V G) : Action U G := fun g => e.permCongr (π g)

lemma step_relabel (e : V ≃ U) (π : Action V G) (a : G × Bool) (v : V) :
    step (relabel e π) a (e v) = e (step π a v) := by
  rcases a with ⟨g,b⟩
  cases b
  · change ((e.symm.trans (π g)).trans e).symm (e v) = e ((π g).symm v)
    simp
  · change (e.permCongr (π g)) (e v) = e (π g v)
    simp

lemma walk_relabel (e : V ≃ U) (π : Action V G) (v : V) (w : Word G) :
    walk (relabel e π) w (e v) = e (walk π w v) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [walk,Equiv.trans_apply,ih,step_relabel]

lemma rejection_relabel [Fintype V] [Fintype U] (e : V ≃ U) (π : Action V G) :
    rejection W test μ (relabel e π) = rejection W test μ π := by
  have he (v : V) : actual W (relabel e π) (e v) = actual W π v := by
    funext i
    exact congrArg bit (propext (by rw [walk_relabel,e.injective.eq_iff]))
  rw [rejection,rejection,Fintype.card_congr e]
  congr 1
  apply E_congr
  intro t
  rw [← Equiv.sum_comp e (fun u => bad (test t (actual W (relabel e π) u)))]
  simp only [he]

lemma arbitrary_action [Fintype V] [Nonempty V] {g : ℚ}
    (h : NegativeCase W test μ g) (π : Action V G) :
    (g:ℝ) ≤ rejection W test μ π := by
  let e := Fintype.equivFin V
  exact (h _ Fintype.card_pos (relabel e π)).trans_eq (rejection_relabel W test μ e π)

end Sources

/-- The output data of the conversion. -/
structure Trial where
  channel : Device
  low : ℚ
  high : ℚ

namespace Trial

def gap (t : Trial) (yes no : Prop) : Prop :=
  t.channel.ok ∧ 8 < (t.high:ℝ) - t.low ∧
    (yes → ∃ n : ℕ, 0 < n ∧ (t.high:ℝ) ≤ t.channel.block n / n) ∧
    (no → ∀ n : ℕ, 0 < n → t.channel.block n / n ≤ t.low)

theorem values {t : Trial} {yes no : Prop} (h : t.gap yes no) :
    (yes → (t.high:ℝ) ≤ t.channel.value) ∧ (no → t.channel.value ≤ t.low) := by
  constructor
  · intro hy
    obtain ⟨n,hn,hv⟩ := h.2.2.1 hy
    exact hv.trans (t.channel.below h.1 hn)
  exact fun hn => t.channel.above (h.2.2.2 hn)

def midpoint (t : Trial) : ℚ := (t.low+t.high)/2
def chooseHigh (t : Trial) (q : ℚ) : Bool := decide (t.midpoint < q)

/-- Robust to one unit for rational approximation and another for
the hypothetical numerical evaluator. -/
theorem robust {t : Trial} {yes no : Prop} (h : t.gap yes no) (b : t.channel.B) :
    (t.channel.round b).rational ∧
    ∀ q : ℚ, |(q:ℝ) - (t.channel.round b).value| ≤ 1 →
      (yes → t.chooseHigh q = true) ∧ (no → t.chooseHigh q = false) := by
  obtain ⟨hr,hd⟩ := t.channel.rounded h.1 b
  refine ⟨hr,?_⟩
  intro q hq
  have htwo := (abs_sub_le (q:ℝ) (t.channel.round b).value t.channel.value).trans
    (add_le_add hq hd.le)
  obtain ⟨hl,hu⟩ := abs_le.mp htwo
  constructor
  · intro hy
    rw [chooseHigh]
    apply decide_eq_true
    rw [← Rat.cast_lt (K := ℝ),midpoint]
    push_cast
    linarith only [hl,h.2.1,(values h).1 hy]
  · intro hn
    rw [chooseHigh]
    apply decide_eq_false
    rw [not_lt,← Rat.cast_le (K := ℝ),midpoint]
    push_cast
    linarith only [hu,h.2.1,(values h).2 hn]

/-- Empty legal alphabet implies the perfect case is impossible. -/
def trivial : Trial := ⟨Device.make (1 : QGapCompiler.Choi Unit Unit),2,14⟩

lemma trivial_ok : trivial.channel.ok := by
  change QGapCompiler.Valid (1 : QGapCompiler.Choi Unit Unit)
  refine ⟨Matrix.PosSemidef.one,?_,?_⟩
  · intro i j
    rw [Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  intro x y
  simp

lemma trivial_gap {yes no : Prop} (hy : ¬yes) : trivial.gap yes no := by
  refine ⟨trivial_ok,by norm_num [trivial],fun hp => False.elim (hy hp),?_⟩
  intro _ n hn
  have hh : QGapCompiler.Channel (1 : QGapCompiler.Choi Unit Unit) :=
    QGapCompiler.valid_channel trivial_ok
  have h : QGapCompiler.a (1 : QGapCompiler.Choi Unit Unit) n ≤ 0 := by
    apply ciSup_le
    intro x
    simpa [QGapCompiler.bits] using QGapCompiler.test_bound hh x
  change QGapCompiler.a (1 : QGapCompiler.Choi Unit Unit) n / n ≤ (↑(2:ℚ):ℝ)
  exact (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)).trans (by norm_num)

end Trial

section Conversion
variable {G I T : Type} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [Fintype T]
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T) (g : ℚ) (hg : 0 < g)

abbrev plan := Plan.fromWords W g hg

/-- Any hash code passing the stated finite test works. The branch
condition concerns only the finite local alphabet. -/
def convert {H : ℕ} (M : (plan W g hg).Code H) : Trial := by
  let p := plan W g hg
  let d := p.letters rfl M W test μ
  by_cases hx : Nonempty (p.Alpha H W test μ)
  · exact ⟨d.machine p,
        p.low H (d.priceOffset p) (d.compilerOffset p),
        p.high H (d.priceOffset p) (d.compilerOffset p)⟩
  exact Trial.trivial

/-- The core theorem for arbitrary finite tests. The gap conclusion
means that one fixed algebraic Choi matrix satisfies both implications
with separated rational thresholds. No coding theorem is assumed. -/
theorem convert_gap {H : ℕ} [NeZero H] (hH : (plan W g hg).packing ≤ H)
    (M : (plan W g hg).Code H) (hm : (plan W g hg).HashOK M) :
    (convert W test μ g hg M).gap (PerfectCase W test μ) (NegativeCase W test μ g) := by
  let p := plan W g hg
  let d := p.letters rfl M W test μ
  by_cases hx : Nonempty (p.Alpha H W test μ)
  · rw [convert,dite_eq_left hx]
    obtain ⟨hok,hy,hn⟩ := equation35 p rfl M W test μ hH hm (Plan.fromWords_fits W g hg)
    obtain ⟨hl,hu,hw⟩ := p.thresholds hH (d.priceOffset p) (d.compilerOffset p)
    refine ⟨hok,hw,?_,?_⟩
    · rintro ⟨n,hpos,π,h⟩
      exact ⟨n,hpos,hu.le.trans (hy n hpos π h)⟩
    intro hno n hpos
    let : NeZero n := ⟨hpos.ne'⟩
    exact (hn n hpos (arbitrary_action W test μ hno)).trans hl.le
  rw [convert,dite_eq_right hx]
  apply Trial.trivial_gap
  rintro ⟨n,hpos,π,h⟩
  let : NeZero n := ⟨hpos.ne'⟩
  let : LinearOrder ((Fin n × Fin H) × G) := ordered _
  exact p.empty_excludes W test μ π (not_nonempty_iff.mp hx) h

omit [DecidableEq G] in
/-- The test on a candidate hash is a strict inequality of algebraic
numbers. The existence proof guarantees the finite search succeeds. -/
theorem hash_found :
    let p := plan W g hg
    ∃ M : p.Code p.packing,
      QGapHash.certificate p.u (γ p.x) M < (p.v p.packing)^2 := by
  intro p
  obtain ⟨M,h⟩ := p.fixed_code (le_refl p.packing)
  exact ⟨M,(p.search_test M).mp h⟩

theorem conversion (M : (plan W g hg).Code (plan W g hg).packing)
    (hm : QGapHash.certificate (plan W g hg).u (γ (plan W g hg).x) M <
      ((plan W g hg).v (plan W g hg).packing)^2) :
    let t := convert W test μ g hg M
    t.gap (PerfectCase W test μ) (NegativeCase W test μ g) ∧
    ∀ b : t.channel.B, (t.channel.round b).rational ∧
      ∀ q : ℚ, |(q:ℝ) - (t.channel.round b).value| ≤ 1 →
        (PerfectCase W test μ → t.chooseHigh q = true) ∧
        (NegativeCase W test μ g → t.chooseHigh q = false) := by
  let p := plan W g hg
  let : NeZero p.packing := NeZero.of_pos (Nat.succ_pos _)
  have h := convert_gap W test μ g hg (le_refl p.packing) M ((p.search_test M).mpr hm)
  exact ⟨h,fun b => Trial.robust h b⟩

end Conversion
#print axioms hash_found
#print axioms convert_gap
#print axioms conversion

end QGap
