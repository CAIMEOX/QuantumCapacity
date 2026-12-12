import QGapResampling
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
/-!
# Q12. From a single approximate matching to a single finite action

This file uses QGap.Resampling's finite probability law, conditional Shannon
entropy in bits, and its finite Gibbs inequality. The inputs are the local
alphabet conditions of Q3, the label error estimate (31) and the conditional
entropy estimate (32). All probabilities may refer to one arbitrary finite
joint law. The permutation rule may inspect the record but neither the
sample itself, the root, the requested word nor the requested test.
-/

noncomputable section
namespace QGap.Readback
open QGap.Resampling Finset Real

variable {V G I K J T Ω Z A : Type}

/-- Cost one exactly on failure. -/
def bad (P : Prop) : ℝ := by classical exact if P then 0 else 1

@[simp] lemma bad_true {P : Prop} (h : P) : bad P = 0 := by simp [bad, h]
@[simp] lemma bad_false {P : Prop} (h : ¬P) : bad P = 1 := by simp [bad, h]

lemma bad_nn (P : Prop) : 0 ≤ bad P := by unfold bad; split <;> norm_num
lemma bad_le (P : Prop) : bad P ≤ 1 := by unfold bad; split <;> norm_num
lemma bad_imp {P Q : Prop} (h : Q → P) : bad P ≤ bad Q := by
  by_cases hq : Q
  · rw [bad_true (h hq), bad_true hq]
  · rw [bad_false hq]
    exact bad_le P

lemma bad_and {P Q S : Prop} (h : Q → S → P) : bad P ≤ bad Q + bad S := by
  by_cases hq : Q
  · rw [bad_true hq, zero_add]
    exact bad_imp (h hq)
  · rw [bad_false hq]
    exact (bad_le P).trans (le_add_of_nonneg_right (bad_nn S))

/-! ## Q2 and Q3. Rightmost letter first, and the two entire tables. -/

/-- True is the generator, false its inverse. -/
abbrev Word (G : Type) := List (G × Bool)
abbrev Action (V G : Type) := G → Equiv.Perm V

def step (π : Action V G) (a : G × Bool) : Equiv.Perm V :=
  if a.2 then π a.1 else (π a.1).symm

def walk (π : Action V G) : Word G → Equiv.Perm V
  | [] => Equiv.refl _
  | a :: w => (walk π w).trans (step π a)

lemma walk_last (π : Action V G) (w : Word G) (a : G × Bool) (v : V) :
    walk π (w ++ [a]) v = walk π w (step π a v) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append, walk, Equiv.trans_apply, ih]

def Used (W : I → Word G) (w : Word G) : Prop := ∃ i t, W i = w ++ t

lemma used_prev {W : I → Word G} {w : Word G} {a : G × Bool}
    (h : Used W (w ++ [a])) : Used W w := by
  obtain ⟨i, t, ht⟩ := h
  exact ⟨i, [a] ++ t, ht.trans (List.append_assoc ..)⟩

/-- One slot per prefix transition for this generator in the finite test.
Colors outside the tested prefixes never enter a table. -/
structure Slot (W : I → Word G) (g : G) where
  prev : Word G
  pos : Bool
  active : Used W (prev ++ [(g,pos)])

abbrev Table (W : I → Word G) (A : Type) := Σ g, Slot W g → A

def leftTable (W : I → Word G) (C : Word G → V → A) (i : V × G) : Table W A :=
  ⟨i.2, fun s => if s.pos then C (s.prev ++ [(i.2, s.pos)]) i.1 else C s.prev i.1⟩

def rightTable (W : I → Word G) (C : Word G → V → A) (i : V × G) : Table W A :=
  ⟨i.2, fun s => if s.pos then C s.prev i.1 else C (s.prev ++ [(i.2, s.pos)]) i.1⟩

/-- Disjoint numerical representative sets of Q3 imply this implication.
Representatives need not be drawn from the honest distribution. -/
def Decodes (W : I → Word G) (C : Word G → V → A) (X Y : V × G → ℚ) : Prop :=
  ∀ i j, X i = Y j → leftTable W C i = rightTable W C j

/-! ## Remove cross-type matches and complete just once. -/

lemma extend_type [Finite V] (p : Equiv.Perm (V × G)) (g : G) :
    ∃ σ : Equiv.Perm V, ∀ v, (p (v,g)).2 = g → σ v = (p (v,g)).1 := by
  let S := {v : V // (p (v,g)).2 = g}
  let f : S → V := fun v => v.val
  let h : S → V := fun v => (p (v.val,g)).1
  have hi : Function.Injective h := by
    intro u v huv
    have hp : p (u.val,g) = p (v.val,g) := Prod.ext huv (u.property.trans v.property.symm)
    exact Subtype.ext (congrArg Prod.fst (p.injective hp))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f h Subtype.val_injective hi
  exact ⟨σ, fun v hv => hσ ⟨v,hv⟩⟩

/-- The extension is a function of the original permutation alone. -/
def complete [Finite V] (p : Equiv.Perm (V × G)) : Action V G :=
  fun g => Classical.choose (extend_type p g)

lemma complete_keeps [Finite V] (p : Equiv.Perm (V × G)) (v : V) (g : G)
    (h : (p (v,g)).2 = g) : p (v,g) = (complete p g v,g) :=
  Prod.ext ((Classical.choose_spec (extend_type p g)) v h).symm h

lemma match_preserved [Finite V] {W : I → Word G} {C : Word G → V → A} {X Y : V × G → ℚ}
    (hd : Decodes W C X Y) (p : Equiv.Perm (V × G)) (v : V) (g : G)
    (h : X (v,g) = Y (p (v,g))) :
    leftTable W C (v,g) = rightTable W C (complete p g v,g) := by
  have he := hd _ _ h
  have ht : g = (p (v,g)).2 := congrArg Sigma.fst he
  rwa [complete_keeps p v g ht.symm] at he

/-- A positive step reads the X table at the current root. A negative
step reads it at the unique inverse image of the current root. -/
def source (π : Action V G) (a : G × Bool) : Equiv.Perm V :=
  if a.2 then Equiv.refl _ else (π a.1).symm

lemma read_last [Finite V] {W : I → Word G} {C : Word G → V → A} {X Y : V × G → ℚ}
    (hd : Decodes W C X Y) (p : Equiv.Perm (V × G)) (v : V)
    (w : Word G) (a : G × Bool) (ha : Used W (w ++ [a]))
    (h : X (source (complete p) a v, a.1) = Y (p (source (complete p) a v, a.1))) :
    C (w ++ [a]) v = C w (step (complete p) a v) := by
  have he := match_preserved hd p _ _ h
  have ht := congrFun (eq_of_heq (Sigma.mk.inj he).2) ⟨w, a.2, ha⟩
  rcases a with ⟨g, b⟩
  cases b
  · simpa [source, step] using ht.symm
  · simpa [source, step] using ht

def mismatches [Fintype V] [Fintype G] (p : Equiv.Perm (V × G))
    (X Y : V × G → ℚ) : ℝ := ∑ i, bad (X i = Y (p i))

lemma step_cost [Fintype V] [Fintype G] (p : Equiv.Perm (V × G))
    (X Y : V × G → ℚ) (a : G × Bool) :
    (∑ v, bad (X (source (complete p) a v, a.1) = Y (p (source (complete p) a v, a.1)))) ≤
      mismatches p X Y := by
  let f (v : V) (g : G) := bad (X (v,g) = Y (p (v,g)))
  rw [Equiv.sum_comp (source (complete p) a) (fun v => f v a.1),
    mismatches, Fintype.sum_prod_type]
  exact sum_le_sum fun v _ => single_le_sum (f := f v) (fun _ _ => bad_nn _) (mem_univ a.1)

/-- Every suffix transports the uniform root by a permutation. No
independence of the successive label errors is needed. -/
lemma path_cost [Fintype V] [Fintype G] {W : I → Word G} {C : Word G → V → A}
    {X Y : V × G → ℚ} (hd : Decodes W C X Y) (p : Equiv.Perm (V × G))
    (w : Word G) (hw : Used W w) :
    (∑ v, bad (C w v = C [] (walk (complete p) w v))) ≤
      w.length * mismatches p X Y := by
  induction w using List.reverseRecOn with
  | nil => simp [walk, bad]
  | append_singleton w a ih =>
    specialize ih (used_prev hw)
    let f (v : V) := bad (C w v = C [] (walk (complete p) w v))
    let g (v : V) := bad (X (source (complete p) a v,a.1) =
      Y (p (source (complete p) a v,a.1)))
    have one (v : V) : bad (C (w ++ [a]) v = C [] (walk (complete p) (w ++ [a]) v))
        ≤ g v + f (step (complete p) a v) := by
      rw [walk_last]
      exact bad_and fun h₁ h₂ => (read_last hd p v w a hw h₁).trans h₂
    apply (sum_le_sum (s := univ) (fun v _ => one v)).trans
    rw [sum_add_distrib, Equiv.sum_comp _ f]
    have bound : ∑ v, g v ≤ mismatches p X Y := step_cost p X Y a
    have bound' : ∑ v, f v ≤ w.length * mismatches p X Y := ih
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith only [bound, bound']


/-! ## Which local answers can disagree with actual fixed points? -/

/-- A loop always has cost zero. Only distinct endpoints that share a
root identifier incur collision cost. -/
def clear (σ : Equiv.Perm V) (k : V → K) (v : V) : Prop :=
  k v = k (σ v) → σ v = v

def collisions [Fintype V] (σ : Equiv.Perm V) (k : V → K) : ℝ :=
  ∑ v, bad (clear σ k v)

def bit (P : Prop) : Bool := by classical exact decide P

def reported (W : I → Word G) (C : Word G → V → K × J) (v : V) (i : I) : Bool :=
  bit (C (W i) v = C [] v)

def actual (W : I → Word G) (π : Action V G) (v : V) (i : I) : Bool :=
  bit (walk π (W i) v = v)

def roots (C : Word G → V → K × J) (v : V) : K := (C [] v).1

lemma read_answer {W : I → Word G} {C : Word G → V → K × J} {π : Action V G}
    {v : V} {i : I} (hread : C (W i) v = C [] (walk π (W i) v))
    (hclear : clear (walk π (W i)) (roots C) v) :
    reported W C v i = actual W π v i := by
  apply congrArg bit
  apply propext
  constructor
  · intro h
    exact hclear (congrArg Prod.fst (h.symm.trans hread))
  · intro h
    rwa [h] at hread

lemma charge_union [Fintype I] {P : Prop} {Q : I → Prop} (h : (∀ i, Q i) → P) :
    bad P ≤ ∑ i, bad (Q i) := by
  by_cases hq : ∀ i, Q i
  · rw [bad_true (h hq)]
    exact sum_nonneg fun _ _ => bad_nn _
  obtain ⟨i,hi⟩ := not_forall.mp hq
  apply le_trans _ (single_le_sum (f := fun i => bad (Q i))
    (fun _ _ => bad_nn _) (mem_univ i))
  rw [bad_false hi]
  exact bad_le P

def totalLength [Fintype I] (W : I → Word G) : ℕ := ∑ i, (W i).length

/-- Weighted challenge rejection probability, with a single uniform root
shared by every query in the selected Boolean function. -/
def rejection [Fintype T] [Fintype V] (W : I → Word G)
    (test : T → (I → Bool) → Prop) (μ : Law T) (π : Action V G) : ℝ :=
  E μ (fun t => ∑ v, bad (test t (actual W π v))) / Fintype.card V

lemma E_mono_support [Fintype Ω] (P : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < P.mass x → f x ≤ g x) : E P f ≤ E P g := by
  apply sum_le_sum
  intro x _
  rcases (P.nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x h0) h0.le

lemma test_cost [Fintype V] [Fintype G] [Fintype I] {W : I → Word G}
    {C : Word G → V → K × J} {X Y : V × G → ℚ}
    (hd : Decodes W C X Y) (p : Equiv.Perm (V × G))
    (f : (I → Bool) → Prop) (hpass : ∀ v, f (reported W C v)) :
    (∑ v, bad (f (actual W (complete p) v))) ≤
      totalLength W * mismatches p X Y +
      ∑ i, collisions (walk (complete p) (W i)) (roots C) := by
  let cost (v : V) (i : I) :=
    bad (C (W i) v = C [] (walk (complete p) (W i) v)) +
    bad (clear (walk (complete p) (W i)) (roots C) v)
  have one (v : V) : bad (f (actual W (complete p) v)) ≤ ∑ i, cost v i := by
    have truth : (∀ i, reported W C v i = actual W (complete p) v i) →
        f (actual W (complete p) v) := fun h => (funext h) ▸ hpass v
    apply (charge_union truth).trans
    apply sum_le_sum
    intro i _
    exact bad_and (fun hx hy => read_answer hx hy)
  apply (sum_le_sum (s := univ) (fun v _ => one v)).trans
  rw [sum_comm]
  simp only [cost, sum_add_distrib, totalLength, Nat.cast_sum, sum_mul, collisions]
  apply add_le_add _ le_rfl
  exact sum_le_sum fun i _ => path_cost hd p (W i) ⟨i, [], (List.append_nil _).symm⟩

lemma rejection_cost [Fintype V] [Nonempty V] [Fintype G] [Fintype I] [Fintype T]
    {W : I → Word G} {C : Word G → V → K × J} {X Y : V × G → ℚ}
    (hd : Decodes W C X Y) (p : Equiv.Perm (V × G))
    (test : T → (I → Bool) → Prop) (μ : Law T)
    (hpass : ∀ t, 0 < μ.mass t → ∀ v, test t (reported W C v)) :
    Fintype.card V * rejection W test μ (complete p) ≤
      totalLength W * mismatches p X Y +
      ∑ i, collisions (walk (complete p) (W i)) (roots C) := by
  have hv : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [rejection, mul_div_cancel₀ _ hv.ne']
  apply le_trans _ (E_const μ _).le
  exact E_mono_support μ fun t ht => test_cost hd p (test t) (hpass t ht)


/-! ## Entropy controls adaptive nonloop collisions

Use two probability codes, with opposite vertex orders. In each code an
earlier neighbor can be used to predict the current identifier. Every
nonloop is available in precisely one of the two orders. This proves the
same constant as charging endpoint deficits and applying Pinsker to pairs.
-/

/-- Binary Pinsker in nats, on the open range needed in the proof. -/
lemma binary_pinsker {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1) :
    2 * (p-q)^2 ≤ p * (log p - log q) + (1-p) * (log (1-p) - log (1-q)) := by
  let f (x : ℝ) :=
    p * (log p - log x) + (1-p) * (log (1-p) - log (1-x)) - 2 * (p-x)^2
  let d (x : ℝ) := p * (-(1/x)) + (1-p) * (-(-1 / (1-x))) -
    2 * ((↑(2 : ℕ) : ℝ) * (p-x)^(2-1 : ℕ) * (-1))
  have df (x : ℝ) (hx : x ∈ Set.Icc q p) : HasDerivAt f (d x) x := by
    have h0 : 0 < x := hq.trans_le hx.1
    have h1 : 0 < 1-x := sub_pos.mpr (hx.2.trans_lt hp)
    have idd := hasDerivAt_id' x
    have hleft := ((idd.log h0.ne').const_sub (log p)).const_mul p
    have hright := (((idd.const_sub 1).log h1.ne').const_sub (log (1-p))).const_mul (1-p)
    exact (hleft.add hright).sub (((idd.const_sub p).pow 2).const_mul 2)
  have hanti : AntitoneOn f (Set.Icc q p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc q p)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hi
    have hx : x ∈ Set.Icc q p := interior_subset hi
    have h0 : 0 < x := hq.trans_le hx.1
    have h1 : 0 < 1-x := sub_pos.mpr (hx.2.trans_lt hp)
    have eq : d x = (x-p) * (2*x-1)^2 / (x * (1-x)) := by
      norm_num [d]
      field_simp
      ring
    rw [(df x hx).deriv, eq]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) (sq_nonneg _))
      (mul_pos h0 h1).le
  have key := hanti (show q ∈ Set.Icc q p from ⟨le_rfl, hqp⟩)
    (show p ∈ Set.Icc q p from ⟨hqp, le_rfl⟩) hqp
  simpa [f, sub_nonneg] using key

/-- An inequality for all interior tilts gives the desired collision bound
even when the observed collision probability itself is zero or one. -/
lemma collision_of_scores {q η c : ℝ}
    (hq : 0 < q) (hη : 0 ≤ η) (hc : c ≤ 1)
    (hscore : ∀ p, q < p → p < 1 →
      c * (log p - log q) + (1-c) * (log (1-p) - log (1-q)) ≤ 2 * log 2 * η) :
    c ≤ q + √(log 2 * η) := by
  by_contra! h
  obtain ⟨p, h₁, h₂⟩ := exists_between h
  have hqp : q < p := lt_of_le_of_lt (le_add_of_nonneg_right (sqrt_nonneg _)) h₁
  have hpu : p < 1 := h₂.trans_le hc
  have ha := log_le_log hq hqp.le
  have hb := log_le_log (sub_pos.mpr hpu) (sub_le_sub_left hqp.le 1)
  have hs : log 2 * η < (p-q)^2 := (sqrt_lt (mul_nonneg ln2.le hη)
    (sub_nonneg.mpr hqp.le)).mp (by linarith only [h₁])
  have hm := mul_nonneg (sub_nonneg.mpr h₂.le)
    (sub_nonneg.mpr ((sub_nonpos.mpr hb).trans (sub_nonneg.mpr ha)))
  linarith only [binary_pinsker hq hqp.le hpu, hscore p hqp hpu, hs, hm]


section Encoding
variable [Fintype K] [DecidableEq K] [Nontrivial K]

/-- Collision probability for independent uniform identifiers. -/
def chance (K : Type) [Fintype K] : ℝ := 1 / Fintype.card K

lemma chance_pos (K : Type) [Fintype K] [Nontrivial K] : 0 < chance K := by
  exact div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)

lemma chance_lt (K : Type) [Fintype K] [Nontrivial K] : chance K < 1 := by
  have hc : (1 : ℝ) < Fintype.card K := by exact_mod_cast (Fintype.one_lt_card (α := K))
  exact (div_lt_one (zero_lt_one.trans hc)).mpr hc

/-- Assign probability p to the distinguished symbol, spreading the
remaining mass uniformly on all other symbols. -/
def tilted (p : ℝ) (a x : K) : ℝ :=
  if x = a then p else (1-p) * chance K / (1 - chance K)

lemma tilted_pos {p : ℝ} (hp : chance K < p) (hp' : p < 1) (a x : K) :
    0 < tilted p a x := by
  unfold tilted
  split
  · exact (chance_pos K).trans hp
  · exact div_pos (mul_pos (sub_pos.mpr hp') (chance_pos K)) (sub_pos.mpr (chance_lt K))

lemma tilted_sum (p : ℝ) (a : K) : ∑ x, tilted p a x = 1 := by
  let r := (1-p) * chance K / (1-chance K)
  have h (x : K) : tilted p a x = (if x = a then p-r else 0) + r := by
    by_cases hh : x = a <;> simp [tilted, hh, r]
  simp only [h, sum_add_distrib, Fintype.sum_ite_eq', sum_const, card_univ, nsmul_eq_mul]
  have cq : (Fintype.card K : ℝ) * chance K = 1 := by
    rw [chance, mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
  have hn := (sub_pos.mpr (chance_lt K)).ne'
  unfold r
  field_simp
  linarith only [cq, congrArg (fun t : ℝ => p*t) cq]

/-- When the destination comes first, place its label at the distinguished
symbol using a transposition. All other coordinates are left unchanged. -/
def residualId (a : K) (r : V → V → Prop) [DecidableRel r]
    (σ : Equiv.Perm V) (x : V → K) (i : V) : K :=
  if r (σ i) i then Equiv.swap (x (σ i)) a (x i) else x i

omit [Fintype K] [Nontrivial K] in
lemma residual_inj (a : K) (r : V → V → Prop) [DecidableRel r]
    (hr : WellFounded r) (σ : Equiv.Perm V) : Function.Injective (residualId a r σ) := by
  intro x y h
  funext i
  induction i using hr.induction with
  | h i ih =>
    have e := congrFun h i
    by_cases hi : r (σ i) i
    · simp only [residualId, ite_eq_left hi, ih _ hi] at e
      exact (Equiv.swap _ _).injective e
    · simpa only [residualId, ite_eq_right hi] using e

def kernel (p : ℝ) (a : K) (r : V → V → Prop) [DecidableRel r]
    (σ : Equiv.Perm V) (i : V) (x : K) : ℝ :=
  if r (σ i) i then tilted p a x else chance K

lemma kernel_pos {p : ℝ} (hp : chance K < p) (hp' : p < 1) (a : K)
    (r : V → V → Prop) [DecidableRel r] (σ : Equiv.Perm V) (i : V) (x : K) :
    0 < kernel p a r σ i x := by
  unfold kernel
  split
  · exact tilted_pos hp hp' _ _
  · exact chance_pos _

lemma kernel_sum (p : ℝ) (a : K) (r : V → V → Prop) [DecidableRel r]
    (σ : Equiv.Perm V) (i : V) : ∑ x, kernel p a r σ i x = 1 := by
  by_cases hi : r (σ i) i
  · simp only [kernel, ite_eq_left hi, tilted_sum]
  · simp only [kernel, ite_eq_right hi, sum_const, card_univ, nsmul_eq_mul, chance]
    exact mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'

def letterMass (p : ℝ) (a : K) (r : V → V → Prop) [DecidableRel r]
    (σ : Equiv.Perm V) (x : V → K) (i : V) : ℝ :=
  kernel p a r σ i (residualId a r σ x i)

lemma letterMass_pos {p : ℝ} (hp : chance K < p) (hp' : p < 1) (a : K)
    (r : V → V → Prop) [DecidableRel r] (σ : Equiv.Perm V) (x : V → K) (i : V) :
    0 < letterMass p a r σ x i := kernel_pos hp hp' a r σ i _

variable [Fintype V] [DecidableEq V]

lemma code_sum (p : ℝ) (a : K) (r : V → V → Prop) [DecidableRel r]
    (hr : WellFounded r) (σ : Equiv.Perm V) :
    (∑ x, ∏ i, letterMass p a r σ x i) = 1 := by
  have hi := residual_inj a r hr σ
  let e := Equiv.ofBijective (residualId a r σ) ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  calc
    _ = ∑ x : V → K, ∏ i, kernel p a r σ i (x i) :=
      Equiv.sum_comp e (fun x => ∏ i, kernel p a r σ i (x i))
    _ = ∏ i, ∑ b, kernel p a r σ i b :=
      (Fintype.prod_sum (κ := fun _ : V => K) (kernel p a r σ)).symm
    _ = 1 := by simp only [kernel_sum, prod_const_one]

lemma code_entropy [Fintype Ω] [Fintype Z] [DecidableEq Z] (P : Law Ω)
    (z : Ω → Z) (k : Ω → V → K) (σ : Z → Equiv.Perm V)
    {p : ℝ} (hp : chance K < p) (hp' : p < 1) (a : K)
    (r : V → V → Prop) [DecidableRel r] (hr : WellFounded r) :
    E P (fun w => ∑ i, log (letterMass p a r (σ (z w)) (k w) i)) ≤
      -(log 2 * condH P z k) := by
  have hlog := log_score P z k (fun s x => ∏ i, letterMass p a r (σ s) x i)
    (fun _ _ => prod_pos fun i _ => letterMass_pos hp hp' ..)
    (fun s => code_sum p a r hr (σ s))
  apply le_trans _ hlog
  apply le_of_eq
  apply E_congr
  intro w
  exact (log_prod fun i _ => (letterMass_pos hp hp' ..).ne').symm


omit [Fintype V] [DecidableEq V] in
lemma low_mass {p : ℝ} (hp' : p < 1) (a x y : K) (h : x ≠ y) :
    log (tilted p a (Equiv.swap y a x)) =
    log (chance K) + (log (1-p) - log (1-chance K)) := by
  have hs : Equiv.swap y a x ≠ a := by
    intro he
    exact h ((Equiv.swap y a).injective (he.trans (Equiv.swap_apply_left y a).symm))
  have hq := chance_pos K
  have hp0 := sub_pos.mpr hp'
  rw [tilted, ite_eq_right hs, log_div (mul_pos hp0 hq).ne'
    (sub_pos.mpr (chance_lt K)).ne', log_mul hp0.ne' hq.ne']
  ring

omit [Fintype V] [DecidableEq V] [Nontrivial K] in
lemma high_mass (p : ℝ) (a y : K) :
    log (tilted p a (Equiv.swap y a y)) = log p := by simp [tilted]

omit [DecidableEq V] in
/-- Each nonloop uses the destination in exactly one of the orders.
On loops the unused log-likelihood correction is nonpositive. -/
lemma two_letters {p : ℝ} (hp : chance K < p) (hp' : p < 1) (a : K)
    (σ : Equiv.Perm V) (x : V → K) (i : V) :
    let f := Fintype.equivFin V
    let q := chance K
    (log p - log q) * bad (clear σ x i) +
        (log (1-p) - log (1-q)) * (1 - bad (clear σ x i)) + 2 * log q ≤
      log (letterMass p a (fun v w => f v < f w) σ x i) +
      log (letterMass p a (fun v w => f v > f w) σ x i) := by
  let f := Fintype.equivFin V
  change _ ≤ log (letterMass p a (fun v w => f v < f w) σ x i) +
      log (letterMass p a (fun v w => f v > f w) σ x i)
  rcases lt_trichotomy (f (σ i)) (f i) with h | h | h
  · have hn : σ i ≠ i := fun he => h.ne (congrArg f he)
    simp only [letterMass, kernel, residualId, gt_iff_lt, h, h.not_gt, ↓reduceIte]
    by_cases hx : x i = x (σ i)
    · rw [bad_false (show ¬clear σ x i from fun e => hn (e hx)), hx, high_mass]
      linarith
    · rw [bad_true (show clear σ x i from fun e => (hx e).elim), low_mass hp' _ _ _ hx]
      linarith
  · have he : σ i = i := f.injective h
    have hcl : clear σ x i := fun _ => he
    simp only [letterMass, kernel, gt_iff_lt, h, lt_self_iff_false,
      ↓reduceIte, bad_true hcl]
    have hu := log_le_log (sub_pos.mpr hp') (sub_le_sub_left hp.le 1)
    linarith only [hu]
  · have hn : σ i ≠ i := fun he => h.ne' (congrArg f he)
    simp only [letterMass, kernel, residualId, gt_iff_lt, h, h.not_gt, ↓reduceIte]
    by_cases hx : x i = x (σ i)
    · rw [bad_false (show ¬clear σ x i from fun e => hn (e hx)), hx, high_mass]
      linarith
    · rw [bad_true (show clear σ x i from fun e => (hx e).elim), low_mass hp' _ _ _ hx]
      linarith

lemma score_bound [Fintype Ω] [Fintype Z] [DecidableEq Z] (P : Law Ω)
    (z : Ω → Z) (k : Ω → V → K) (σ : Z → Equiv.Perm V)
    {p : ℝ} (hp : chance K < p) (hp' : p < 1) :
    let q := chance K
    let m : ℝ := Fintype.card V
    let c := E P (fun w => collisions (σ (z w)) (k w))
    (log p - log q) * c + (log (1-p) - log (1-q)) * (m-c) + m * (2 * log q)
      ≤ -2 * log 2 * condH P z k := by
  let a : K := Classical.arbitrary K
  let f := Fintype.equivFin V
  have hlt := code_entropy P z k σ hp hp' a (fun v w => f v < f w) (InvImage.wf f wellFounded_lt)
  have hgt := code_entropy P z k σ hp hp' a (fun v w => f v > f w) (InvImage.wf f wellFounded_gt)
  have one (w : Ω) := sum_le_sum (s := univ) fun i _ =>
    two_letters hp hp' a (σ (z w)) (k w) i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at one
  have avg := E_mono P one
  rw [E_add, E_add, E_mul, E_mul, E_sub, E_const, E_const, E_add] at avg
  unfold collisions
  dsimp only
  linarith only [avg, hlt, hgt]


/-- The record can determine any endpoint permutation. In particular,
it may select a whole action and then evaluate any one fixed word. -/
theorem collisions_entropy [Nonempty V] [Fintype Ω] [Fintype Z] [DecidableEq Z]
    (P : Law Ω) (z : Ω → Z) (k : Ω → V → K) (σ : Z → Equiv.Perm V)
    {η : ℝ} (hη : 0 ≤ η)
    (hH : Fintype.card V * (log (Fintype.card K) / log 2 - η) ≤ condH P z k) :
    E P (fun w => collisions (σ (z w)) (k w)) ≤
      Fintype.card V * (chance K + √(log 2 * η)) := by
  let m : ℝ := Fintype.card V
  let n := E P (fun w => collisions (σ (z w)) (k w))
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn : n ≤ m := by
    apply le_trans _ (E_const P m).le
    apply E_mono
    intro w
    unfold collisions
    apply (sum_le_sum (s := univ) (fun i _ => bad_le (clear (σ (z w)) (k w) i))).trans
    simp [m]
  have hdef : m * (-log (chance K) - log 2 * η) ≤ log 2 * condH P z k := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hH ln2.le)
    rw [chance, one_div, log_inv, neg_neg, mul_left_comm (log 2), mul_sub (log 2),
      mul_div_cancel₀ _ ln2.ne']
  apply (div_le_iff₀' hm).mp
  have hc : n / m ≤ 1 := (div_le_one hm).mpr hn
  apply collision_of_scores (chance_pos K) hη hc
  intro p hp hp'
  have hcode : (log p - log (chance K)) * n +
      (log (1-p) - log (1-chance K)) * (m-n) + m * (2 * log (chance K)) ≤
      -2 * log 2 * condH P z k := score_bound P z k σ hp hp'
  apply le_of_mul_le_mul_left _ hm
  change m * (n / m * _ + (1 - n / m) * _) ≤ _
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hm.ne', ← mul_assoc m, mul_sub m,
    mul_one, mul_div_cancel₀ _ hm.ne']
  linarith only [hcode, hdef]

end Encoding


/-! ## Q12, inequality (33) -/

lemma exists_sample [Fintype Ω] (P : Law Ω) {f : Ω → ℝ} {t : ℝ} (h : E P f ≤ t) :
    ∃ w, 0 < P.mass w ∧ f w ≤ t := by
  obtain ⟨w, hw, he⟩ := exists_ne_zero_of_sum_ne_zero
    (P.total.trans_ne one_ne_zero)
  have hw' := lt_of_le_of_ne (P.nonneg w) (Ne.symm he)
  by_contra! hbad
  have hlt : E P (fun _ => t) < E P f := by
    apply sum_lt_sum
    · intro i _
      rcases (P.nonneg i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, zero_mul]
      · exact (mul_lt_mul_of_pos_left (hbad i hi) hi).le
    · exact ⟨w, hw, mul_lt_mul_of_pos_left (hbad w hw') hw'⟩
  rw [E_const] at hlt
  exact hlt.not_ge h

section Readback
variable [Fintype Ω] [Fintype Z] [DecidableEq Z] [Fintype V] [Nonempty V]
  [DecidableEq V] [Fintype G] [Fintype T] [Fintype I]
  [Fintype K] [DecidableEq K] [Nontrivial K]

/-- The inequality holds even before choosing a single support point.
Both the distribution of raw inputs and the dependence of the matching
rule on the entire record are arbitrary. -/
theorem average_rejection (P : Law Ω) (z : Ω → Z) (p : Z → Equiv.Perm (V × G))
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (C : Ω → Word G → V → K × J) (X Y : Ω → V × G → ℚ)
    (hd : ∀ w, 0 < P.mass w → Decodes W (C w) (X w) (Y w))
    (hpass : ∀ w, 0 < P.mass w → ∀ t, 0 < μ.mass t → ∀ v, test t (reported W (C w) v))
    {e η : ℝ} (hη : 0 ≤ η)
    (htag : E P (fun w => mismatches (p (z w)) (X w) (Y w)) ≤
      Fintype.card (V × G) * e)
    (hH : Fintype.card V * (log (Fintype.card K) / log 2 - η) ≤
      condH P z (fun w => roots (C w))) :
    E P (fun w => rejection W test μ (complete (p (z w)))) ≤
      Fintype.card G * totalLength W * e +
      Fintype.card I * (chance K + √(log 2 * η)) := by
  let cost (i : I) (w : Ω) := collisions (walk (complete (p (z w))) (W i)) (roots (C w))
  have hc (i : I) : E P (cost i) ≤ Fintype.card V * (chance K + √(log 2 * η)) :=
    collisions_entropy P z (fun w => roots (C w)) (fun s => walk (complete (p s)) (W i)) hη hH
  have sumC := sum_le_sum (s := univ) fun i _ => hc i
  rw [sum_const, card_univ, nsmul_eq_mul] at sumC
  have hv : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hv
  have rb := E_mono_support P (fun w hw => rejection_cost (hd w hw)
    (p (z w)) test μ (hpass w hw))
  rw [E_mul, E_add, E_mul, E_sum P cost] at rb
  rw [Fintype.card_prod, Nat.cast_mul] at htag
  have hb := mul_le_mul_of_nonneg_left htag
    (show (0 : ℝ) ≤ totalLength W from Nat.cast_nonneg _)
  linarith only [rb, sumC, hb]

/-- General finite alphabet version of (33). One permutation per generator
is selected *before* the challenge and uniform root. It is the fixed
typewise completion of a matching at a positive-probability observation. -/
theorem q12 (P : Law Ω) (z : Ω → Z) (p : Z → Equiv.Perm (V × G))
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    (C : Ω → Word G → V → K × J) (X Y : Ω → V × G → ℚ)
    (hd : ∀ w, 0 < P.mass w → Decodes W (C w) (X w) (Y w))
    (hpass : ∀ w, 0 < P.mass w → ∀ t, 0 < μ.mass t → ∀ v, test t (reported W (C w) v))
    {e η : ℝ} (hη : 0 ≤ η)
    (htag : E P (fun w => mismatches (p (z w)) (X w) (Y w)) ≤
      Fintype.card (V × G) * e)
    (hH : Fintype.card V * (log (Fintype.card K) / log 2 - η) ≤
      condH P z (fun w => roots (C w))) :
    ∃ π : Action V G, (∃ w, 0 < P.mass w ∧ π = complete (p (z w))) ∧
      rejection W test μ π ≤ Fintype.card G * totalLength W * e +
        Fintype.card I * (1 / Fintype.card K + √(log 2 * η)) := by
  obtain ⟨w, hw, hr⟩ := exists_sample P
    (average_rejection P z p W test μ C X Y hd hpass hη htag hH)
  exact ⟨complete (p (z w)), ⟨w, hw, rfl⟩, hr⟩

end Readback

#print axioms QGap.Readback.q12


/-! ## Q12, inequality (32)

A side record consists of the flags, an independent tuple of masks, and a
mask-dependent finite readout. For each mask the record may be an arbitrary
deterministic function of the flags and the readout. Posterior probabilities
give a subprobability code, so that zero-probability observations require no
special convention beyond the definitions of division and log in Lean.
-/

section Entropy
variable [Fintype Ω] [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

omit [Fintype Z] [Fintype A] in
lemma joint_pos_iff (P : Law Ω) (z : Ω → Z) (x : Ω → A) (v : Z) (a : A) :
    0 < joint P z x v a ↔ ∃ w, 0 < P.mass w ∧ z w = v ∧ x w = a := by
  let t (w : Ω) := P.mass w * (if z w = v then (if x w = a then 1 else 0) else 0)
  have ht (w : Ω) : 0 ≤ t w := by
    unfold t
    apply mul_nonneg (P.nonneg w)
    split_ifs <;> norm_num
  change 0 < ∑ w, t w ↔ _
  constructor
  · intro h
    obtain ⟨w, _, hw⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    have hp := lt_of_le_of_ne (ht w) (Ne.symm hw)
    unfold t at hp
    split_ifs at hp with hv ha
    · exact ⟨w, by simpa only [mul_one] using hp, hv, ha⟩
    · simp at hp
    · simp at hp
  · rintro ⟨w,hw,hv,ha⟩
    apply lt_of_lt_of_le _ (single_le_sum (f := t) (fun w _ => ht w) (mem_univ w))
    simpa [t, hv, ha] using hw

omit [Fintype Z] in
lemma joint_le_marginal (P : Law Ω) (z : Ω → Z) (x : Ω → A) (v : Z) (a : A) :
    joint P z x v a ≤ marginal P z x v :=
  single_le_sum (f := joint P z x v) (fun b _ => joint_nonneg P z x v b) (mem_univ a)

def posterior (P : Law Ω) (z : Ω → Z) (x : Ω → A) (v : Z) (a : A) :=
  joint P z x v a / marginal P z x v

omit [Fintype Z] in
lemma posterior_nn (P : Law Ω) (z : Ω → Z) (x : Ω → A) (v : Z) (a : A) :
    0 ≤ posterior P z x v a :=
  div_nonneg (joint_nonneg ..) (sum_nonneg fun _ _ => joint_nonneg ..)

omit [Fintype Z] in
lemma posterior_pos (P : Law Ω) (z : Ω → Z) (x : Ω → A) (w : Ω) (hw : 0 < P.mass w) :
    0 < posterior P z x (z w) (x w) := by
  have h := (joint_pos_iff P z x (z w) (x w)).mpr ⟨w,hw,rfl,rfl⟩
  exact div_pos h (h.trans_le (joint_le_marginal ..))

omit [Fintype Z] in
lemma posterior_sum (P : Law Ω) (z : Ω → Z) (x : Ω → A) (v : Z) :
    (∑ a, posterior P z x v a) ≤ 1 := by
  simp only [posterior, div_eq_mul_inv, ← sum_mul]
  change marginal P z x v * (marginal P z x v)⁻¹ ≤ 1
  by_cases h : marginal P z x v = 0
  · simp [h]
  rw [mul_inv_cancel₀ h]

lemma entropy_log (P : Law Ω) (z : Ω → Z) (x : Ω → A) :
    E P (fun w => log (posterior P z x (z w) (x w))) = -(log 2 * condH P z x) := by
  rw [E_joint P z x (fun v a => log (posterior P z x v a)), condH,
    mul_div_cancel₀ _ ln2.ne', neg_neg]
  rfl

/-- Gibbs inequality for subprobability codes, requiring positive mass
only for the pairs that occur. -/
lemma subprob_score (P : Law Ω) (z : Ω → Z) (x : Ω → A) (q : Z → A → ℝ)
    (hq : ∀ v a, 0 ≤ q v a) (ht : ∀ v, ∑ a, q v a ≤ 1)
    (hp : ∀ w, 0 < P.mass w → 0 < q (z w) (x w)) :
    E P (fun w => log (q (z w) (x w))) ≤ -(log 2 * condH P z x) := by
  rw [condH, mul_div_cancel₀ _ ln2.ne', neg_neg, E_joint P z x (fun v a => log (q v a))]
  apply sum_le_sum
  intro v _
  have hm : 0 ≤ marginal P z x v := sum_nonneg fun _ _ => joint_nonneg ..
  have one (a : A) :
      joint P z x v a * log (q v a) ≤
        joint P z x v a * log (joint P z x v a / marginal P z x v) +
        (marginal P z x v * q v a - joint P z x v a) := by
    have hh := joint_nonneg P z x v a
    rcases hh.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul, zero_add, sub_zero]
      exact mul_nonneg hm (hq v a)
    · apply log_score_one hh (joint_le_marginal ..)
      obtain ⟨w,hw,rfl,rfl⟩ := (joint_pos_iff P z x v a).mp h0
      exact hp w hw
  have hs := sum_le_sum (s := univ) fun a _ => one a
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  have h := mul_le_mul_of_nonneg_left (ht v) hm
  rw [mul_one] at h
  exact hs.trans (add_le_of_nonpos_right (sub_nonpos.mpr h))

end Entropy


section Records
variable {F M : Type} [Fintype Ω] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A]

/-- If z is obtained from the side record f by adding at most len(f)
binary digits, the entropy loss is at most their expected length. The
readout alphabet may depend arbitrarily on f. -/
theorem entropy_readout (P : Law Ω) (f : Ω → F) (z : Ω → Z) (x : Ω → A)
    (D : F → Type) [∀ u, Fintype (D u)] (len : F → ℕ)
    (hcap : ∀ u, Fintype.card (D u) ≤ 2 ^ len u)
    (encode : ∀ u, D u → Z)
    (henc : ∀ w, 0 < P.mass w → ∃ i, encode (f w) i = z w) :
    condH P f x - E P (fun w => (len (f w) : ℝ)) ≤ condH P z x := by
  let b (u : F) := (2 : ℝ) ^ len u
  have hb (u : F) : 0 < b u := by unfold b; positivity
  let q (u : F) (a : A) :=
    (∑ i : D u, posterior P z x (encode u i) a) / b u
  have hq (u : F) (a : A) : 0 ≤ q u a :=
    div_nonneg (sum_nonneg fun _ _ => posterior_nn ..) (hb _).le
  have ht (u : F) : ∑ a, q u a ≤ 1 := by
    simp only [q, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm, ← div_eq_mul_inv, div_le_one (hb u)]
    have h := sum_le_sum (s := univ) fun i _ => posterior_sum P z x (encode u i)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    apply h.trans
    unfold b
    exact_mod_cast hcap u
  have hdom (w : Ω) (hw : 0 < P.mass w) :
      posterior P z x (z w) (x w) / b (f w) ≤ q (f w) (x w) := by
    obtain ⟨i, hi⟩ := henc w hw
    apply div_le_div_of_nonneg_right _ (hb _).le
    rw [← hi]
    exact single_le_sum (f := fun i => posterior P z x (encode (f w) i) (x w))
      (fun _ _ => posterior_nn ..) (mem_univ i)
  have pos (w : Ω) (hw : 0 < P.mass w) :
      0 < posterior P z x (z w) (x w) / b (f w) :=
    div_pos (posterior_pos P z x w hw) (hb _)
  have lower (w : Ω) (hw : 0 < P.mass w) :
      log (posterior P z x (z w) (x w)) - log 2 * (len (f w) : ℝ) ≤
        log (q (f w) (x w)) := by
    have h := log_le_log (pos w hw) (hdom w hw)
    rw [log_div (posterior_pos P z x w hw).ne' (hb _).ne'] at h
    simpa only [b, log_pow, mul_comm] using h
  have h := (E_mono_support P lower).trans (subprob_score P f x q hq ht
    (fun w hw => (pos w hw).trans_le (hdom w hw)))
  rw [E_sub, entropy_log, E_mul] at h
  apply le_of_mul_le_mul_left _ ln2
  linarith only [h]

variable [Fintype M] [DecidableEq M]

/-- Exact independence of the entire mask tuple from (flags, identifiers),
written directly in joint probabilities. The mask law need not be uniform. -/
def IndependentMask (P : Law Ω) (ν : Law M) (f : Ω → F) (m : Ω → M) (x : Ω → A) : Prop :=
  ∀ u v a, joint P (fun w => (f w,m w)) x (u,v) a = ν.mass v * joint P f x u a

lemma entropy_independent_mask (P : Law Ω) (ν : Law M)
    (f : Ω → F) (m : Ω → M) (x : Ω → A) (hi : IndependentMask P ν f m x) :
    condH P (fun w => (f w,m w)) x = condH P f x := by
  let h (u : F) := ∑ a, joint P f x u a * log (joint P f x u a / marginal P f x u)
  have hm (u : F) (v : M) : marginal P (fun w => (f w,m w)) x (u,v) =
      ν.mass v * marginal P f x u := by
    simp only [marginal, hi u v, mul_sum]
  have atom (u : F) (v : M) :
      (∑ a, joint P (fun w => (f w,m w)) x (u,v) a *
        log (joint P (fun w => (f w,m w)) x (u,v) a /
          marginal P (fun w => (f w,m w)) x (u,v))) = ν.mass v * h u := by
    by_cases hv : ν.mass v = 0
    · simp [hi u v, hv]
    · simp only [hi u v, hm, mul_div_mul_left _ _ hv, h, mul_sum, mul_assoc]
  rw [condH, condH, Fintype.sum_prod_type]
  simp only [atom, ← sum_mul, ν.total, one_mul, h]

/-- A concrete form of (32). U, S and T can be recorded jointly, and
the three readout strings may be arbitrarily correlated. There is no
independence assumption about the actual values being read. -/
theorem root_entropy [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (P : Law Ω) (ν : Law M) (f : Ω → F) (m : Ω → M) (z : Ω → Z) (k : Ω → V → K)
    (hi : IndependentMask P ν f m k)
    (U S T : M → ℕ) (D : M → Type) [∀ v, Fintype (D v)]
    (hcap : ∀ v, Fintype.card (D v) ≤ 2 ^ (U v + S v + T v))
    (encode : F → (v : M) → D v → Z)
    (henc : ∀ w, 0 < P.mass w → ∃ i, encode (f w) (m w) i = z w)
    {b d τ h ρ : ℝ}
    (h₀ : Fintype.card V * b - 2 * τ * h * (Fintype.card V * d) ≤ condH P f k)
    (hU : E P (fun w => (U (m w) : ℝ)) ≤ 2 * τ * (Fintype.card V * d))
    (hS : E P (fun w => (S (m w) : ℝ)) ≤ 2 * ρ * (Fintype.card V * d))
    (hT : E P (fun w => (T (m w) : ℝ)) ≤ 2 * ρ * (Fintype.card V * d)) :
    Fintype.card V * (b - d * (2 * τ * h + 2 * τ + 4 * ρ)) ≤ condH P z k := by
  have hr := entropy_readout P (fun w => (f w,m w)) z k (fun u => D u.2)
    (fun u => U u.2 + S u.2 + T u.2) (fun u => hcap u.2)
    (fun u => encode u.1 u.2) henc
  rw [entropy_independent_mask P ν f m k hi] at hr
  simp only [Nat.cast_add] at hr
  rw [E_add, E_add] at hr
  linarith only [hr, h₀, hU, hS, hT]

end Records


/-! ## Concrete masks and k-bit root identifiers -/

section Concrete
variable {F M B : Type}

/-- The three actual readouts, indexed by the retained positions. -/
abbrev Readout (U S T : M → Finset B) (m : M) :=
  (↥(U m) → Bool) × (↥(S m) → Bool) × (↥(T m) → Bool)

abbrev Record (F : Type) (U S T : M → Finset B) :=
  F × (Σ m, Readout U S T m)

def observe (f : Ω → F) (m : Ω → M) (U S T : M → Finset B)
    (x y : Ω → B → Bool) (w : Ω) : Record F U S T :=
  (f w, ⟨m w, fun i => x w i, fun i => x w i, fun i => y w i⟩)

lemma readout_size [DecidableEq B] (U S T : M → Finset B) (m : M) :
    Fintype.card (Readout U S T m) = 2 ^ ((U m).card + (S m).card + (T m).card) := by
  simp only [Readout, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, pow_add, mul_assoc]

variable [Fintype Ω] [Fintype M] [DecidableEq M] [Fintype F] [DecidableEq F]

def IncludedAtMost [DecidableEq B] (P : Law Ω) (m : Ω → M) (U : M → Finset B) (r : ℝ) :=
  ∀ i, E P (fun w => if i ∈ U (m w) then 1 else 0) ≤ r

omit [Fintype M] [DecidableEq M] in
lemma expected_size [Fintype B] [DecidableEq B] {P : Law Ω} {m : Ω → M}
    {U : M → Finset B} {r : ℝ} (h : IncludedAtMost P m U r) :
    E P (fun w => ((U (m w)).card : ℝ)) ≤ r * Fintype.card B := by
  let g (i : B) (w : Ω) : ℝ := if i ∈ U (m w) then 1 else 0
  have he (w : Ω) : ((U (m w)).card : ℝ) = ∑ i, g i w := by
    simp [g]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm] at hs
  rw [E_congr P he, E_sum P g]
  exact hs

variable [Fintype V] [Nonempty V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Fintype T] [Fintype I]

/-- All the way from the root-entropy part of (15) and the label bound
(31) to (33), using the actual masks U, S, T. Here y is the paper's
noisy string V. Only the one-coordinate inclusion bounds are needed in
addition to independence of the masks from the flags and the roots. -/
theorem q12_from_masks (P : Law Ω) (ν : Law M) (f : Ω → F) (m : Ω → M)
    (U S R : M → Finset (V × G)) (x y : Ω → V × G → Bool)
    (p : Record F U S R → Equiv.Perm (V × G))
    (W : I → Word G) (test : T → (I → Bool) → Prop) (μ : Law T)
    {k : ℕ} (hk : 0 < k) (C : Ω → Word G → V → (Fin k → Bool) × J)
    (X Y : Ω → V × G → ℚ)
    (hd : ∀ w, 0 < P.mass w → Decodes W (C w) (X w) (Y w))
    (hpass : ∀ w, 0 < P.mass w → ∀ t, 0 < μ.mass t → ∀ v, test t (reported W (C w) v))
    (hi : IndependentMask P ν f m (fun w => roots (C w)))
    {e τ h ρ : ℝ} (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hU : IncludedAtMost P m U (2*τ)) (hS : IncludedAtMost P m S (2*ρ))
    (hR : IncludedAtMost P m R (2*ρ))
    (h₀ : Fintype.card V * (k : ℝ) - 2 * τ * h * Fintype.card (V × G) ≤
      condH P f (fun w => roots (C w)))
    (htag : E P (fun w => mismatches (p (observe f m U S R x y w)) (X w) (Y w)) ≤
      Fintype.card (V × G) * e) :
    let η := (Fintype.card G : ℝ) * (2 * τ * h + 2 * τ + 4 * ρ)
    ∃ π : Action V G,
      (∃ w, 0 < P.mass w ∧ π = complete (p (observe f m U S R x y w))) ∧
      rejection W test μ π ≤ Fintype.card G * totalLength W * e +
        Fintype.card I * (1 / (2:ℝ)^k + √(log 2 * η)) := by
  classical
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let z := observe f m U S R x y
  let η := (Fintype.card G : ℝ) * (2 * τ * h + 2 * τ + 4 * ρ)
  have hη : 0 ≤ η := by unfold η; positivity
  have hu := expected_size hU
  have hs := expected_size hS
  have hr := expected_size hR
  rw [Fintype.card_prod, Nat.cast_mul] at h₀ hu hs hr
  have hH : Fintype.card V * ((k : ℝ) - η) ≤ condH P z (fun w => roots (C w)) :=
    root_entropy P ν f m z (fun w => roots (C w)) hi
      (fun t => (U t).card) (fun t => (S t).card) (fun t => (R t).card)
      (Readout U S R) (fun t => (readout_size U S R t).le)
      (fun u t r => (u, ⟨t,r⟩))
      (fun w _ => ⟨⟨fun i => x w i, fun i => x w i, fun i => y w i⟩, rfl⟩)
      h₀ hu hs hr
  have hc : (Fintype.card (Fin k → Bool) : ℝ) = 2^k := by
    simp
  have hk' : log (Fintype.card (Fin k → Bool)) / log 2 = k := by
    rw [hc, log_pow, mul_div_cancel_right₀ _ ln2.ne']
  have hH' : Fintype.card V * (log (Fintype.card (Fin k → Bool)) / log 2 - η) ≤
      condH P z (fun w => roots (C w)) := by rwa [hk']
  have hmain := q12 P z p W test μ C X Y hd hpass hη htag hH'
  rw [hc] at hmain
  exact hmain

end Concrete
#print axioms QGap.Readback.q12_from_masks

end QGap.Readback

