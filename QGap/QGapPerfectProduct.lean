import QGapPerfectFibers

/-!
# Tensorization of the conditional hash entropy

The tensor order may permute all sites of the output, including sites from
different calls. Only the input vector must be grouped by call.
-/
open Finset Real QGap.Activity QGapNoise
noncomputable section
namespace QGap.Perfect

variable {I U W C X Z B : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype W] [Fintype C] [DecidableEq C] [Fintype X] [Nonempty X] [Fintype Z] [DecidableEq Z]
  [Fintype B] [DecidableEq B]
  (s : Entropy) (P : Law W) (x : W → C → X) (h : X → Z)
  (e : Basis U ≃ B × (C → Basis I)) (z : B) (M : W → State U) (N : X → State I)
  (hm : ∀ w r c, M w r c = (if (e r).1 = z ∧ (e c).1 = z then 1 else 0) *
    ∏ i, N (x w i) ((e r).2 i) ((e c).2 i))
  (hx : UniformVector P x) (hn : ∀ a, Physical (N a))

lemma normal_physical (A : State I) (ha : Physical A) : Normal A := by
  obtain ⟨T,hT,P,v,hv,he⟩ := ha
  refine ⟨fun r c => ?_,?_⟩
  · simp only [he,mul_comm]
  simp only [he,← sq]
  rw [← P.E_sum univ (fun w i => (v w i)^2)]
  simp only [hv,Law.E_const]

omit [Nonempty X] in
lemma normal_average (R : Law X) (N : X → State I) (h : ∀ a, Physical (N a)) :
    Normal (average R N) := by
  refine ⟨fun r c => R.E_congr fun a _ => (normal_physical _ (h a)).symm r c,?_⟩
  simp only [average,Matrix.of_apply]
  rw [← R.E_sum univ (fun a i => N a i i)]
  exact (R.E_congr (fun a _ => (normal_physical _ (h a)).tr)).trans (R.E_const _)

include hm hx hn

lemma total_tensor : s.bits (average P M) = Fintype.card C * s.bits (average (flat X) N) := by
  have h := s.tensor e z (average P M) (fun _ => average (flat X) N)
      (fun _ => normal_average _ _ hn)
  rw [h]
  · simp
  intro r c
  simp only [average, Matrix.of_apply,hm,Law.E_mul]
  rw [uniform_prod P x hx (fun i a => N a ((e r).2 i) ((e c).2 i))]

omit [Fintype Z] in
lemma given_tensor (w : W) (hw : 0 < P.p w) :
    s.bits (average (restrict P (symbolCell (reportedHash x h)) w) M) =
    ∑ i, s.bits (average (restrict (flat X) (symbolCell h) (x w i)) N) := by
  refine s.tensor e z _ _ (fun i => normal_average _ _ hn) ?_
  intro r c
  simp only [average, Matrix.of_apply,hm,Law.E_mul]
  rw [product_given P x h hx w hw (fun i a => N a ((e r).2 i) ((e c).2 i))]

omit [Fintype Z] in
theorem joint_cq :
    cq s P (reportedHash x h) M = Fintype.card C * cq s (flat X) h N := by
  unfold cq
  rw [total_tensor s P x e z M N hm hx hn,mul_sub]
  congr 1
  let g := fun a => -log ((flat X).mass ((symbolCell h).cell a)) / log 2 +
    s.bits (average (restrict (flat X) (symbolCell h) a) N)
  have hi : P.E (fun w => ∑ i, g (x w i)) = Fintype.card C * (flat X).E g := by
    rw [P.E_sum univ (fun w i => g (x w i))]
    simp [uniform_project P x hx _ g]
  refine Eq.trans ?_ hi
  refine P.E_congr fun w hw => ?_
  rw [log_mass_hash P x h hx,given_tensor s P x h e z M N hm hx hn w hw,← sum_add_distrib]

#print axioms given_tensor
#print axioms joint_cq
end QGap.Perfect
