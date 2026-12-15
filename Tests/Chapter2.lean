module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Examples.SafeAndConvergent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Chapter 2 regression checks and two counterexamples to weakened hypotheses -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.SingleIntegrator

namespace Chapter2Tests

noncomputable section

example : IsClassK id 1 := ⟨zero_lt_one, id_classKOn _⟩

example : IsClassK id 1 := id_extended.restrict LipschitzWith.id.lipschitzOnWith

example : integrator.IsCBF id := ⟨id, barrier⟩

example : IsForwardInvariant (integrator.closedLoop (fun p ↦ -p.2)) (safeSet id) :=
  neg_feedback_safe

example (z : ℝ) (hz : 0 ≤ z) :
    ∃ x, IsSolution (integrator.closedLoop fun _ ↦ 0) x ∧ x 0 = z ∧
      ∀ t : ℝ, 0 ≤ t → x t ∈ safeSet id := by
  have hc : IsForwardComplete (integrator.closedLoop fun _ ↦ 0) := by
    intro w
    refine ⟨fun _ ↦ w, ?_, rfl⟩
    intro t _
    simpa [closedLoop, integrator] using (hasDerivAt_const t w).hasDerivWithinAt (s := Ici 0)
  exact zero_input_safe.exists_safe_solution hc hz

/-- If one only checks the inequality at safe times of a single trajectory,
u(t) = -2t passes that test for x(t) = -t², but x(1) is unsafe. -/
theorem path_only_counterexample :
    let u : ℝ → ℝ := fun t ↦ -(t + t)
    let x : ℝ → ℝ := fun t ↦ -(t * t)
    LipschitzWith (1 + 1) u ∧
    IsSolution (integrator.closedLoop fun p ↦ u p.1) x ∧
    x 0 ∈ safeSet id ∧
    (∀ t ≥ 0, x t ∈ safeSet id → u t ∈ integrator.safeInputs id id (x t)) ∧
    x 1 ∉ safeSet id := by
  intro u x
  refine ⟨(LipschitzWith.id.add LipschitzWith.id).neg, ?_, ?_, ?_, ?_⟩
  · intro t _
    have hd := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).neg
    simpa [x, u, closedLoop, integrator, Pi.neg_def, Pi.mul_def] using
      (hd.hasDerivWithinAt (s := Ici 0))
  · simp [safeSet, x]
  · intro t _ ht
    have hzero := mul_self_eq_zero.mp
      (le_antisymm (neg_nonneg.mp (show 0 ≤ -(t * t) from ht)) (mul_self_nonneg t))
    subst t
    exact ⟨mem_univ _, by simp [value, x, u]⟩
  · simp [safeSet, x]

/-! ## Definition 2.4 and Theorem 2.2 -/

example : integrator.IsCLF quadratic := ⟨1, 1, 2, quadratic_clf⟩

example (z : ℝ) :
    ∃ x, IsSolution (integrator.closedLoop fun p ↦ -p.2) x ∧ x 0 = z ∧
      (∀ t ≥ 0, ‖x t‖ ≤ Real.exp (-t) * ‖z‖) ∧ Filter.Tendsto x Filter.atTop (nhds 0) := by
  simpa using (neg_feedback_stable 0).exists_convergent_solution neg_feedback_complete z

theorem integrator_safe_and_convergent (z : ℝ) (hz : 0 ≤ z) :
    ∃ x, IsSolution (integrator.closedLoop fun p ↦ -p.2) x ∧ x 0 = z ∧
      (∀ t ≥ 0, 0 ≤ x t ∧ ‖x t‖ ≤ Real.exp (-t) * ‖z‖) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  simpa [safeSet] using UsageExample.safe_and_convergent
    (k := fun p ↦ -p.2) barrier LipschitzWith.prod_snd.neg.locallyLipschitz
    (fun _ _ y _ ↦ neg_safe_input y) quadratic_clf (fun _ _ ↦ neg_clf_input)
    neg_feedback_complete (z := z) hz

/-- The infimum in Definition 2.4 holds everywhere, yet the admissible zero
controller keeps a nonzero initial state fixed, precluding every exponential bound. -/
theorem inf_only_counterexample :
    let x : ℝ → ℝ := fun _ ↦ 1
    integrator.IsCLFWith quadratic 1 1 2 ∧
    LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) ∧
    (0 : ℝ) ∈ integrator.inputs ∧ (0 : ℝ) ∉ integrator.clfInputs quadratic 2 1 ∧
    IsSolution (integrator.closedLoop fun _ ↦ 0) x ∧
    ¬ ∃ M > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t ≥ 0,
      ‖x t‖ ≤ M * Real.exp (-r * t) * ‖x 0‖ := by
  intro x
  refine ⟨quadratic_clf, LipschitzWith.const _, mem_univ _, ?_, ?_, ?_⟩
  · simp [clfInputs, quadratic_value]
  · intro t _
    simpa [x, closedLoop, integrator] using
      (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt (s := Ici 0)
  · rintro ⟨M, hM, r, hr, h⟩
    have ht := h (M / r) (div_pos hM hr).le
    rw [neg_mul, mul_div_cancel₀ _ hr.ne', Real.exp_neg, ← div_eq_mul_inv] at ht
    have hlt : M < Real.exp M := lt_of_lt_of_le (lt_add_one M) (Real.add_one_le_exp M)
    exact (not_le_of_gt ((div_lt_one (Real.exp_pos M)).mpr hlt)) (by simpa [x] using ht)

/-- STAB-001. Completeness supplies the solution, stability keeps it at zero. -/
theorem zero_initial_solution :
    ∃ x, IsSolution (integrator.closedLoop fun p ↦ -p.2) x ∧ x 0 = 0 ∧
      ∀ t ≥ 0, x t = 0 := by
  obtain ⟨x, hx, h₀⟩ := neg_feedback_complete 0
  exact ⟨x, hx, h₀, fun _ ht ↦ IsExponentiallyStableFrom.eq_zero (neg_feedback_stable 0) hx h₀ ht⟩

/-! ## Definition 2.1 on a set that need not contain zero -/

/-- Agreement on the set and at zero preserves all three fields of `ClassKOn`. -/
theorem classKOn_congr {D : Set ℝ} {α β : ℝ → ℝ} (h : EqOn α β (insert 0 D)) :
    ClassKOn α D ↔ ClassKOn β D := by
  have transfer {f g : ℝ → ℝ} (he : EqOn f g (insert 0 D)) (hf : ClassKOn f D) :
      ClassKOn g D := by
    have heD := he.mono (subset_insert 0 D)
    obtain ⟨K, hK⟩ := hf.lipschitz
    refine ⟨⟨K, ?_⟩, hf.increasing.congr heD, (he (mem_insert 0 D)).symm.trans hf.zero⟩
    intro x hx y hy
    rw [← heD hx, ← heD hy]
    exact hK hx hy
  exact ⟨transfer h, transfer h.symm⟩

/-- Changing only the identity's value at zero preserves both conditions on `D`
when zero is absent, but violates the separate normalization field. -/
theorem classKOn_zero_outside {D : Set ℝ} (hD : (0 : ℝ) ∉ D) :
    let β : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x
    EqOn id β D ∧ β 0 = 1 ∧ LipschitzOnWith 1 β D ∧ StrictMonoOn β D ∧
      ClassKOn id D ∧ ¬ ClassKOn β D := by
  intro β
  have he : EqOn id β D := by
    intro x hx
    exact (ite_eq_right (ne_of_mem_of_not_mem hx hD)).symm
  have h₀ : β 0 = 1 := ite_eq_left rfl
  have hi := id_classKOn D
  refine ⟨he, h₀, ?_, hi.increasing.congr he, hi, fun h ↦ one_ne_zero (h₀.symm.trans h.zero)⟩
  intro x hx y hy
  rw [← he hx, ← he hy]
  exact LipschitzWith.id x y

end

end Chapter2Tests
