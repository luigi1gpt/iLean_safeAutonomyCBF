module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chapter 2 checks on the scalar integrator x' = u

The CBF b(x) = x gives u + x ≥ 0. The CLF V(x) = x² gives 2xu + 2x² ≤ 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Chapter2Tests

noncomputable section

private theorem id_classKOn (D : Set ℝ) : ClassKOn id D :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn D, rfl⟩

example : IsClassK id 1 := ⟨zero_lt_one, id_classKOn _⟩

theorem id_extended : IsExtendedClassK id 1 1 :=
  ⟨zero_lt_one, zero_lt_one, strictMono_id.strictMonoOn _, rfl⟩

example : IsClassK id 1 := id_extended.restrict LipschitzWith.id.lipschitzOnWith

def integrator : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 0
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem value (x u : ℝ) : integrator.cbfValue id id x u = u + x := by
  simp [cbfValue, lieF, lieG, integrator, fderiv_id]

theorem barrier : integrator.IsCBFWith id id := by
  refine ⟨contDiff_id, Or.inr (id_classKOn _), ?_, ?_⟩
  · intro x _
    refine le_iSup_of_le (⟨-x, mem_univ _⟩ : integrator.inputs) (EReal.coe_nonneg.mpr ?_)
    simp [value]
  · intro x _ h
    have h1 := DFunLike.congr_fun h 1
    simp [lieG, integrator, fderiv_id] at h1

example : integrator.IsCBF id := ⟨id, barrier⟩

/-- Feedback at equality, including the initial state x = 0. -/
example : IsForwardInvariant (integrator.closedLoop (fun p ↦ -p.2)) (safeSet id) := by
  apply barrier.forwardInvariant LipschitzWith.prod_snd.neg.locallyLipschitz
  intro t ht x hx
  exact ⟨mem_univ _, by simp [value]⟩

theorem zero_input_safe : IsForwardInvariant (integrator.closedLoop (fun _ ↦ 0)) (safeSet id) := by
  apply barrier.forwardInvariant_input (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  intro t ht x hx
  exact ⟨mem_univ _, by simpa [value] using (show 0 ≤ x from hx)⟩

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

#print axioms IsCBFWith.forwardInvariant
#print axioms IsCBFWith.forwardInvariant_input
#print axioms barrier
#print axioms path_only_counterexample

/-! ## Definition 2.4 and Theorem 2.2 -/

def quadratic (x : ℝ) : ℝ := x ^ 2

theorem quadratic_value (x u : ℝ) :
    integrator.clfValue quadratic 2 x u = (x + x) * u + 2 * x ^ 2 := by
  have hd : HasDerivAt quadratic (x + x) x := by
    unfold quadratic
    simpa [sq, Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)
  simp [clfValue, lieF, lieG, integrator, hd.deriv, quadratic, mul_comm]

theorem neg_clf_input (x : ℝ) : -x ∈ integrator.clfInputs quadratic 2 x := by
  exact ⟨mem_univ _, by simp [quadratic_value, sq, two_mul, add_mul]⟩

theorem quadratic_clf : integrator.IsCLFWith quadratic 1 1 2 := by
  refine ⟨contDiff_id.pow 2, zero_lt_one, zero_lt_one, zero_lt_two, ?_, ?_, ?_⟩
  · intro x
    simp [quadratic, Real.norm_eq_abs, sq_abs]
  · intro x
    simp [quadratic, Real.norm_eq_abs, sq_abs]
  · intro x
    exact iInf_le_of_le (⟨-x, (neg_clf_input x).1⟩ : integrator.inputs)
      (EReal.coe_nonpos.mpr (neg_clf_input x).2)

example : integrator.IsCLF quadratic := ⟨1, 1, 2, quadratic_clf⟩

/-- The feedback u = -x gives gain 1 and rate 1, uniformly in the initial time. -/
theorem neg_feedback_stable (t₀ : ℝ) :
    IsExponentiallyStableFrom (integrator.closedLoop fun p ↦ -p.2) t₀ 1 1 := by
  simpa using quadratic_clf.exponentiallyStable (t₀ := t₀) (k := fun p ↦ -p.2)
    (fun _ _ ↦ neg_clf_input)

/-- A global solution for each initial value, independently of the decay estimate. -/
theorem neg_feedback_complete :
    IsForwardComplete (integrator.closedLoop fun p ↦ -p.2) := by
  intro z
  refine ⟨fun t ↦ Real.exp (-t) * z, ?_, by simp⟩
  intro t _
  simpa [closedLoop, integrator] using
    ((hasDerivAt_id' t).neg.exp.mul_const z).hasDerivWithinAt (s := Ici 0)

example (z : ℝ) :
    ∃ x, IsSolution (integrator.closedLoop fun p ↦ -p.2) x ∧ x 0 = z ∧
      (∀ t ≥ 0, ‖x t‖ ≤ Real.exp (-t) * ‖z‖) ∧ Filter.Tendsto x Filter.atTop (nhds 0) := by
  simpa using (neg_feedback_stable 0).exists_convergent_solution neg_feedback_complete z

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

#print axioms IsCLFWith.exponentiallyStable
#print axioms IsCLFWith.exponentiallyStable_input
#print axioms IsExponentiallyStableFrom.exists_convergent_solution
#print axioms quadratic_clf
#print axioms neg_feedback_stable
#print axioms inf_only_counterexample

end

end Chapter2Tests
