module

public import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Chapter 2 certificates for the scalar integrator x' = u

The CBF b(x) = x gives u + x ≥ 0. The CLF V(x) = x² gives 2xu + 2x² ≤ 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.SingleIntegrator

@[expose] public noncomputable section

theorem id_classKOn (D : Set ℝ) : ClassKOn id D :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn D, rfl⟩

theorem id_extended : IsExtendedClassK id 1 1 :=
  ⟨zero_lt_one, zero_lt_one, strictMono_id.strictMonoOn _, rfl⟩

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

theorem neg_safe_input (x : ℝ) : -x ∈ integrator.safeInputs id id x :=
  ⟨mem_univ _, by simp [value]⟩

/-- Feedback at equality, including the initial state x = 0. -/
theorem neg_feedback_safe :
    IsForwardInvariant (integrator.closedLoop (fun p ↦ -p.2)) (safeSet id) := by
  apply barrier.forwardInvariant LipschitzWith.prod_snd.neg.locallyLipschitz
  exact fun _ _ x _ ↦ neg_safe_input x

theorem zero_input_safe : IsForwardInvariant (integrator.closedLoop (fun _ ↦ 0)) (safeSet id) := by
  apply barrier.forwardInvariant_input (LipschitzWith.const (0 : ℝ)).lipschitzOnWith
  intro t ht x hx
  exact ⟨mem_univ _, by simpa [value] using (show 0 ≤ x from hx)⟩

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

end

end Examples.SingleIntegrator
