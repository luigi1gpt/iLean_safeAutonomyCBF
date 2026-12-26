module

import ILeanSafeAutonomyCBF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two factored tracking laws on one auxiliary trajectory

Use a vector of coordinates, independent of the library's example system.
The RACBF moving error can be supplied to the PACBF convergence theorem.
-/

open Set Filter Topology SafeAutonomyCBF
open Real (exp)

namespace IntegralDemo.FourthTracking

noncomputable section

abbrev point (j : Fin 4) (z : Fin 4 → ℝ) := z j

def path (t : ℝ) : Fin 4 → ℝ := ![5 + exp (-t), -exp (-t), exp (-t), -exp (-t)]

theorem kinematics (j : Fin 3) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ point j.castSucc (path s)) (point j.succ (path t)) (Ici 0) t := by
  have h : HasDerivAt (fun s ↦ exp (-s)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  fin_cases j
  · exact (h.const_add 5).hasDerivWithinAt
  · have h' := h.neg
    rw [neg_neg] at h'
    exact h'.hasDerivWithinAt
  · exact h.hasDerivWithinAt

/-- Rates (1,2,3) give the gains (6,11,6) in the order of (6.31). -/
theorem zero_error (t : ℝ) :
    RACBF.error point (PACBF.fourthGains 1 2 3) 5 (path t) = 0 := by
  rw [RACBF.error, PACBF.trackingError_fourth]
  change -exp (-t) + (1 + 2 + 3) * exp (-t) +
    (1 * 2 + 1 * 3 + 2 * 3) * -exp (-t) + 1 * 2 * 3 * (5 + exp (-t) - 5) = 0
  ring

/-- The initial position differs from the reference even though the error
is identically zero. The lower dynamics guarantee all four limits. -/
theorem convergence :
    path 0 0 = 6 ∧ Tendsto (fun t ↦ path t 0) atTop (𝓝 5) ∧
    Tendsto (fun t ↦ path t 1) atTop (𝓝 0) ∧ Tendsto (fun t ↦ path t 2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ path t 3) atTop (𝓝 0) := by
  refine ⟨by change 5 + exp (-0) = 6; norm_num, ?_⟩
  have he : Tendsto (fun t ↦ RACBF.error point (PACBF.fourthGains 1 2 3) 5 (path t))
      atTop (𝓝 0) := by simp only [zero_error]; exact tendsto_const_nhds
  exact PACBF.fourth_tendsto_of_error (π := point) (x := path)
    zero_lt_one zero_lt_two (by norm_num : (0 : ℝ) < 3) (fun j t _ ↦ kinematics j t) he

/-! Use the same path with a different cubic. Its error starts at six,
so executing the soft row now gives an independent test of error decay. -/

abbrev State := Fin 4 → ℝ

def proj (j : Fin 4) : State →L[ℝ] ℝ := ContinuousLinearMap.proj j

def shift : State →L[ℝ] State := ContinuousLinearMap.pi ![proj 1, proj 2, proj 3, 0]

def block : ControlAffineSystem State ℝ where
  f := shift
  g _ := ContinuousLinearMap.pi ![0, 0, 0, ContinuousLinearMap.id ℝ ℝ]
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := shift.lipschitzWith.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem normal (z : State) : RACBF.NormalAt block point z := by
  refine ⟨fun j ↦ (proj j).differentiableAt, ?_, ?_⟩
  · intro j ν
    change fderiv ℝ (proj j.castSucc) z _ = _
    rw [(proj j.castSucc).hasFDerivAt.fderiv]
    fin_cases j
    · exact add_zero (z 1)
    · exact add_zero (z 2)
    · exact add_zero (z 3)
  · intro ν
    change fderiv ℝ (proj 3) z _ = _
    rw [(proj 3).hasFDerivAt.fderiv]
    exact zero_add ν

def feedback (q : ℝ × State) := exp (-q.1)

theorem solution : IsSolution (block.closedLoop feedback) path := by
  intro t _
  apply hasDerivWithinAt_pi.mpr
  intro i
  have ds (j : Fin 3) : HasDerivWithinAt (fun s ↦ path s j.castSucc)
      (path t j.succ + 0) (Ici 0) t := by
    rw [add_zero]
    exact kinematics j t
  fin_cases i
  · exact ds 0
  · exact ds 1
  · exact ds 2
  · have h : HasDerivAt (fun s ↦ exp (-s)) (-exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp
    change HasDerivWithinAt (fun s ↦ -exp (-s)) (0 + exp (-t)) (Ici 0) t
    have h' := h.neg
    rw [neg_neg] at h'
    rw [zero_add]
    exact h'.hasDerivWithinAt

def err := RACBF.error point (PACBF.fourthGains 2 3 4) 5

theorem err_eq (t : ℝ) : err (path t) = 6 * exp (-t) := by
  rw [err, RACBF.error, PACBF.trackingError_fourth]
  change -exp (-t) + (2 + 3 + 4) * exp (-t) +
    (2 * 3 + 2 * 4 + 3 * 4) * -exp (-t) + 2 * 3 * 4 * (5 + exp (-t) - 5) = _
  ring

theorem residual (t : ℝ) :
    block.clfValue (fun z ↦ err z ^ 2) 2 (path t) (feedback (t, path t)) = 0 := by
  rw [err, (normal _).residual, ← err, err_eq, Fin.sum_univ_three]
  change 2 * (6 * exp (-t)) * (exp (-t) + (2 * 3 * 4 * -exp (-t) +
    (2 * 3 + 2 * 4 + 3 * 4) * exp (-t) + (2 + 3 + 4) * -exp (-t))) +
      2 * (6 * exp (-t)) ^ 2 = 0
  ring

/-- With rates (2,3,4) the zero-slack RACBF row at rate two gives all
five limits through the public statements for PACBF tracking. -/
theorem executed :
    err (path 0) = 6 ∧ Tendsto (fun t ↦ err (path t)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ path t 0) atTop (𝓝 5) ∧ Tendsto (fun t ↦ path t 1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ path t 2) atTop (𝓝 0) ∧ Tendsto (fun t ↦ path t 3) atTop (𝓝 0) := by
  have hr (t : ℝ) (_ : 0 ≤ t) := (residual t).le
  have hs : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine ⟨by simp [err_eq], ?_, ?_⟩
  · exact PACBF.trackingError_tendsto_of_row (e := err) zero_lt_two solution
      (fun t _ ↦ (PACBF.differentiableAt_trackingError (normal (path t)).smooth
        (PACBF.fourthGains 2 3 4) 5).pow 2) hr hs
  · exact PACBF.fourth_tendsto_of_row (π := point) (pStar := 5) zero_lt_two
      (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 4) zero_lt_two
      solution (fun _ _ ↦ normal _) hr hs

end

end IntegralDemo.FourthTracking
