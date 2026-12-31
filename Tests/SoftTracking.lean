module

import ILeanSafeAutonomyCBF.OptimalControl.SoftTracking
import ILeanSafeAutonomyCBF.OptimalControl.TripStationarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A physical optimum with zero input mismatch and a nonzero state error

An adverse unit disturbance cancels the reference control completely.
The abstract acceptance set in this test simply checks the path value.
No safety result is inferred from a differential inequality here.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP.Tracking

namespace SoftTrackingTests

noncomputable section

def P := QuadraticTrip.P (fun _ ↦ 0) (fun _ ↦ le_rfl) 2
def L := ContinuousLinearMap.id ℝ ℝ
def R (q : ℝ × ℝ) := q.1
theorem rate (q : ℝ × ℝ) : fderiv ℝ R q = ContinuousLinearMap.fst ℝ ℝ ℝ :=
  (show HasFDerivAt R _ q from hasFDerivAt_fst).fderiv

def D : P.Tracking where
  plan := QuadraticTrip.trip 1
  time := one_pos
  w _ := -1
  high j _ x := {_u : ℝ | 0 ≤ P.b j x}
  clf := softInputs (P := P) L R 1 1 (fun _ ↦ 3)

def p : Plan ℝ ℝ := ⟨1, fun _ ↦ 0, fun _ ↦ 1⟩

theorem row (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    p.u s ∈ softInputs (P := P) L R 1 1 (fun _ ↦ 3) s (p.x s) := by
  rw [mem_softInputs_iff zero_le_one]
  intro d hd
  have hl := (abs_le.mp hd).1
  simp [MovingTarget.error, MovingTarget.nominal, p, R, L, P, QuadraticTrip.P,
    QuadraticTrip.model, rate]
  nlinarith [hs.1, hs.2, mul_le_mul_of_nonneg_left hl hs.1,
    mul_le_mul_of_nonneg_left hs.2 hs.1]

theorem feasible : D.Feasible p := by
  refine ⟨rfl, rfl, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [p]),
    fun _ _ ↦ mem_univ _, fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [p]),
    fun _ _ _ ↦ show (0 : ℝ) ≤ 0 + 1 by norm_num, row⟩
  intro t _
  simpa [FreeOCP.Tracking.field, ControlAffineSystem.closedLoop, D, p, P, QuadraticTrip.P,
    QuadraticTrip.model] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 1)

theorem sound (q : Plan ℝ ℝ) (h : D.Feasible q) : D.Physical q :=
  h.physical_iff.mpr h.high

theorem optima :
    D.PhysicalOptimum p ∧ D.IsOptimal p ∧ D.cost p = 0 ∧
      MovingTarget.error L R (1, p.x 1) = -1 ∧ p.x p.T ≠ P.target := by
  have hz : ∀ s ∈ Icc P.t₀ D.plan.T, p.u s = D.reference s (p.x s) := by
    intro s _
    norm_num [FreeOCP.Tracking.reference, D, p, QuadraticTrip.trip]
  obtain ⟨hc, ho⟩ := feasible.optimal_of_exact hz
  have hp := sound p feasible
  have he : ContinuousOn (D.error p) (Icc P.t₀ D.plan.T) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ sub_eq_zero.mpr (hz s hs)
  have phys := (hp.optimal_iff_exact ho.2.1 he hp ho.2.1 hc).mpr hz
  have hr := phys.restrict sound feasible
  exact ⟨(hr.physical_iff phys feasible).mpr hp, hr, hc,
    by norm_num [MovingTarget.error, R, p, L], by norm_num [p, P, QuadraticTrip.P]⟩

theorem sensitivity (s : ℝ) :
    |MovingTarget.perturbation L R (s, p.x s) (D.w s)| ≤ 1 := by
  apply effective_bound (M := 1) (by norm_num [D, Real.norm_eq_abs])
  have h : MovingTarget.stateRow L R (s, p.x s) = L := by
    apply ContinuousLinearMap.ext
    intro z
    simp [MovingTarget.stateRow, rate]
  rw [h]
  simp [L]

theorem robust :
    MovingTarget.error L R (1, p.x 1) ^ 2 ≤ MovingError.envelope 0 1 3 1 := by
  simpa [MovingTarget.error, P, QuadraticTrip.P, L, R] using
    feasible.execution.robust_estimate (t := 1)
      (by constructor <;> norm_num [p, P, QuadraticTrip.P])
      zero_lt_one (fun _ _ ↦ differentiableAt_fst) row (fun _ _ ↦ le_rfl)
      (fun s _ ↦ sensitivity s)

theorem nominal :
    MovingTarget.error L R (1, p.x 1) ^ 2 ≤ MovingError.envelope 0 (1 / 2) 3 1 := by
  have hrow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      p.u s ∈ softInputs (P := P) L R 1 0 (fun _ ↦ 1) s (p.x s) := by
    simpa [softInputs, MovingTarget.error, MovingTarget.nominal, p, R, L, P, QuadraticTrip.P,
      QuadraticTrip.model, rate]
      using (abs_of_nonneg hs.1).le.trans hs.2
  have hh := feasible.execution.nominal_estimate (t := 1)
    (by constructor <;> norm_num [p, P, QuadraticTrip.P])
    (η := 1 / 2) (by norm_num) (by norm_num) (fun _ _ ↦ differentiableAt_fst) hrow
    (fun _ _ ↦ le_rfl) (fun s _ ↦ sensitivity s)
  norm_num [MovingTarget.error, P, QuadraticTrip.P, L, R] at hh ⊢
  exact hh

theorem component (t : ℝ) {b : ℝ} (h : MovingTarget.error L R (t, p.x t) ^ 2 ≤ b) :
    |p.x t - D.plan.x t| ≤ Real.sqrt b := by
  have hr : D.stateTarget (fun z _ ↦ z) = R := by
    funext q
    simp [stateTarget, D, QuadraticTrip.trip, R]
  rw [← hr] at h
  simpa [L] using plan_error_le (r := 0) h (by simp [L])

end

end SoftTrackingTests
