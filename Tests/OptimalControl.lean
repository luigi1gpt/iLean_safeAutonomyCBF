module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Tactic.NormNum

/-! # Integration tests for the finite-horizon problems (2.17)–(2.20)

Start at the nonzero target 1 and hold it for one second. We can certify both
minima directly, without an existence theorem or a numerical optimizer.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace OptimalControlTests

noncomputable section

def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-1) 1
  sys := { integrator with
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := (InputBox.scalar (-1) 1).isClosed_inputs }
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 1
  b := id
  smooth := contDiff_id
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ h ↦ mul_self_pos.mpr h

def x (_ : ℝ) : ℝ := 1
def u (_ : ℝ) : ℝ := 0

theorem h₀ : 0 ≤ P.b P.initial := zero_le_one
theorem hα (r : ℝ) (hr : r < 0) : D.α r ≤ 0 := hr.le

theorem hold : D.Feasible x u 0 := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt x (0 + 0) (Icc 0 1) t
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _
  · intro t _
    change (0 : ℝ) ∈ (InputBox.scalar (-1) 1).inputs
    simp
  · intro t _
    change 0 ≤ integrator.cbfValue id id 1 0
    simp [value]
  · intro t _
    have hz : D.V (x t) = 0 := D.V_eq_zero_iff.mpr rfl
    simp [clfValue, lieG, lieF, u, hz, show P.sys.f (x t) = 0 from rfl]

theorem original : P.Feasible x u := hold.toOCP h₀ hα

example : ContDiff ℝ 1 D.V := D.contDiff_V

example : P.IsFeasible :=
  OCP.CBFData.IsFeasible.toOCP (D := D) ⟨x, u, 0, hold⟩ h₀ hα

example : D.IsFeasible := by
  apply (OCP.CBFData.isFeasible_iff_exists_safe_path h₀ hα).mpr
  exact ⟨x, u, original, hold.barrier⟩

example (t : ℝ) (ht : t ∈ Icc 0 P.T) :
    -1 ≤ u t ∧ u t ≤ 1 := hold.toAdmissible.bounds ht ()

example {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    u t ∈ P.sys.barrierInputs P.b D.α D.V D.ε (x t) 0 := hold.mem_barrierInputs ht

example : P.IsOptimal x u := by
  refine ⟨original, ?_, ?_⟩
  · change IntervalIntegrable (fun _ ↦ ‖(0 : ℝ)‖) MeasureTheory.volume 0 P.T
    exact intervalIntegrable_const
  intro y v _ _
  have hz : P.cost x u = 0 := by simp [OCP.cost, P, x, u]
  rw [hz]
  exact add_nonneg (intervalIntegral.integral_nonneg P.T_pos.le fun _ _ ↦ norm_nonneg _)
    (mul_nonneg P.weight_nonneg (sq_nonneg _))

example : D.IsOptimal x u 0 := by
  refine ⟨hold, ?_, ?_⟩
  · change IntervalIntegrable (fun _ ↦ ‖(0 : ℝ)‖ + P.weight * (0 : ℝ)^2) MeasureTheory.volume 0 P.T
    exact intervalIntegrable_const
  intro y v δ _ _
  have hz : D.cost u 0 = 0 := by simp [OCP.CBFData.cost, P, u]
  rw [hz]
  exact intervalIntegral.integral_nonneg P.T_pos.le fun _ _ ↦
    add_nonneg (norm_nonneg _) (mul_nonneg P.weight_nonneg (sq_nonneg _))

-- A positive slack remains feasible but changes the integral by its square.
example : D.Feasible x u (fun _ ↦ 2) ∧ D.cost u (fun _ ↦ 2) = 4 := by
  refine ⟨⟨hold.toAdmissible, hold.barrier, fun t ht ↦ (hold.relaxed t ht).trans zero_le_two⟩, ?_⟩
  norm_num [OCP.CBFData.cost, P, u, intervalIntegral.integral_const]

/-- OCP-010. The quadratic attains its minimum at the nonzero target 1. -/
theorem target_minimum (z : ℝ) : D.V 1 ≤ D.V z := by
  rw [D.V_eq_zero_iff.mpr (show (1 : ℝ) = P.target from rfl)]
  exact OCP.CBFData.V_nonneg D z

end

end OptimalControlTests
