module

public import Examples.ACCCostFlow
public import Examples.ACCMatrix
public import ILeanSafeAutonomyCBF.OptimalControl.CostShift
public import ILeanSafeAutonomyCBF.OptimalControl.SquaredEffort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Comparing acceleration effort and the pointwise QP in Section 4.3

The integral uses actual acceleration. Both forces are held on the closed
first sampling interval, with the same physical rows and soft tracking.
No terminal constraint or slack cost is added to the pure effort objective.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.OptimalControl

namespace Examples.ACCResistance.Cost

@[expose] public noncomputable section

variable {y : ℝ → ℝ × ℝ} {u : ℝ}

def point (x : ℝ × ℝ) := table.program 1 2 desired rate penalty positive.2.2.1.le x

/-- The two objectives have the same minimizers on one fixed feasible set. -/
theorem fixed_state {x z : ℝ × ℝ} (hz : (point x).Feasible z) :
    IsMinOn (table.matrixCost penalty x) (point x).feasibleSet z ↔
      (point x).IsOptimal z := by
  rw [isMinOn_iff_of_shift (G := (point x).cost) (c := (table.resistance x.1 / table.mass) ^ 2)
    (show z ∈ (point x).feasibleSet from hz)
    (fun d _ ↦ table.cost_shift 1 2 desired rate penalty positive.2.2.1.le x d)]
  rw [isMinOn_iff, PointProblem.IsOptimal, and_iff_right hz]
  rfl

/-- One continuous slack trajectory witnesses feasibility at all times. -/
def slack (y : ℝ → ℝ × ℝ) (u : ℝ) (t : ℝ) := table.soft desired rate (y t) u

theorem Admissible.with_slack (h : Admissible y u) (t : ℝ) (ht : t ∈ Icc 0 step) :
    (point (y t)).Feasible (u, slack y u t) := by
  obtain ⟨_, hd, _⟩ := h.feasible t ht
  exact ⟨hd, le_rfl⟩

theorem Admissible.slack_continuous (h : Admissible y u) :
    ContinuousOn (slack y u) (Icc 0 step) := by
  have hv : ContinuousOn (fun t ↦ (y t).1 - desired) (Icc 0 step) :=
    ContinuousOn.sub ((show ContinuousOn y (Icc 0 step) from fun t ht ↦
      (h.solution t ht).continuousWithinAt).fst) continuousOn_const
  exact ((continuousOn_const.mul hv).mul h.accel_continuous).add
    (continuousOn_const.mul (hv.pow 2))

def effort (y : ℝ → ℝ × ℝ) (u : ℝ) := ∫ t in (0 : ℝ)..step, accel y u t ^ 2

def IntegrableEffort (y : ℝ → ℝ × ℝ) (u : ℝ) : Prop :=
  IntervalIntegrable (fun t ↦ accel y u t ^ 2) volume 0 step

/-- Global minimum over all admissible constant forces and their actual solutions. -/
def EffortOptimal (y : ℝ → ℝ × ℝ) (u : ℝ) : Prop :=
  Admissible y u ∧ IntegrableEffort y u ∧
    ∀ w v, Admissible w v → IntegrableEffort w v → effort y u ≤ effort w v

theorem Admissible.integrable (h : Admissible y u) : IntegrableEffort y u :=
  sq_intervalIntegrable positive.2.2.2.le h.accel_continuous

theorem Admissible.effort_zero_iff (h : Admissible y u) : effort y u = 0 ↔ u = 39.1 :=
  (integral_sq_eq_zero_iff positive.2.2.2 h.accel_continuous).trans h.zero_iff

theorem cruise_cost : effort cruise 39.1 = 0 :=
  cruise_admissible.effort_zero_iff.mpr rfl

/-- Exactly one force attains the global minimum, with no uniqueness assumption on solutions. -/
theorem optimal_iff : EffortOptimal y u ↔ Admissible y u ∧ u = 39.1 := by
  constructor
  · rintro ⟨h, _, hm⟩
    have hle := hm cruise 39.1 cruise_admissible cruise_admissible.integrable
    rw [cruise_cost] at hle
    exact ⟨h, h.effort_zero_iff.mp (le_antisymm hle
      (integral_sq_nonneg positive.2.2.2.le _))⟩
  · rintro ⟨h, hu⟩
    refine ⟨h, h.integrable, fun w v _ _ ↦ ?_⟩
    rw [h.effort_zero_iff.mpr hu]
    exact integral_sq_nonneg positive.2.2.2.le _

theorem cruise_optimal : EffortOptimal cruise 39.1 :=
  optimal_iff.mpr ⟨cruise_admissible, rfl⟩

theorem push_positive (h : Admissible y table.upper) : 0 < effort y table.upper :=
  integral_sq_pos_of_left positive.2.2.2 h.accel_continuous (by rw [push_initial h]; norm_num)

/-- Quantitative separation on the actual nonlinear trajectory. -/
theorem push_effort (h : Admissible y table.upper) : 1.51321 ≤ effort y table.upper := by
  calc
    (1.51321 : ℝ) = ∫ _ in (0 : ℝ)..step, (3.89 : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num [step]
    _ ≤ effort y table.upper := by
      refine intervalIntegral.integral_mono_on positive.2.2.2.le
        intervalIntegrable_const h.integrable ?_
      intro t ht
      have hp := push_lower h t ht
      exact (sq_le_sq₀ (by norm_num) (le_trans (by norm_num) hp)).mpr hp

/-- Integrate the physical point objective along a path with the same slack in both forms. -/
theorem Admissible.matrix_integral (h : Admissible y u) {δ : ℝ → ℝ}
    (hd : ContinuousOn δ (Icc 0 step)) :
    (∫ t in (0 : ℝ)..step, table.matrixCost penalty (y t) (u, δ t)) =
      (∫ t in (0 : ℝ)..step, accel y u t ^ 2 + penalty * δ t ^ 2) -
      ∫ t in (0 : ℝ)..step, shift y t := by
  have he (t : ℝ) : table.matrixCost penalty (y t) (u, δ t) =
      accel y u t ^ 2 + penalty * δ t ^ 2 - shift y t :=
    eq_sub_iff_add_eq.mpr
      (table.cost_shift 1 2 desired rate penalty positive.2.2.1.le (y t) (u, δ t))
  simp_rw [he]
  exact intervalIntegral.integral_sub
    (ContinuousOn.intervalIntegrable_of_Icc positive.2.2.2.le
      ((h.accel_continuous.pow 2).add (continuousOn_const.mul (hd.pow 2))))
    (ContinuousOn.intervalIntegrable_of_Icc positive.2.2.2.le h.shift_continuous)

/-- The same initial state does not ensure a common integrated offset. -/
theorem push_shift_strict (h : Admissible y table.upper) :
    (∫ t in (0 : ℝ)..step, shift cruise t) < ∫ t in (0 : ℝ)..step, shift y t :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt positive.2.2.2
    cruise_admissible.shift_continuous h.shift_continuous
    (fun t ht ↦ (shift_lt_of_pos h t ht).le)
    ⟨step, right_mem_Icc.mpr positive.2.2.2.le, shift_lt h⟩

end

end Examples.ACCResistance.Cost
