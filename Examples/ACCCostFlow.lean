module

public import Examples.ACCHoldExistence
public import Examples.ACCTable
import Examples.ACCOptimalFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A common admissible class for two ACC objectives

At the Table 4.1 initial state, every physical constant force admits a
full first hold with gains (1,2). Force is held, while the slack witness
may depend on time. Neither an optimality test nor a terminal tracking
condition forms part of the class.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel)

namespace Examples.ACCResistance.Cost

@[expose] public noncomputable section

/-- All constraints apply on the same closed horizon and to the same force. -/
structure Admissible (y : ℝ → ℝ × ℝ) (u : ℝ) : Prop where
  start : y 0 = initial
  solution : IsSolutionOn (table.system.closedLoop fun _ ↦ u) y (Icc 0 step)
  legal : u ∈ table.system.inputs
  safe : ∀ t ∈ Icc 0 step, y t ∈ table.sampleDomain 1 ∧ 0 ≤ table.candidate 1 2 (y t)
  feasible : ∀ t ∈ Icc 0 step, ∃ δ,
    (table.program 1 2 desired rate penalty positive.2.2.1.le (y t)).Feasible (u, δ)

def accel (y : ℝ → ℝ × ℝ) (u : ℝ) (t : ℝ) := table.acceleration (y t).1 u

variable {y : ℝ → ℝ × ℝ} {u : ℝ}

theorem Admissible.speed_pos (h : Admissible y u) (t : ℝ) (ht : t ∈ Icc 0 step) :
    0 < (y t).1 := (h.safe t ht).1.1

theorem Admissible.accel_continuous (h : Admissible y u) :
    ContinuousOn (accel y u) (Icc 0 step) :=
  fun t ht ↦ (Optimal.accel_deriv h.solution h.speed_pos t ht).continuousWithinAt

theorem Admissible.accel_initial (h : Admissible y u) :
    accel y u 0 = (u - 39.1) / 1650 := by
  rw [accel, h.start]
  norm_num [initial, Model.acceleration, Model.resistance, Real.sign_of_pos, table]

/-- The same reserve works for every legal force at the initial state. -/
theorem reserve (hu : u ∈ table.system.inputs) : table.HoldCheck 1 2 initial u 4 step := by
  have hl := hu
  change table.lower ≤ u ∧ u ≤ table.upper at hl
  rw [limits.1, limits.2] at hl
  refine ⟨hu, ?_, by norm_num [initial, step], ?_, ?_⟩
  · rw [abs_lt]
    norm_num [initial, Model.acceleration, Model.resistance, Real.sign_of_pos, table]
    constructor <;> linarith
  · norm_num [Model.distanceFloor, initial, step, table, Model.resistance,
      Real.sign_of_pos, max_def]
    linarith
  · norm_num [initial, step, table, Model.resistance, Real.sign_of_pos, ratio]
    linarith

/-- No choice of a different trajectory for evaluating the path constraints. -/
theorem admissible (hu : u ∈ table.system.inputs) (hi : y 0 = initial)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ u) y (Icc 0 step)) :
    Admissible y u := by
  have hc : table.HoldCheck 1 2 (y 0) u 4 (step - 0) := by
    rw [hi, sub_zero]
    exact reserve hu
  have hx : y 0 ∈ table.sampleDomain 1 := by
    rw [hi]
    norm_num [Model.sampleDomain, initial, table, gap, rel]
  have hs : 0 ≤ table.candidate 1 2 (y 0) := by
    rw [hi]
    norm_num [Model.candidate, ratio, initial, rel, table]
  refine ⟨hi, hy, hu, ?_, ?_⟩
  · intro t ht
    obtain ⟨hd, hb, _⟩ := table.safe_hold 1 2 desired rate penalty positive.2.2.1.le
      one_pos zero_lt_two le_rfl hy hc hx hs t ht
    exact ⟨hd, hb⟩
  · intro t ht
    exact ⟨table.soft desired rate (y t) u,
      (table.hard_on_hold 1 2 one_pos zero_lt_two hy hc t ht).2, le_rfl⟩

theorem admissible_exists (hu : u ∈ table.system.inputs) : ∃ y, Admissible y u := by
  have hc := reserve hu
  obtain ⟨y, hi, hy, _⟩ := table.hold_exists positive.2.2.2 hc.rate hc.moving
  exact ⟨y, admissible hu hi hy⟩

/-- Balancing the initial drag characterizes zero acceleration on the whole hold. -/
theorem Admissible.zero_iff (h : Admissible y u) :
    (∀ t ∈ Icc 0 step, accel y u t = 0) ↔ u = 39.1 := by
  constructor
  · intro hzero
    linarith only [hzero 0 (left_mem_Icc.mpr positive.2.2.2.le), h.accel_initial]
  · intro hu t ht
    have ha : table.acceleration (y 0).1 u = 0 := by
      change accel y u 0 = 0
      rw [h.accel_initial, hu, sub_self, zero_div]
    have hb := (Optimal.accel_bounds h.solution (sub_zero _)
      (by rw [h.start]; exact le_rfl) (by rw [h.start]; norm_num [initial])
      (by rw [ha]; norm_num) t ht).1 ha.ge
    exact le_antisymm (hb.2.trans ha.le) hb.1

def cruise (t : ℝ) : ℝ × ℝ := (6, 100 + 789 / 100 * t)

theorem cruise_zero (t : ℝ) : accel cruise 39.1 t = 0 := by
  norm_num [accel, cruise, Model.acceleration, Model.resistance, Real.sign_of_pos, table]

theorem cruise_admissible : Admissible cruise 39.1 := by
  apply admissible _ (by simp [cruise, initial])
  · intro t _
    have hz := ((hasDerivAt_id' t).const_mul (789 / 100)).const_add 100
    have hv := hasDerivAt_const t (6 : ℝ)
    have ha : table.acceleration (cruise t).1 39.1 = 0 := cruise_zero t
    rw [closedLoop, table.dynamics (x := cruise t) (by norm_num [cruise]), ha,
      show rel table.vp (cruise t) = 789 / 100 by norm_num [rel, table, cruise]]
    unfold cruise
    simpa only [mul_one] using (hv.prodMk hz).hasDerivWithinAt (s := Icc 0 step)
  · change table.lower ≤ 39.1 ∧ (39.1 : ℝ) ≤ table.upper
    rw [limits.1, limits.2]
    norm_num

theorem push_exists : ∃ y, Admissible y table.upper :=
  admissible_exists ⟨table.ordered, le_rfl⟩

theorem push_admissible (hi : y 0 = initial)
    (hy : IsSolutionOn (table.system.closedLoop fun _ ↦ table.upper) y (Icc 0 step)) :
    Admissible y table.upper :=
  admissible ⟨table.ordered, le_rfl⟩ hi hy

theorem push_initial (h : Admissible y table.upper) : accel y table.upper 0 = 12871 / 3300 := by
  rw [h.accel_initial, limits.2]
  norm_num

/-- Actual acceleration remains high even as the increasing resistance reduces it. -/
theorem push_lower (h : Admissible y table.upper) (t : ℝ) (ht : t ∈ Icc 0 step) :
    3.89 ≤ accel y table.upper t := by
  have hc := reserve h.legal
  rw [← h.start] at hc
  have hv : (y t).1 ≤ 6.4 :=
    (table.hold_bounds h.solution hc.rate (by rw [sub_zero]; exact hc.moving) t ht).2.1.trans
      (by rw [h.start]; norm_num [initial, step])
  have hr := table.resistance_mono (h.speed_pos t ht) hv
  have hm : table.mass = 1650 := rfl
  rw [accel, Model.acceleration, limits.2, hm]
  have hd : table.resistance 6.4 < 43 := by
    norm_num [Model.resistance, table, Real.sign_of_pos]
  linarith only [hr, hd]

/-- The state-dependent constant removed from the physical pointwise objective. -/
def shift (y : ℝ → ℝ × ℝ) (t : ℝ) := (table.resistance (y t).1 / table.mass) ^ 2

theorem Admissible.shift_continuous (h : Admissible y u) :
    ContinuousOn (shift y) (Icc 0 step) := by
  have e : shift y = fun t ↦ (u / table.mass - accel y u t) ^ 2 := by
    funext t
    rw [shift, accel, Model.acceleration, sub_div, sub_sub_cancel]
  rw [e]
  exact (continuousOn_const.sub h.accel_continuous).pow 2

theorem push_speed (h : Admissible y table.upper) (t : ℝ) (ht : t ∈ Icc 0 step) :
    6 + 3.89 * t ≤ (y t).1 := by
  apply sub_nonneg.mp
  refine nonneg_of_deriv_nonneg_of_neg_on
    (y := fun s ↦ (y s).1 - (6 + 3.89 * s))
    (dy := fun s ↦ accel y table.upper s - 3.89 * 1)
    (a := 0) (b := step) (by rw [h.start]; norm_num [initial]) ?_ ?_ t ht
  · intro s hs
    exact (Optimal.speed_deriv h.solution h.speed_pos s hs).sub
      (((hasDerivWithinAt_id s _).const_mul 3.89).const_add 6)
  · intro s hs _
    rw [mul_one]
    exact sub_nonneg.mpr (push_lower h s hs)

theorem shift_le (h : Admissible y table.upper) (t : ℝ) (ht : t ∈ Icc 0 step) :
    shift cruise t ≤ shift y t := by
  have h₀ : 0 < (cruise t).1 := cruise_admissible.speed_pos t ht
  have he : (cruise t).1 ≤ (y t).1 :=
    (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.89) ht.1)).trans
      (push_speed h t ht)
  exact pow_le_pow_left₀ (div_pos (table.resistance_pos h₀) table.mass_pos).le
    (div_le_div_of_nonneg_right (table.resistance_mono h₀ he) table.mass_pos.le) 2

/-- The two shifts coincide initially but strictly separate at every positive time. -/
theorem shift_lt_of_pos (h : Admissible y table.upper) (t : ℝ) (ht : t ∈ Ioc 0 step) :
    shift cruise t < shift y t := by
  have ht' := Ioc_subset_Icc_self ht
  have h₀ : 0 < (cruise t).1 := cruise_admissible.speed_pos t ht'
  have he : (cruise t).1 < (y t).1 :=
    (lt_add_of_pos_right _ (mul_pos (by norm_num : (0 : ℝ) < 3.89) ht.1)).trans_le
      (push_speed h t ht')
  have hr : table.resistance (cruise t).1 < table.resistance (y t).1 := by
    rw [← table.moving_eq h₀, ← table.moving_eq (h.speed_pos t ht')]
    exact add_lt_add_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_left he table.viscous_pos) _)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le he.le 2) table.drag_pos.le)
  exact (sq_lt_sq₀ (div_pos (table.resistance_pos h₀) table.mass_pos).le
    (div_pos (table.resistance_pos (h.speed_pos t ht')) table.mass_pos).le).mpr
      (div_lt_div_of_pos_right hr table.mass_pos)

theorem shift_lt (h : Admissible y table.upper) : shift cruise step < shift y step :=
  shift_lt_of_pos h step (right_mem_Ioc.mpr positive.2.2.2)

end
end Examples.ACCResistance.Cost
