module

public import Examples.RobotDiskPair
public import Examples.RobotDiskOCP
public import Examples.RobotDiskGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A six-second physical plan on the perpendicular bisector of the two disks

Use the last part of the axial brake, beginning one second into the maneuver.
Rotate the displacement through π/4 and keep the heading fixed. Both disks
attain the same strictly positive minimum clearance when the vehicle stops.
-/

open Set SafeAutonomyCBF

namespace Examples.RobotDisks.Pair

@[expose] public noncomputable section

/-- Longitudinal displacement measured from the new start. -/
def travel (t : ℝ) := brakeX (t + 1) - 13.75

def brakePath (t : ℝ) : State :=
  (23.5 + travel t * Real.cos (Real.pi / 4), 20.5 + travel t * Real.sin (Real.pi / 4),
    Real.pi / 4, brakeSpeed (t + 1))

def control (t : ℝ) : Input := brakeInput (t + 1)

theorem control_continuous : Continuous control :=
  brakeInput_continuous.comp (continuous_id'.add continuous_const)

theorem travel_zero : travel 0 = 0 := by
  norm_num [travel, brakeX, remaining, max_def]

theorem brake_start : brakePath 0 = start := by
  norm_num [brakePath, start, travel_zero, (braking_full (t := 1) (by norm_num)).2]

/-- The original solution gives derivatives at the two release switches.
Outside its six-second interval the same formulas are locally constant. -/
private theorem axial_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt brakeX (brakeSpeed s) s ∧ HasDerivAt brakeSpeed (brakeAccel s) s := by
  rcases lt_or_ge s 6 with hu | hu
  · have h := (braking_solution s ⟨hs.le, hu.le⟩).hasDerivAt (Icc_mem_nhds hs hu)
    rw [ControlAffineSystem.closedLoop, dynamics] at h
    have hd : HasDerivAt braking (brakeSpeed s, 0, 0, brakeAccel s) s := by
      simpa only [flow, braking, axis, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] using! h
    have hx := (hasFDerivAt_fst (p := braking s) (𝕜 := ℝ)).comp_hasDerivAt s hd
    have hv := (hasFDerivAt_snd (p := braking s) (𝕜 := ℝ)).snd.snd.comp_hasDerivAt s hd
    exact ⟨hx, hv⟩
  · have h : 3.5 < s := by linarith
    rw [(braking_stopped h.le).1, (braking_stopped h.le).2.1]
    exact ⟨(hasDerivAt_const s (12.5 + 109 / 48)).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ ht ↦ (braking_stopped (le_of_lt ht)).2.2),
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        ((lt_mem_nhds h).mono fun _ ht ↦ (braking_stopped (le_of_lt ht)).2.1)⟩

theorem travel_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt travel (brakeSpeed (t + 1)) t := by
  have hp := (axial_deriv (s := t + 1) (by linarith)).1
  simpa only [Function.comp_def, mul_one] using!
    (hp.comp t ((hasDerivAt_id' t).add_const 1)).sub_const 13.75

theorem brake_solution :
    IsSolutionOn (S.closedLoop fun q ↦ control q.1) brakePath (Icc 0 6) := by
  intro t ht
  rw [ControlAffineSystem.closedLoop, dynamics]
  have hp := travel_deriv ht.1
  have h := (axial_deriv (s := t + 1) (by linarith [ht.1])).2
  have hv : HasDerivAt (fun r ↦ brakeSpeed (r + 1)) (brakeAccel (t + 1)) t := by
    simpa only [Function.comp_def, mul_one] using h.comp t ((hasDerivAt_id' t).add_const 1)
  exact (((hp.mul_const (Real.cos (Real.pi / 4))).const_add 23.5).prodMk
    (((hp.mul_const (Real.sin (Real.pi / 4))).const_add 20.5).prodMk
      ((hasDerivAt_const t (Real.pi / 4)).prodMk hv))).hasDerivWithinAt

theorem brake_bounds {t : ℝ} (ht : 0 ≤ t) :
    brakeAccel (t + 1) ∈ Icc (-0.5) 0 ∧ brakeSpeed (t + 1) ∈ Icc 0 1 := by
  rcases le_total (t + 1) 2.5 with hl | hl
  · rw [(braking_full hl).1, (braking_full hl).2]
    exact ⟨by norm_num, by constructor <;> linarith⟩
  rcases le_total (t + 1) 3.5 with hu | hu
  · obtain ⟨ha, hv⟩ := braking_release ⟨hl, hu⟩
    rw [ha, hv]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu) (show 3.5 - (t + 1) ≤ 1 by linarith) 2
    exact ⟨by constructor <;> linarith, by constructor <;> linarith [sq_nonneg (3.5 - (t + 1))]⟩
  · norm_num [(braking_stopped hu).1, (braking_stopped hu).2.1]

theorem travel_mono : MonotoneOn travel (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t ↦ brakeSpeed (t + 1))
  · exact fun _ ht ↦ (travel_deriv ht).continuousAt.continuousWithinAt
  · exact fun _ ht ↦ (travel_deriv (interior_subset ht)).hasDerivWithinAt
  · exact fun _ ht ↦ (brake_bounds (interior_subset ht)).2.1

theorem travel_bounds {t : ℝ} (ht : 0 ≤ t) : travel t ∈ Icc (0 : ℝ) (49 / 48) := by
  refine ⟨travel_zero ▸ travel_mono self_mem_Ici ht ht, ?_⟩
  unfold travel
  linarith [brakeX_bound (t + 1)]

theorem stopped {t : ℝ} (ht : 2.5 ≤ t) :
    travel t = 49 / 48 ∧ (brakePath t).2.2.2 = 0 ∧ control t = 0 := by
  obtain ⟨ha, hv, hp⟩ := braking_stopped (t := t + 1) (by linarith)
  refine ⟨by rw [travel, hp]; norm_num, hv, ?_⟩
  ext i
  fin_cases i
  · rfl
  · exact ha

/-- The perpendicular distance to each center is 9/√2. The position
along the bisector is still 3√2 − travel away from the midpoint. -/
theorem brake_distance (j : Bool) (t : ℝ) :
    distSq j (brakePath t) = 81 / 2 + (3 * Real.sqrt 2 - travel t) ^ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  cases j <;> norm_num [distSq, brakePath, center, Real.cos_pi_div_four,
    Real.sin_pi_div_four] <;> linear_combination (travel t ^ 2 / 2 - 9) * hs

def minClearance : ℝ := Real.sqrt (81 / 2 + (3 * Real.sqrt 2 - 49 / 48) ^ 2) - 7

private theorem sqrt_two_lower : 1.41421 < Real.sqrt 2 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

theorem minClearance_pos : 0.133 < minClearance := by
  rw [minClearance, lt_sub_iff_add_lt]
  apply Real.lt_sqrt_of_sq_lt
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 * 1.41421 - 49 / 48)
    (show 3 * 1.41421 - 49 / 48 ≤ 3 * Real.sqrt 2 - 49 / 48 by
      linarith [sqrt_two_lower]) 2
  linarith

private theorem brake_margin (j : Bool) (t : ℝ) :
    b j (brakePath t) = Real.sqrt (81 / 2 + (3 * Real.sqrt 2 - travel t) ^ 2) - 7 := by
  rw [← brake_distance j]
  simp only [b, Unicycle.margin, geo, Unicycle.radius, Unicycle.X, Unicycle.Y, distSq, sq]

theorem brake_clearance (j : Bool) {t : ℝ} (ht : 0 ≤ t) :
    minClearance ≤ b j (brakePath t) := by
  rw [brake_margin, minClearance]
  refine sub_le_sub ?_ le_rfl
  exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (by linarith [sqrt_two_lower])
    (sub_le_sub_left (travel_bounds ht).2 (3 * Real.sqrt 2)) 2) _)

/-- Both bounds are attained simultaneously, including at the terminal time. -/
theorem closest (j : Bool) {t : ℝ} (ht : 2.5 ≤ t) :
    b j (brakePath t) = minClearance := by
  rw [brake_margin, (stopped ht).1, minClearance]

theorem brake_admissible {t : ℝ} (ht : 0 ≤ t) :
    control t ∈ S.inputs ∧ Safe (brakePath t) := by
  obtain ⟨ha, hv⟩ := brake_bounds ht
  have h : 0 ≤ minClearance := le_trans (by norm_num) minClearance_pos.le
  refine ⟨(inputs _).mpr ⟨?_, ha.1, ha.2.trans (by norm_num)⟩,
    fun j ↦ h.trans (brake_clearance j ht), hv.1, hv.2.trans (by norm_num)⟩
  change (-0.2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.2
  norm_num

/-- This is a physical witness with continuous braking and a six-second
horizon. The terminal penalty does not prescribe arrival at the goal. -/
theorem feasible : FeasibleStart start :=
  ⟨brakePath, control, brake_start, brake_solution, fun _ ht ↦ brake_admissible ht.1⟩

end
end Examples.RobotDisks.Pair
