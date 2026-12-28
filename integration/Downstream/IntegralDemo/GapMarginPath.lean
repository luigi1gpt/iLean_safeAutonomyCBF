module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A genuine change of force on the last 20 Hz ACC hold

The resistance is constant at three on both sides. The physical input
gain is 19/20 and the additive acceleration is 3/20. At command three
the physical and model accelerations both vanish. At command 7/2 they
are 19/40 and 1/2 respectively. Read the old command at contact.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap SafeAutonomyCBF.SampledData

namespace IntegralDemo.GapMargin

noncomputable section

def clock := Schedule.periodic 0 (1 / 20) (by norm_num)

theorem period (i : ℕ) : clock.tick (i + 1) = clock.tick i + 1 / 20 := by
  simp [clock, Schedule.periodic, add_mul]

theorem tick_nonneg (i : ℕ) : 0 ≤ clock.tick i := by
  simp only [clock, Schedule.periodic]
  positivity

def A : Gap.Model := ⟨1, by norm_num, fun _ ↦ 3, 2, 0, 0⟩

def data (v : ℝ) : GapReset.Data :=
  ⟨1, by norm_num, 2, v, 3 / 20, 0, 19 / 20, 0, fun _ ↦ 3, A.drag⟩

def speed (a t : ℝ) := 1 + 19 / 40 * (t - a)
def steady (t : ℝ) : Reading := ⟨1, 5 + t, 0, 0, 0⟩
def drift (a t : ℝ) : Reading :=
  ⟨1 + (t - a) / 2, 5 + t - (t - a) ^ 2 / 4, (t - a) ^ 2 / 80, (t - a) / 40, 1 / 40⟩

theorem steady_run (T : Set ℝ) : Follows A 3 steady T := by
  constructor <;> intro t _
  · norm_num [steady, A, Gap.Model.speedDrift]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · norm_num [steady, A]
    exact ((hasDerivAt_id' t).const_add 5).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

theorem drift_run (a : ℝ) (T : Set ℝ) : Follows A (7 / 2) (drift a) T := by
  constructor <;> intro t _
  · convert! (((hasDerivAt_id' t).sub_const a).div_const 2).const_add
        (1 : ℝ) |>.hasDerivWithinAt (s := T) using 1
    norm_num [A, Gap.Model.speedDrift]
  · have h := ((hasDerivAt_id' t).const_add 5).sub
      ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 4)
    convert! h.hasDerivWithinAt (s := T) using 1
    simp [drift, A]
    ring
  · have h := (((hasDerivAt_id' t).sub_const a).pow 2).div_const 80
    convert! h.hasDerivWithinAt (s := T) using 1
    simp [drift]
    ring
  · exact (((hasDerivAt_id' t).sub_const a).div_const 40).hasDerivWithinAt

theorem physical_steady (t : ℝ) :
    HasDerivAt (fun _ ↦ (1 : ℝ)) (3 / 20 + 19 / 20 * 3 - 3) t ∧
    HasDerivAt (fun s ↦ (steady s).gap) (2 - 1) t ∧
    (data 1).sample 1 (0, 0) 3 = (0, 0) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
    exact hasDerivAt_const _ _
  · norm_num [Reading.gap, steady]
    exact (hasDerivAt_id' t).const_add 5
  · norm_num [data, A, GapReset.Data.sample]

theorem physical_drift (a t : ℝ) :
    HasDerivAt (speed a) (3 / 20 + 19 / 20 * (7 / 2) - 3) t ∧
    HasDerivAt (fun s ↦ (drift a s).gap) (2 - speed a t) t ∧
    (data (speed a t)).sample (drift a t).v (0, 0) (7 / 2) =
      ((drift a t).r, (drift a t).d) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' t).sub_const a).const_mul ((19 : ℝ) / 40)).const_add 1
    convert! h using 1
    norm_num
  · have h := ((drift_run a univ).gap_deriv (mem_univ t)).hasDerivAt Filter.univ_mem
    convert! h using 1
    simp [Gap.Model.rate, drift, speed, A]
    ring
  · simp [data, GapReset.Data.sample, drift, speed, A]
    constructor <;> ring

def v₁ := (819 : ℝ) / 800
def x₁ (a : ℝ) := 5 + (a + 1 / 20) - (19 : ℝ) / 32000
def q₁ := (781 : ℝ) / 800

theorem endpoint (a : ℝ) :
    speed a (a + 1 / 20) = v₁ ∧
    (drift a (a + 1 / 20)).gap = x₁ a ∧
    A.rate (drift a (a + 1 / 20)) = q₁ ∧
    (drift a (a + 1 / 20)).r = 1 / 800 ∧ (drift a (a + 1 / 20)).d = 1 / 40 := by
  simp [speed, v₁, Reading.gap, drift, x₁, Gap.Model.rate, A, q₁]
  norm_num
  ring

/-- All innovations through event k use the pre-switch force 3.
The one nonzero innovation is evaluated at the end of the last hold. -/
def sample (k i : ℕ) : ℝ × ℝ :=
  if i ≤ k then (data 1).sample 1 (0, 0) 3
  else (data v₁).sample (drift (clock.tick k) (clock.tick (k + 1))).v (0, 0) (7 / 2)

theorem zero_sum {k i : ℕ} (hi : i ≤ k) : driftSum (sample k) i = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [sample, ite_eq_left (show j ≤ k by omega)]
  exact (physical_steady 0).2.2

theorem start_after_jump (k : ℕ) :
    (data 1).sample 1 (GapReset.update 0 (driftSum (sample k) k)) (7 / 2) =
      ((drift (clock.tick k) (clock.tick k)).r, (drift (clock.tick k) (clock.tick k)).d) := by
  rw [zero_sum le_rfl]
  norm_num [data, A, GapReset.Data.sample, GapReset.update, drift]

theorem final_sum (k : ℕ) :
    driftSum (sample k) (k + 1) = (1 / 800, 1 / 40) := by
  rw [driftSum, Finset.sum_range_succ]
  have h := zero_sum (k := k) (i := k) le_rfl
  unfold driftSum at h
  rw [h, zero_add, sample, ite_eq_right (by omega : ¬ k + 1 ≤ k), period]
  norm_num [data, GapReset.Data.sample, drift, v₁, A]

theorem final_update (k : ℕ) :
    GapReset.update 0 (driftSum (sample k) (k + 1)) = (-(1 / 40), 1 / 800) := by
  rw [final_sum]
  norm_num [GapReset.update]

end

end IntegralDemo.GapMargin
