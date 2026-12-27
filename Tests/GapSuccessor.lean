module

import Examples.UnknownACC
import ILeanSafeAutonomyCBF.EventDriven.GapHold
import ILeanSafeAutonomyCBF.EventDriven.GapReset
import ILeanSafeAutonomyCBF.EventDriven.Trigger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One safe optimal hold can end with an infeasible full-box QP

This boundary regression uses deliberately weak brakes. The conclusion
concerns the independent uncertainty box of §7.3, even with exact sensing.
It does not assert physical impossibility or reproduce Figure 7.2.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven.Gap Examples.UnknownACC
open Examples.ACC (gap)

namespace GapSuccessor

noncomputable section

def car : Examples.ACCResistance.Model where
  mass := 1000
  vp := 1
  l₀ := 1
  gravity := 10
  cd := 1 / 1000
  ca := 1 / 1000
  f₀ := 2
  f₁ := 1 / 2
  f₂ := 1
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

def estimate := nominal car 1 1 1 (by norm_num) (by norm_num) (by norm_num)
def A : Gap.Model := ⟨car.mass, car.mass_pos, estimate.resistance, car.vp, 0, 0⟩
def B (b : ℝ) : Box := ⟨2, b, 1/20, 1/20, 1/20, 1/20, 1/20, by norm_num⟩

theorem vertex (b : ℝ) : Minimum A (B b) (41/20) := by
  have h := quadratic_minimum (A := A) (B := B b) (c₀ := 1) (c₁ := 1) (c₂ := 1)
    (by norm_num) (fun v hv ↦ by
      have hl : 2 - 1 / 20 ≤ v := hv.1
      change estimate.resistance v = _
      rw [← estimate.moving_eq (by linarith)]
      rfl)
  convert h using 1
  norm_num [A, B, car, max_def, min_def]

def Q (b : ℝ) : Decision :=
  ⟨A, B b, 41/20, vertex b, -10, 10, by norm_num, 7, 2, 1, by norm_num, 1, by norm_num⟩

/-- Threshold for the balanced force seven. The gap variable is clearance. -/
def b₀ : ℝ := 939899 / 400000

theorem corner (b u : ℝ) :
    A.row ((B b).corner (41 / 20)) u = b - b₀ + (7 - u) / 1000 := by
  norm_num [A, B, Gap.Model.row, Gap.Model.second, Gap.Model.rate, Reading.gap,
    Box.corner, estimate, nominal, car, Examples.ACCResistance.Model.resistance,
    Real.sign_of_pos, b₀]
  ring

theorem feasible (b : ℝ) : (Q b).qp.IsFeasible ↔ 933099 / 400000 ≤ b := by
  rw [Decision.feasible_iff]
  change 0 ≤ A.row ((B b).corner (41 / 20)) (-10) ↔ _
  rw [corner, b₀]
  constructor <;> intro h <;> linarith

/-- At equality the best force lies on the active robust upper bound. -/
theorem optimal (b : ℝ) : (Q b).qp.IsOptimal (7, 0) ↔ b₀ ≤ b := by
  have hh : (7 : ℝ) ∈ (Q b).qp.hard ↔ b₀ ≤ b := by
    rw [Decision.hard_iff, (Q b).minimum.robust_iff]
    change (7 : ℝ) ∈ Icc (-10) 10 ∧ 0 ≤ A.row ((B b).corner (41 / 20)) 7 ↔ _
    rw [corner]
    norm_num
  refine ⟨fun h ↦ hh.mp h.1.1, fun hb ↦ ?_⟩
  refine ⟨⟨hh.mpr hb, by norm_num [Q, Decision.qp, B]⟩, fun z _ ↦ ?_⟩
  norm_num [PointProblem.cost, Q, Decision.qp, A, car]
  positivity

theorem attained :
    (Q b₀).qp.IsOptimal (7, 0) ∧ (Q b₀).qp.cost (7, 0) = 0 ∧
      (Q b₀).qp.HasUniqueOptimum ∧ (Q b₀).cap = 7 := by
  have h := (optimal b₀).mpr le_rfl
  refine ⟨h, by norm_num [Q, Decision.qp, PointProblem.cost],
    (Q b₀).unique_iff.mpr ⟨_, h.1⟩, ?_⟩
  change A.row ((B b₀).corner (41 / 20)) 0 * 1000 = 7
  rw [corner]
  ring

def T := Icc (0 : ℝ) (1/20)
def path (t : ℝ) : ℝ × ℝ := (2, 1 + b₀ - t)
def obs (t : ℝ) : Reading := ⟨2, b₀ - t, 0, 0, 0⟩

/-- Two different drag laws agree at speed two. The same command drives
the physical system and the adaptive model on this entire closed hold. -/
theorem run :
    IsJointRunOn (plant car 0 0 1) (model estimate 0 0) (fun _ ↦ 7) path path T := by
  have hd (t : ℝ) : HasDerivWithinAt path (0, -1) T t :=
    ((hasDerivAt_const t (2 : ℝ)).prodMk
      ((hasDerivAt_id' t).const_sub (1 + b₀))).hasDerivWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    rw [force]
    norm_num [estimate, nominal, car]
  · intro t _
    change HasDerivWithinAt path (plant car 0 0 1 (path t) 7) _ _
    have h : plant car 0 0 1 (path t) 7 = (0, -1) := by
      norm_num [plant, car, path, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
    rw [h]
    exact hd t
  · intro t _
    change HasDerivWithinAt path (field (model estimate 0 0) (path t) 7) _ _
    rw [model_dynamics _ _ _ (show 0 < (path t).1 by norm_num [path])]
    have h : adaptive estimate 0 0 (path t) 7 = (0, -1) := by
      norm_num [adaptive, estimate, nominal, car, path,
        Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
    rw [h]
    exact hd t

theorem physical (t : ℝ) :
    (obs t).gap = gap car.l₀ (path t) ∧
    A.rate (obs t) = (plant car 0 0 1 (path t) 7).2 ∧ A.rate (obs t) = -1 := by
  norm_num [obs, A, Gap.Model.rate, Reading.gap, plant, car, path, gap]
  ring

theorem follows : Follows A 7 obs T := by
  constructor <;> intro t _
  · norm_num [obs, A, Gap.Model.speedDrift, estimate, nominal, car,
      Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · norm_num [obs, A, car]
    exact ((hasDerivAt_id' t).const_sub b₀).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

def guard : Guard (B b₀) obs T where
  samples := {0}
  δ := 1/20
  measured s := (B b₀).signal (obs s)
  noise _ := 0
  L i := match i with
    | .distance => 1
    | _ => 0
  growth i := by cases i <;> norm_num
  cover t ht := ⟨0, rfl, by norm_num [T], ht.1, by simpa using ht.2⟩
  sensor _ _ _ _ := by simp
  change s _ _ t _ hst _ i := by
    cases i
    case distance =>
      change |b₀ - t - b₀ - (b₀ - s - b₀)| ≤ 1 * (t - s)
      rw [abs_of_nonpos (by linarith)]
      linarith
    all_goals simp [Box.signal, obs, B]
  buffer s hs _ i := by
    obtain rfl : s = 0 := hs
    cases i <;> norm_num [Box.signal, Box.radius, obs, B]

def hit (t : ℝ) : Prop :=
  ∃ i : Channel, |(B b₀).signal (obs t) i| = (B b₀).radius i

theorem first : FirstAfter hit 0 (1 / 20) := by
  refine ⟨by norm_num, ⟨.distance, ?_⟩, ?_⟩
  · norm_num [Box.signal, Box.radius, obs, B]
  · rintro t ht ⟨i, hi⟩
    cases i <;> norm_num [Box.signal, Box.radius, obs, B, abs_of_pos ht.1] at hi
    exact ht.2.ne hi

theorem safe_hold :
    ∀ t ∈ T, (B b₀).Contains (obs t) ∧ 0 ≤ gap car.l₀ (path t) ∧
      0 ≤ -1 + gap car.l₀ (path t) := by
  have hs := Decision.safe_hold (Q := Q b₀) guard follows attained.1.1.1
    (by norm_num [obs, b₀, Reading.gap])
    (by norm_num [Q, obs, b₀, A, Gap.Model.rate, Reading.gap, car])
  intro t ht
  refine ⟨guard.contains ht, ?_⟩
  rw [← (physical t).1, ← (physical t).2.2]
  exact hs t ht

/-- The offsets really do stay at zero after the first contact. No jump
in the estimated speed or gain mismatch can explain the lost feasibility. -/
def sensor : GapReset.Data :=
  ⟨car.mass, car.mass_pos, car.vp, 2, 0, 0, 1, 0, car.resistance, estimate.resistance⟩

theorem synced (u : ℝ) :
    sensor.sample 2 0 7 = 0 ∧
    sensor.sample 2 (GapReset.update 0 (sensor.sample 2 0 7)) u = 0 := by
  have hz : sensor.sample 2 0 7 = 0 := by
    apply Prod.ext <;> norm_num [sensor, GapReset.Data.sample, estimate, nominal,
      car, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
  refine ⟨hz, ?_⟩
  change sensor.sample sensor.v (GapReset.update 0 (sensor.sample 2 0 7)) u = 0
  rw [sensor.increment]
  simp [sensor, GapReset.Data.mismatch]

theorem successor_iff (b : ℝ) :
    (Q (b - 1/20)).qp.IsFeasible ↔ b₀ + 33/1000 ≤ b := by
  rw [feasible, b₀]
  constructor <;> intro h <;> linarith

/-- Recenter at the actual physical clearance, keeping all five radii.
Even maximal braking misses the new robust row by 33/1000. -/
theorem successor :
    let b := gap car.l₀ (path (1/20))
    A.row ((B b).corner (41/20)) (-10) = -(33/1000) ∧ (Q b).cap = -43 ∧
    ¬ (Q b).qp.IsFeasible ∧ ¬ ∃ C, (Q b).Reserve b (-1) C := by
  dsimp only
  have hb : gap car.l₀ (path (1/20)) = b₀ - 1 / 20 := by
    change 1 + b₀ - 1 / 20 - 1 = _
    ring
  rw [hb]
  have hf : ¬ (Q (b₀ - 1/20)).qp.IsFeasible := by
    rw [successor_iff]
    linarith
  refine ⟨by rw [corner]; ring, ?_, hf, ?_⟩
  · change A.row ((B (b₀ - 1/20)).corner (41/20)) 0 * 1000 = -43
    rw [corner]
    ring
  · rintro ⟨C, hC⟩
    exact hf (hC.feasible (by norm_num [b₀]))

/-- The first optimization loses the successor even though it is unique,
the sampled guard is certified, and the complete first hold is safe. -/
theorem regression :
    (Q b₀).qp.IsOptimal (7, 0) ∧ (Q b₀).qp.HasUniqueOptimum ∧
    FirstAfter hit 0 (1/20) ∧
    (∀ t ∈ T, (B b₀).Contains (obs t) ∧ 0 ≤ gap car.l₀ (path t) ∧
      0 ≤ -1 + gap car.l₀ (path t)) ∧
    ¬ (Q (gap car.l₀ (path (1/20)))).qp.IsFeasible :=
  ⟨attained.1, attained.2.2.1, first, safe_hold, successor.2.2.1⟩

end
end GapSuccessor
