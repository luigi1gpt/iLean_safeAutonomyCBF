module

import all Tests.Counterexamples.RobotHorizon
import Examples.RobotDiskGeometry
import Examples.RobotDiskOCP
import ILeanSafeAutonomyCBF.Learning.Horizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.2.6. Feasible starts and the two-disk horizon

Counterexample 97 supplies the decisions and exact holds. Check the physical
domain independently, identify the first hold with a safe braking maneuver
and use sampled progress to certify a waypoint on the successful replay.
-/

open Set SafeAutonomyCBF.Learning Examples.RobotDisks
open RobotHorizonCounterexample (bad_one bad_no_two bad_replay bad_optimal_iff
  first_hold_unique second_max good_sixty solves)

namespace RobotComposite

noncomputable section

/-- Both rows remain active in the comparison. The obstruction appears at
the second decision, so every positive 60-decision replay there is excluded. -/
theorem composite {D : Set State} (hd : ∀ z ∈ D, FeasibleStart z)
    (hg : good ∈ D) (hb : bad ∈ D) : O.IrregularOn () FeasibleStart D :=
  Online.irregularOn_of_prefix hd hg hb good_sixty (by decide) (show 2 ≤ 60 by decide) bad_no_two

theorem pair_irregular : O.IrregularOn () FeasibleStart {good, bad} := by
  refine composite ?_ (by simp) (by simp)
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact good_feasible
  · exact (Set.mem_singleton_iff.mp hz).symm ▸ bad_feasible

theorem physical_irregular : O.IrregularOn () FeasibleStart {z | FeasibleStart z} :=
  composite (fun _ hz ↦ hz) good_feasible bad_feasible

/-- The near disk by itself also meets the original single-row test on
the same domain of physically feasible starts. -/
theorem original_irregular : O.IsIrregularObstacle () false {z | FeasibleStart z} :=
  RobotHorizonCounterexample.irregular good_feasible bad_feasible

theorem isolated_irregular :
    (O.isolated false).IrregularOn () FeasibleStart {z | FeasibleStart z} :=
  Online.isolated_irregularOn_iff.mpr ⟨fun _ hz ↦ hz, original_irregular⟩

theorem depth_iff (n : ℕ) :
    O.LabelDepth () false {z | FeasibleStart z} n ↔ 1 < n := by
  have h := (Online.irregular_iff_not_regular ⟨good, good_feasible⟩
    (show 0 < O.steps by decide)).mp original_irregular
  simp only [Online.LabelDepth, h, false_and, false_or, original_irregular, true_and]

/-- A single decision gives the same positive answer for these two starts.
Every tested depth from two through sixty separates them. -/
theorem horizon_split (n : ℕ) (hn : 0 < n) (hle : n ≤ 60) :
    O.HasQPPath () n good ∧ (O.HasQPPath () n bad ↔ n = 1) := by
  refine ⟨good_sixty.prefix hn hle, ?_, fun he ↦ he.symm ▸ bad_one⟩
  intro hp
  by_contra h
  exact bad_no_two (hp.prefix (by decide) (by omega))

private theorem first_time : O.τ.tick 1 = 0.1 := by norm_num [tick]

/-- Every optimal first hold at the near start coincides with the physical
braking witness, including its endpoint and the applied control. -/
theorem physical_prefix {r : Trial State Input} (h : O.ReplaysTo () bad r 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 0.1) :
    r.x t = braking t ∧ (r.z 0).1 = brakeInput t := by
  have hl : t ≤ 2.5 := by linarith [ht.2]
  have hu : t ≤ 3.5 := by linarith [ht.2]
  constructor
  · have hi : t ∈ Icc (O.τ.tick 0) (O.τ.tick 1) := by
      rw [first_time, tick, Nat.cast_zero, zero_div]
      exact ht
    rw [first_hold_unique h hi, braking, (braking_full hl).2]
    simp only [RobotHorizonCounterexample.braking, brakeX, remaining,
      max_eq_left (sub_nonneg.mpr hl), max_eq_left (sub_nonneg.mpr hu)]
    congr 1 <;> ring
  · have ho := h.optimal 0 (by decide)
    rw [h.start, bad_optimal_iff] at ho
    rw [ho, brakeInput, (braking_full hl).1]
    rfl

/-- At the second decision the physical continuation satisfies every
state and input bound, yet the largest near-row value is strictly negative. -/
theorem failure_at_safe_state :
    (∀ t ∈ Icc (0 : ℝ) 0.1, (RobotHorizonCounterexample.braking.x t = braking t)) ∧
    brakeInput 0.1 ∈ S.inputs ∧ Safe (braking 0.1) ∧
    IsGreatest (O.value () false (0.1, braking 0.1) '' S.inputs) (-19 / 400) ∧
    ¬ (O.problem () (0.1, braking 0.1)).IsFeasible := by
  have hm := second_max
  rw [first_time, (physical_prefix bad_replay 0.1 (by norm_num)).1] at hm
  obtain ⟨hi, hs⟩ := braking_admissible 0.1 (by norm_num)
  refine ⟨fun t ht ↦ (physical_prefix bad_replay t ht).1, hi, hs, hm, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨hu, hr, _⟩ := Online.feasible_iff.mp hz
  exact (by norm_num : ¬ (0 : ℝ) ≤ -19 / 400) ((hr false).trans (hm.2 ⟨_, hu, rfl⟩))

/-- An x-coordinate increment before reaching a waypoint gives a progress
budget. The extra δ covers a final step that may overshoot the waypoint. -/
theorem hits_waypoint {x : State} {r : Trial State Input} {n : ℕ} {L δ : ℝ}
    (h : O.Window () none x r n) (hδ : 0 < δ)
    (hb : max 0 (L + δ - x.1) < n * δ)
    (hs : ∀ i < n, (r.x (O.τ.tick i)).1 < L →
      (r.x (O.τ.tick i)).1 + δ ≤ (r.x (O.τ.tick (i + 1))).1) :
    ∃ i ≤ n, L ≤ (r.x (O.τ.tick i)).1 := by
  apply h.hits_of_progress (D := {z | L ≤ z.1}) (V := fun z ↦ max 0 (L + δ - z.1))
    hδ ((div_lt_iff₀ hδ).mpr hb) (le_max_left _ _)
  intro i hi hpre
  have hlt : (r.x (O.τ.tick i)).1 < L := lt_of_not_ge hpre
  apply le_trans _ (le_max_right _ _)
  rw [← le_sub_iff_add_le, max_le_iff]
  constructor <;> linarith [hs i hi hlt]

/-- The full sixty holds are safe and reach the waypoint x ≥ 9. The true
goal at x = 45 remains outside this six-second cruise. -/
theorem cruise_progress :
    O.Safe cruise ∧ (∃ i ≤ 60, 9 ≤ (cruise.x (O.τ.tick i)).1) ∧
    ∀ t ∈ Icc (0 : ℝ) 6, (cruise.x t).1 < 45 := by
  refine ⟨covered, hits_waypoint (δ := 0.15) solves.window (by norm_num) ?_ ?_, ?_⟩
  · norm_num [O, good, axis, max_def]
  · intro i _ _
    simp only [cruise, straight, axis, tick, Nat.cast_add, Nat.cast_one]
    linarith
  · intro t ht
    change 1 + 1.5 * t < 45
    linarith [ht.2]

theorem cruise_waypoint_iff (i : ℕ) : 9 ≤ (cruise.x (O.τ.tick i)).1 ↔ 54 ≤ i := by
  simp only [cruise, straight, axis, tick]
  constructor
  · intro h
    by_contra! hno
    have hu : (i : ℝ) ≤ 53 := by exact_mod_cast (show i ≤ 53 by omega)
    linarith
  · intro h
    have hl : (54 : ℝ) ≤ i := by exact_mod_cast h
    linarith

end
end RobotComposite
