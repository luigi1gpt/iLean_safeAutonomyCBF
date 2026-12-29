module

import all Tests.Counterexamples.VectorTrigger
import all Tests.Counterexamples.RobustVectorTrigger
import all Tests.RobustHold
import ILeanSafeAutonomyCBF.EventDriven.SampleGuard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # An early alarm on the unit hold of counterexamples 147 and 162

The accepted sample at zero covers the next sampling period (1/4) and the
switching delay (1/8). The sample at 1/4 raises an alarm and never authorizes
another period. All readings have the same nonzero bias. The old input is
certified through 3/8 inclusive, with no claim about a subsequent command.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ModelMatching
open Counterexamples.VectorTrigger Counterexamples.RobustVectorTrigger RobustHoldTests

namespace EarlyStopTests

noncomputable section

def reading (f : ℝ → ℝ) (s : ℝ) := f s + 1 / 16

theorem bias (f : ℝ → ℝ) (s : ℝ) : |f s - reading f s| = 1 / 16 := by
  rw [reading, ← sub_sub, sub_self]
  norm_num

/-- Only the sample that authorized the hold enters the coverage proof. -/
def from_zero (f : ℝ → ℝ) (h0 : f 0 = 0) (hf : ∀ t ∈ Icc (0 : ℝ) (3 / 8), |f t| ≤ 2 * t) :
    SampleGuard f (Icc 0 (3 / 8)) (1 / 4) (1 / 8) where
  samples := {0}
  readout := reading f
  d := 1 / 16
  L := 2
  step_nonneg := by norm_num
  delay_nonneg := by norm_num
  noise_nonneg := by norm_num
  growth_nonneg := by norm_num
  cover t ht := ⟨0, mem_singleton _, by norm_num, ht.1, by linarith [ht.2]⟩
  sensor s _ _ := (bias f s).le
  change s hs _ t ht _ _ := by
    obtain rfl : s = 0 := hs
    rw [h0, sub_zero, sub_zero]
    exact hf t ht

theorem accepted (f : ℝ → ℝ) (h0 : f 0 = 0) (hf : ∀ t ∈ Icc (0 : ℝ) (3 / 8), |f t| ≤ 2 * t)
    {r : ℝ} (hr : 1 ≤ r) : (from_zero f h0 hf).Strict r := by
  intro s hs _
  obtain rfl : s = 0 := hs
  change |reading f 0| < earlyThreshold r (1 / 16) 2 (1 / 4) (1 / 8)
  norm_num [reading, h0, earlyThreshold]
  linarith

theorem sampled : M.Sampled (Icc 0 (3 / 8)) (1 / 4) (1 / 8) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hz : M.e 0 i = 0 := by cases i <;> norm_num [M, x, y, coord]
    have he (t) (ht : t ∈ Icc (0 : ℝ) (3 / 8)) : |M.e t i| ≤ 2 * t := by
      cases i
      · rw [(traces t).1, abs_neg, abs_of_nonneg (sq_nonneg _)]
        nlinarith [ht.1, ht.2]
      · rw [(traces t).2.1, abs_zero]
        exact mul_nonneg (by norm_num) ht.1
    exact ⟨_, (accepted _ hz he (le_refl 1)).closed⟩
  · have hz : M.de 0 i = 0 := by
      cases i
      · rw [(traces 0).2.2.1, mul_zero]
      · exact (traces 0).2.2.2.1
    have hd (t) (ht : t ∈ Icc (0 : ℝ) (3 / 8)) : |M.de t i| ≤ 2 * t := by
      cases i
      · rw [(traces t).2.2.1, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
      · rw [(traces t).2.2.2.1, abs_zero]
        exact mul_nonneg (by norm_num) ht.1
    exact ⟨_, accepted _ hz hd (le_refl 1)⟩
  · have hs (t) : M.shift t i = t := by
      cases i
      · exact (traces t).2.2.2.2.1
      · exact (traces t).2.2.2.2.2
    have hm (t) (ht : t ∈ Icc (0 : ℝ) (3 / 8)) : |M.shift t i| ≤ 2 * t := by
      rw [hs, abs_of_nonneg ht.1]
      linarith [ht.1]
    exact ⟨_, (accepted _ (hs 0) hm (by change (1 : ℝ) ≤ 2; norm_num)).closed⟩

/-- The next reading crosses the early threshold while the true rate error
is still below the original bound. -/
theorem alarm :
    let f := fun t ↦ M.de t false
    let r := earlyThreshold (M.v false) (1 / 16) 2 (1 / 4) (1 / 8)
    r = 3 / 16 ∧ |reading f 0| = 1 / 16 ∧ |reading f 0| < r ∧
      r < |reading f (1 / 4)| ∧ |reading f (1 / 4)| = 7 / 16 ∧
      |f (1 / 4)| = 1 / 2 ∧ |f (1 / 4)| < M.v false := by
  dsimp only [reading]
  rw [(traces 0).2.2.1, (traces (1 / 4)).2.2.1]
  norm_num [earlyThreshold, M]

/-- The sampled guard and the robust row certify the entire delay interval. -/
theorem safe_until_switch : ∀ t ∈ Icc (0 : ℝ) (3 / 8),
    0 ≤ C.b (x t) ∧ 0 ≤ rate (field plant) C.b (x t) 1 + C.b (x t) := by
  have h := tight.separate.sampled_on_hold (x := x) (y := y) (a := 0) (b := 3 / 8)
    (u := u) (Δ := 1 / 4) (τ := 1 / 8) minimum_effort.2.1.ge rfl rfl both_output.1
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) start (hold _)
    (by rw [monitor_eq]; exact sampled)
  simpa only [unit_command, id_eq] using h

theorem at_switch :
    (1 / 4 : ℝ) + 1 / 8 = 3 / 8 ∧ (3 / 8 : ℝ) < 1 / 2 ∧
    M.Within (3 / 8) ∧ |M.de (3 / 8) false| = 3 / 4 ∧
    C.b (x (3 / 8)) = 15 / 64 ∧
    rate (field plant) C.b (x (3 / 8)) 1 + C.b (x (3 / 8)) = 31 / 64 := by
  refine ⟨by norm_num, by norm_num, sampled.within (by norm_num), ?_, ?_, ?_⟩
  · rw [(traces (3 / 8)).2.2.1]
    norm_num
  · norm_num [C, coord, x]
  · rw [actual_residual]
    norm_num

end

end EarlyStopTests
