module

import ILeanSafeAutonomyCBF.Learning.ScoreEvidence
import all Tests.Online
import all Tests.Counterexamples.SampledScore
import Mathlib.Tactic.NormNum

/-! # Sampled activation, actual execution and fixed weights

The second of two optimal decisions is the first tight one. A strict prefix
omits that decision, even when the state at its right endpoint is recorded.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace ScoreEvidenceTests

noncomputable section

open OnlineChecks

def two := { O 3 with steps := 2 }

theorem replay : two.Solves θ (run 3) where
  screened := screened (by norm_num : (0 : ℝ) ≤ 3)
  start := (solves (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)).start
  optimal k hk := by
    change ((O 3).problem θ ((O 3).τ.tick k, 3 - (O 3).τ.tick k)).IsOptimal (0, 0)
    rw [tick]
    change k < 2 at hk
    have same (a t : ℝ) : ((O 3).problem θ (t, a)).IsOptimal (0, 0) ↔
        ((O a).problem θ (0, a)).IsOptimal (0, 0) := by
      have sameRow (u : ℝ) (j : Unit) :
          (O 3).value θ j (t, a) u = (O a).value θ j (0, a) u := by
        cases j
        exact (row _ _ _ _).trans (row _ _ _ _).symm
      have hf (z : ℝ × ℝ) : ((O 3).problem θ (t, a)).Feasible z ↔
          ((O a).problem θ (0, a)).Feasible z := by
        rw [Online.feasible_iff, Online.feasible_iff]
        simp only [sameRow]
        rfl
      simp only [PointProblem.IsOptimal, hf]
      rfl
    rw [same]
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> apply optimal <;> norm_num
  ode _ _ t _ := by
    change HasDerivWithinAt (fun s ↦ 3 - s) (-1 + 0) _ t
    rw [add_zero]
    exact ((hasDerivAt_id' t).const_sub 3).hasDerivWithinAt

theorem first_two (k : ℕ) : two.gridValue () θ (run 3) k = 2 - (k : ℝ) * 2 := by
  change (O 3).value θ () ((O 3).τ.tick k, 3 - (O 3).τ.tick k) 0 = _
  rw [row, tick]
  ring

theorem earlier_prefix (n : ℕ) (hn : n ≤ 1) :
    ¬ ∃ d, (two.sampled () θ (run 3) n).Score d := by
  rw [Online.sampled_score_iff_optimal
    (fun k hk ↦ replay.optimal k (lt_of_lt_of_le hk (hn.trans (by decide))))]
  rintro ⟨k, hk, _, he⟩
  obtain rfl : k = 0 := by omega
  rw [first_two] at he
  norm_num at he

theorem second_hold :
    (two.sampled () θ (run 3) 2).Score 1 ∧ two.ScoredHold () θ (run 3) 1 1 := by
  have hd : (two.sampled () θ (run 3) 2).Score 1 := by
    apply Online.sampled_score_iff_first_index.mpr
    refine ⟨1, by decide, ?_, ?_, ?_⟩
    · rw [first_two]
      norm_num
    · intro i hi
      obtain rfl : i = 0 := by omega
      rw [first_two]
      norm_num
    · change 3 - (O 3).τ.tick 1 = 1
      rw [tick]
      norm_num
  obtain ⟨k, hk, he⟩ := ((Online.legalPrefix_full_iff.mpr replay).sampled_score_iff).mp hd
  have ht := he.tight
  rw [first_two] at ht
  change k < 2 at hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · norm_num at ht
  · exact ⟨hd, he⟩

end
end ScoreEvidenceTests

namespace ScoreWeightTests

open SampledScoreCounterexample

noncomputable section

def free := O.reweight 0 le_rfl

theorem free_optimal : (free.problem () (0, 1)).IsOptimal (0, 1) := by
  refine ⟨(feasible_iff 0 1).mpr (by norm_num), ?_⟩
  intro z _
  change ‖(0 : ℝ)‖ ^ 2 + 0 * 1 ^ 2 ≤ ‖z.1‖ ^ 2 + 0 * z.2 ^ 2
  simpa using sq_nonneg ‖z.1‖

/-- Changing only the penalty can move the optimal input as well as the slack. -/
theorem different_decisions :
    (free.problem () (0, 1)).feasibleSet = Q.feasibleSet ∧
    (free.problem () (0, 1)).IsOptimal (0, 1) ∧ ¬ Q.IsOptimal (0, 1) ∧
    Q.IsOptimal (-2 / 5, 1 / 5) ∧ ¬ (free.problem () (0, 1)).IsOptimal (-2 / 5, 1 / 5) := by
  refine ⟨Online.reweight_feasibleSet le_rfl, free_optimal, ?_, optimum, ?_⟩
  · intro h
    have := (SampledScoreCounterexample.unique h).1
    norm_num at this
  · intro h
    have := h.2 _ free_optimal.1
    change ‖(-2 / 5 : ℝ)‖ ^ 2 + 0 * (1 / 5) ^ 2 ≤ ‖(0 : ℝ)‖ ^ 2 + 0 * 1 ^ 2 at this
    norm_num [Real.norm_eq_abs] at this

theorem slack_comparison :
    ((-2 / 5, 1 / 5) : ℝ × ℝ).2 ^ 2 ≤ ((0, 1) : ℝ × ℝ).2 ^ 2 :=
  Online.reweight_optimal_slack_sq_le (O := free) (w := 1) zero_le_one
    zero_lt_one free_optimal optimum

theorem difference (z : ℝ × ℝ) :
    (free.problem () (0, 1)).cost z - Q.cost z = (0 - 1) * z.2 ^ 2 :=
  Online.reweight_cost_sub (O := O) (p := ()) (y := (0, 1)) (z := z) (w := 0) le_rfl

end
end ScoreWeightTests
