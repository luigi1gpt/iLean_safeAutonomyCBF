module

import Examples.RobotDiskPairBrake
import Examples.RobotDiskPairQP
import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import all Tests.RobotRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 114. Neither disk is infeasible in isolation

The same physical start passes all initial levels and admits the six-second
maneuver. The two real point problems separately have minimizers, yet the
very first simultaneous QP has no feasible pair, with or without a model.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open Examples.RobotDisks Examples.RobotDisks.Pair

namespace RobotDiskPairCounterexample

noncomputable section

/-- Attainment for the isolated QP also gives an actual one-call positive label. -/
theorem single_label (j : Bool) :
    (O.isolated j).feedbackLabel () 1 none start 1 1 := by
  obtain ⟨z, hz⟩ := isolated_optimum j (O.τ.tick 0)
  exact Online.feedbackLabel_one_iff.mpr ⟨rfl, .inl ⟨rfl, z, hz.1⟩⟩

/-- Extra learned hard rows cannot rescue the original infeasibility. -/
theorem no_feedback (old : Option (StateClassifier State Bool)) (t : ℝ) :
    ¬ (O.feedbackProblem () old (t, start)).IsFeasible := by
  cases old with
  | none => exact infeasible t
  | some C =>
    rintro ⟨z, hz⟩
    exact infeasible t ⟨z, (Online.augmented_feasible_iff.mp hz).1⟩

/-- Before screening, every positive replay depth has exactly one possible
verdict and call count. A zero budget has no verdict. -/
theorem label_iff (old : Option (StateClassifier State Bool)) (n : ℕ) (ℓ : ℤ) (q : ℕ) :
    O.feedbackLabel () n old start ℓ q ↔ 0 < n ∧ ℓ = -1 ∧ q = 1 := by
  constructor
  · rintro ⟨k, hk, rfl, r, hs, ho, _, hv⟩
    have hf : ¬ (O.feedbackProblem () old (O.τ.tick 0, r.x (O.τ.tick 0))).IsFeasible := by
      rw [hs]
      exact no_feedback old _
    have hk0 : k = 0 := by
      by_contra h
      exact hf ⟨_, (ho 0 (Nat.pos_of_ne_zero h)).1⟩
    subst k
    exact ⟨hk, hv.elim (fun p ↦ (hf p.2.2).elim) And.left, rfl⟩
  · rintro ⟨hn, rfl, rfl⟩
    exact ⟨0, hn, rfl, ⟨fun _ ↦ start, fun _ ↦ 0⟩, rfl, by simp, by simp,
      .inr ⟨rfl, no_feedback old _⟩⟩

theorem no_path (n : ℕ) : ¬ O.HasQPPath () n start := by
  intro h
  obtain ⟨q, hq⟩ := Online.feedbackLabel_none_iff.mpr h
  exact (by decide : (1 : ℤ) ≠ -1) ((label_iff _ _ _ _).mp hq).2.1

/-- The positive clearance is a minimum attained for each disk on the
closed physical horizon, including the switch to rest. -/
theorem minimum (j : Bool) :
    IsLeast ((fun t ↦ b j (brakePath t)) '' Icc (0 : ℝ) 6) minClearance := by
  refine ⟨⟨2.5, by norm_num, closest j le_rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact brake_clearance j ht.1

/-- Reuse the four physical rows and the classical OCP encoding of P2-06. -/
theorem physical_plan :
    S.RowsPlan RobotRowsTests.rows 6 start brakePath control ∧
    start ∈ (RobotRowsTests.problem.withRows RobotRowsTests.rows
      RobotRowsTests.smooth).feasibleStarts := by
  exact ⟨(RobotRowsTests.plan_iff _ _ _).mpr
    ⟨brake_start, brake_solution, fun _ ht ↦ brake_admissible ht.1⟩,
    (RobotRowsTests.classical_iff start).mpr feasible⟩

theorem counterexample114 :
    Safe start ∧ ({ O with initial := start } : Online Unit State Input Bool).InitialOK () ∧
    (∀ j t, ∀ i < 2, 0 < S.hocbfPsi (O.b j) (O.gain () j) i (t, start)) ∧
    (∀ j, S.HasRelativeDegreeOn (b j) {start} 2) ∧
    FeasibleStart start ∧ 0.133 < minClearance ∧
    (∀ j, IsLeast ((fun t ↦ b j (brakePath t)) '' Icc (0 : ℝ) 6) minClearance) ∧
    (∀ j t, ((O.isolated j).problem () (t, start)).HasOptimum) ∧
    (∀ j, (O.isolated j).feedbackLabel () 1 none start 1 1) ∧
    (∀ t, ¬ (O.problem () (t, start)).IsFeasible) ∧
    O.feedbackLabel () 60 none start (-1) 1 ∧ ¬ O.HasQPPath () 60 start :=
  ⟨safe, initial, fun j t _ hi ↦ strict_levels j t hi, degree, feasible, minClearance_pos,
    minimum, isolated_optimum, single_label, infeasible,
    (label_iff _ _ _ _).mpr ⟨by decide, rfl, rfl⟩, no_path _⟩

/-- Compare hypothetical actuator boxes without weakening the original rows. -/
theorem limits (t : ℝ) :
    (∀ W : ℝ, 0 ≤ W → ¬ ((resized W 0.5).problem () (t, start)).IsFeasible) ∧
    ((resized 0 requiredBrake).problem () (t, start)).IsFeasible ∧
    ((resized 0.2 0.7).problem () (t, start)).IsFeasible := by
  have h := brake_threshold
  refine ⟨fun W hW ↦ ?_, (resized_iff le_rfl (by linarith [h.1]) t).mpr le_rfl,
    (resized_iff (by norm_num) (by norm_num) t).mpr (by linarith [h.2])⟩
  rw [resized_iff hW (by norm_num), not_le]
  linarith [h.1]

end
end RobotDiskPairCounterexample
