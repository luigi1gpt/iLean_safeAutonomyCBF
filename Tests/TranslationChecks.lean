module

import ILeanSafeAutonomyCBF.Learning.TranslatedReplay
import all Tests.AugmentedQP
import all Tests.Counterexamples.EqualOrderQP
import all Tests.Counterexamples.ReplayAmbiguity
import all Tests.Counterexamples.StateLabels
import all Tests.FeedbackPlant
import all Tests.ReplayChoice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Three independent tests for translating a controller

Use the identity physical shift to isolate changes of the model and
selector. Nonzero shifts are examined in the accompanying tests.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace TranslationChecks

noncomputable section

theorem identityShift {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (A : Online P E U J) (θ : P) :
    A.Translation A θ 0 :=
  ⟨rfl, fun x u ↦ by rw [add_zero], fun t x ↦ by rw [add_zero]⟩

section Zero
open EqualOrderQPCounterexample
open AugmentedFeedbackTest (B old_feasible replacement_changes_label)

theorem same_screen : B.SameAcceptance C 0 := by
  apply StateClassifier.sameAcceptance_of_sign
  rintro x ⟨⟩
  rw [add_zero]
  exact score x

/-- Even the required initial layers agree here. The learned input tests do not. -/
theorem zero_shift :
    O.Translation O () 0 ∧ B.SameAcceptance C 0 ∧
    (∀ x, x + 0 ∈ C.core O.S ↔ x ∈ B.core O.S) ∧
    ¬ O.FeedbackTranslation O () 0 (some B) (some C) ∧
    O.feedbackLabel () 1 none (1, 0) 1 1 ∧ O.feedbackLabel () 1 (some B) (1, 0) 1 1 ∧
      O.feedbackLabel () 1 (some C) (1, 0) (-1) 1 := by
  obtain ⟨_, h0, h1, h2⟩ := replacement_changes_label
  refine ⟨identityShift _ _, same_screen, same_screen.core_one_iff (fun _ ↦ rfl)
    (fun _ ↦ rfl), ?_, h0.2.2.2, h1.2.2.2, h2.2.2.2⟩
  intro h
  have hi := h.isFeasible_iff 0 (1, 0)
  rw [add_zero] at hi
  exact conflict 0 (hi.mpr (old_feasible 0 _ zero_le_one))

end Zero

section Restricted
open StateLabelsCounterexample (O row)
open FeedbackPlant (threshold learned)

/-- H = x and H' = x+1 differ away from the baseline decisions. -/
theorem restricted (t x : ℝ) : O.RowsAgreeAt O () 0 (threshold 0) (threshold (-1)) t x := by
  intro z hz
  obtain ⟨hu, hp, _⟩ := Online.feasible_iff.mp hz
  have h := hp ()
  rw [row] at h
  rw [add_zero]
  have both (a : ℝ) (ha : a ≤ 0) : z.1 ∈ (threshold a).jointInputs O.S x := by
    refine ⟨hu, fun j ↦ ⟨hu, ?_⟩⟩
    cases j
    rw [learned]
    linarith
  exact iff_of_true (both _ (by norm_num)) (both _ le_rfl)

/-- An actual row mismatch at an admissible actuator input does not obstruct
transfer, because this input already violates the physical row. -/
theorem redundant :
    O.FeedbackTranslation O () 0 (some (threshold 0)) (some (threshold (-1))) ∧
    1 ∈ (threshold (-1)).jointInputs O.S 0 ∧ 1 ∉ (threshold 0).jointInputs O.S 0 ∧
    ¬ (threshold 0).SameAcceptance (threshold (-1)) 0 := by
  refine ⟨(identityShift _ _).feedback_some restricted, ?_, ?_, ?_⟩
  · have hu : (1 : ℝ) ∈ O.S.inputs := ⟨zero_le_one, le_rfl⟩
    refine ⟨hu, fun j ↦ ⟨hu, ?_⟩⟩
    cases j
    rw [learned]
    norm_num
  · intro h
    have hi := (h.2 ()).2
    rw [learned] at hi
    norm_num at hi
  · intro h
    have hi := (h (-1)).mp (fun _ ↦ by change (0 : ℝ) ≤ (-1 + 0) - -1; norm_num) ()
    change (0 : ℝ) ≤ -1 - 0 at hi
    norm_num at hi

end Restricted

section Ties
open ReplayAmbiguityCounterexample
open ReplayChoiceTests (policy chosen_iff)

/-- Same optimization problem, different tie-breaking. A single selected
trajectory and the relation of all possible outcomes have distinct meanings. -/
theorem tie_break :
    O.FeedbackTranslation O () 0 none none ∧
    O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy (3 / 4))) (-1) 2 ∧
    O.ReplayLabel () 2 none (5 / 4) (Online.useInput (policy 1)) 1 2 ∧
    ¬ O.ReplayLabel () 2 none (5 / 4 + 0) (Online.useInput (policy 1)) (-1) 2 := by
  refine ⟨(identityShift _ _).feedback_none, (chosen_iff (by norm_num) _ _).mpr (by norm_num),
    (chosen_iff (by norm_num) _ _).mpr (by norm_num), ?_⟩
  rw [add_zero, chosen_iff (by norm_num)]
  norm_num

/-- A selector is tested on the executed prefix only. -/
theorem visited_only (pick : ℕ → ℝ → Input) :
    O.Follows () none (5 / 4) (Online.useInput pick) (run 1) 1 ↔
      pick 0 (5 / 4) = (1, 1) := by
  have hw := prefix_run (a := 1) (by norm_num)
  have hr : O.Follows () none (5 / 4) (Online.useInput (policy 1)) (run 1) 1 :=
    ⟨Online.window_none_iff.mpr hw, fun _ _ ↦ rfl⟩
  have h := (identityShift O ()).feedback_none.follows_useInput_iff hr pick
  have he : (run 1).translate 0 = run 1 := by simp [Trial.translate]
  simpa [he, Nat.lt_one_iff, hw.start, policy] using h

end Ties
end
end TranslationChecks
