module

import ILeanSafeAutonomyCBF.Learning.FeedbackTranslation
import all Tests.Counterexamples.StateLabels
import all Tests.FeedbackPlant
import all Tests.ShiftedPlant
import all Tests.Counterexamples.TranslatedScore
import Mathlib.Tactic.NormNum

/-! # What transfers in counterexample 113?

Even where the two existential decisions agree, a particular feasible
decision need not survive. This separates the two pointwise criteria.
-/

open SafeAutonomyCBF.Learning TranslatedScore
open StateLabelsCounterexample (O)
open FeedbackPlant (C)

namespace TranslationBoundary

noncomputable section

theorem same_screen : C.SameAcceptance C' 2 := accepted

theorem different_controllers :
    (∀ x, x + 2 ∈ C'.core O'.S ↔ x ∈ C.core O.S) ∧
    ¬ O.FeedbackTranslation O' () 2 (some C) (some C') := by
  refine ⟨same_screen.core_one_iff (fun _ ↦ rfl) (fun _ ↦ rfl), fun h ↦ ?_⟩
  have hv := (h.isFeasible_iff 0 2).mpr (reversal 0).2.2.1
  rw [show (2 : ℝ) + 2 = 4 by norm_num] at hv
  exact (reversal 0).2.2.2 hv

/-- Both existential tests over the baseline domain agree at this pair.
Their nonempty feasible decision sets and minimizers still differ. -/
theorem nonempty_without_matching (t : ℝ) :
    ((∃ z, (O.problem () (t, 4)).Feasible z ∧ z.1 ∈ C'.jointInputs O'.S (4 + 2)) ↔
      (∃ z, (O.problem () (t, 4)).Feasible z ∧ z.1 ∈ C.jointInputs O.S 4)) ∧
    ¬ O.RowsAgreeAt O' () 2 C C' t 4 ∧
    (O.augmented () C (t, 4)).IsOptimal (0, 0) ∧
    ¬ (O'.augmented () C' (t, 6)).IsOptimal (0, 0) := by
  obtain ⟨hs, ht, hz, hn⟩ := distinct_decisions t
  refine ⟨(translation.augmented_nonempty_iff C C' t 4).mp ?_, ?_,
    (optimal_costs t).1, fun ho ↦ hn ho.1⟩
  · rw [show (4 : ℝ) + 2 = 6 by norm_num]
    exact iff_of_true ht hs
  · intro ha
    have h := ((translation.augmented_feasible_iff_rows C C' t 4).mpr ha (0, 0)).mpr hz
    rw [show (4 : ℝ) + 2 = 6 by norm_num] at h
    exact hn h

end
end TranslationBoundary
