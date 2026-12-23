module

public import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
public import ILeanSafeAutonomyCBF.Learning.Generalization

set_option linter.style.header false

/-!
# Translating a learned QP (§5.2.5)

Screening uses the sign of the score. A learned hard row instead depends
on derivatives. To transport every decision it suffices, and is necessary,
to compare the *conjunction* of these rows on baseline-feasible decisions.
The original translation already identifies costs including the slack.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.Learning

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {C C' : StateClassifier E J} {d : E}

/-- Acceptance includes the zero level on both sides of the shift. -/
def StateClassifier.SameAcceptance (C C' : StateClassifier E J) (d : E) : Prop :=
  ∀ x, x + d ∈ C'.accepted ↔ x ∈ C.accepted

omit [NormedSpace ℝ E] in
/-- Rowwise agreement of the nonnegative tests is sufficient for the joint screen. -/
theorem StateClassifier.sameAcceptance_of_sign
    (h : ∀ x j, 0 ≤ C'.H j (x + d) ↔ 0 ≤ C.H j x) : C.SameAcceptance C' d :=
  fun x ↦ forall_congr' (h x)

/-- For order one the score is the only initial layer. Higher order needs
additional tests even when the accepted sets translate exactly. -/
theorem StateClassifier.SameAcceptance.core_one_iff (h : C.SameAcceptance C' d)
    {S S' : ControlAffineSystem E U} (hm : ∀ j, C.order j = 1)
    (hm' : ∀ j, C'.order j = 1) (x : E) : x + d ∈ C'.core S' ↔ x ∈ C.core S := by
  rw [C'.core_eq_of_order_one S' hm', C.core_eq_of_order_one S hm]
  exact h x

namespace Online

variable {O O' : Online P E U J} {θ : P} {old old' : Option (StateClassifier E J)}

/-- At a point, compare joint learned input membership only on original
feasible pairs. Constraints redundant on this domain need not match. -/
def RowsAgreeAt (O O' : Online P E U J) (θ : P) (d : E)
    (C C' : StateClassifier E J) (t : ℝ) (x : E) : Prop :=
  ∀ z, (O.problem θ (t, x)).Feasible z →
    (z.1 ∈ C'.jointInputs O'.S (x + d) ↔ z.1 ∈ C.jointInputs O.S x)

/-- The condition is exact for transfer of every decision. It is stronger
than a comparison of just the two nonemptiness bits. -/
theorem Translation.augmented_feasible_iff_rows (h : O.Translation O' θ d)
    (C C' : StateClassifier E J) (t : ℝ) (x : E) :
    (∀ z, (O'.augmented θ C' (t, x + d)).Feasible z ↔
      (O.augmented θ C (t, x)).Feasible z) ↔ O.RowsAgreeAt O' θ d C C' t x := by
  simp only [augmented_feasible_iff, h.problem]
  constructor
  · intro hall z hz
    simpa only [hz, true_and] using hall z
  · intro ha z
    exact and_congr_right (ha z)

/-- Under physical symmetry, nonemptiness alone compares two existential
tests on the same baseline domain. The two witnesses may differ. -/
theorem Translation.augmented_nonempty_iff (h : O.Translation O' θ d)
    (C C' : StateClassifier E J) (t : ℝ) (x : E) :
    ((O'.augmented θ C' (t, x + d)).IsFeasible ↔ (O.augmented θ C (t, x)).IsFeasible) ↔
      ((∃ z, (O.problem θ (t, x)).Feasible z ∧ z.1 ∈ C'.jointInputs O'.S (x + d)) ↔
       (∃ z, (O.problem θ (t, x)).Feasible z ∧ z.1 ∈ C.jointInputs O.S x)) := by
  simp only [PointProblem.IsFeasible, augmented_feasible_iff, h.problem]

/-- A matched pair of feedback problems. The clock and continuous dynamics
come from the physical translation. Screening and tie breaking are separate. -/
structure FeedbackTranslation (O O' : Online P E U J) (θ : P) (d : E)
    (old old' : Option (StateClassifier E J)) : Prop extends O.Translation O' θ d where
  feasible_iff : ∀ t x z, (O'.feedbackProblem θ old' (t, x + d)).Feasible z ↔
    (O.feedbackProblem θ old (t, x)).Feasible z

/-- The first feedback round is covered by the physical translation alone. -/
theorem Translation.feedback_none (h : O.Translation O' θ d) :
    O.FeedbackTranslation O' θ d none none := by
  refine ⟨h, fun t x z ↦ ?_⟩
  change (O'.problem θ (t, x + d)).Feasible z ↔ (O.problem θ (t, x)).Feasible z
  rw [h.problem]

/-- Subsequent rounds can use different models with matching hard decisions. -/
theorem Translation.feedback_some (h : O.Translation O' θ d)
    (ha : ∀ t x, O.RowsAgreeAt O' θ d C C' t x) :
    O.FeedbackTranslation O' θ d (some C) (some C') :=
  ⟨h, fun t x ↦ (h.augmented_feasible_iff_rows C C' t x).mpr (ha t x)⟩

namespace FeedbackTranslation

variable (h : O.FeedbackTranslation O' θ d old old')
include h

/-- Both positive and negative terminal decisions translate. -/
theorem isFeasible_iff (t : ℝ) (x : E) :
    (O'.feedbackProblem θ old' (t, x + d)).IsFeasible ↔
      (O.feedbackProblem θ old (t, x)).IsFeasible :=
  exists_congr (h.feasible_iff t x)

/-- Adding a model never changes the objective at a fixed pair. -/
theorem cost_eq (t : ℝ) (x : E) (z : U × ℝ) :
    (O'.feedbackProblem θ old' (t, x + d)).cost z =
      (O.feedbackProblem θ old (t, x)).cost z := by
  have hc := congrArg (fun Q : PointProblem U ↦ Q.cost z) (h.problem t x)
  cases old <;> cases old' <;> exact hc

/-- All minimizers correspond, even if the cost has ties. -/
theorem isOptimal_iff (t : ℝ) (x : E) (z : U × ℝ) :
    (O'.feedbackProblem θ old' (t, x + d)).IsOptimal z ↔
      (O.feedbackProblem θ old (t, x)).IsOptimal z := by
  simp only [PointProblem.IsOptimal, h.feasible_iff, h.cost_eq]

/-- Attainment transfers without invoking existence of minimizers. -/
theorem hasOptimum_iff (t : ℝ) (x : E) :
    (O'.feedbackProblem θ old' (t, x + d)).HasOptimum ↔
      (O.feedbackProblem θ old (t, x)).HasOptimum :=
  exists_congr (h.isOptimal_iff t x)

end FeedbackTranslation
end Online
end SafeAutonomyCBF.Learning
