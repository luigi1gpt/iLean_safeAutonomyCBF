module

public import ILeanSafeAutonomyCBF.Learning.ReplayChoice

set_option linter.style.header false

/-!
# When does one QP suffice? (Definition 5.1 and §5.2.3)

Keep the parameter, isolated obstacle and existential optimal-replay semantics
fixed. The caller checks physical OCP feasibility on the comparison domain.
The sampling rule selects a depth. Its accuracy is a separate question.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- Agreement of the two existence tests at every start in D. A missing
positive path alone is not a recorded negative trial. -/
def OneStepReliable (θ : P) (j : J) (D : Set E) : Prop :=
  ∀ x ∈ D, (O.isolated j).HasQPPath θ 1 x ↔ (O.isolated j).HasQPPath θ O.steps x

variable {O} {θ : P} {j : J} {D : Set E} {x : E} {n : ℕ}

/-- The sampling rule permits depth one precisely on the regular branch. -/
theorem labelDepth_one_iff :
    O.LabelDepth θ j D 1 ↔ O.IsRegularObstacle θ j D := by
  simp [LabelDepth]

/-- A positive nonempty window always passes its first test. -/
theorem HasQPPath.one (h : O.HasQPPath θ n x) (hn : 0 < n) :
    O.HasQPPath θ 1 x :=
  h.prefix Nat.zero_lt_one hn

/-- At positive depth there are no false negatives, even without regularity. -/
theorem oneStepReliable_iff_no_false_positive (hn : 0 < O.steps) :
    O.OneStepReliable θ j D ↔
      ∀ x ∈ D, (O.isolated j).HasQPPath θ 1 x → (O.isolated j).HasQPPath θ O.steps x :=
  ⟨fun h y hy ↦ (h y hy).mp, fun h y hy ↦ ⟨h y hy, fun hp ↦ hp.one hn⟩⟩

/-- One successful full replay suffices on a regular domain. -/
theorem IsRegularObstacle.oneStepReliable_of_witness (h : O.IsRegularObstacle θ j D)
    (hx : x ∈ D) (hp : (O.isolated j).HasQPPath θ O.steps x) :
    O.OneStepReliable θ j D :=
  (oneStepReliable_iff_no_false_positive h.2.1).mpr fun y hy _ ↦ h.all_of_witness hx hp y hy

/-- Exact criterion. Regularity also allows constant failure, in which
case every start must fail the first decision for the shortcut to be exact. -/
theorem IsRegularObstacle.oneStepReliable_iff (h : O.IsRegularObstacle θ j D) :
    O.OneStepReliable θ j D ↔
      (∃ x ∈ D, (O.isolated j).HasQPPath θ O.steps x) ∨
      (∀ x ∈ D, ¬ (O.isolated j).HasQPPath θ 1 x) := by
  constructor
  · intro hr
    by_cases hw : ∃ x ∈ D, (O.isolated j).HasQPPath θ O.steps x
    · exact .inl hw
    · exact .inr fun y hy hp ↦ hw ⟨y, hy, (hr y hy).mp hp⟩
  · rintro (⟨y, hy, hp⟩ | hf)
    · exact h.oneStepReliable_of_witness hy hp
    · exact (oneStepReliable_iff_no_false_positive h.2.1).mpr fun y hy hp ↦
        (hf y hy hp).elim

/-- A false positive somewhere and no successful full replay anywhere
are together necessary and sufficient for failure on a regular domain. -/
theorem IsRegularObstacle.not_oneStepReliable_iff (h : O.IsRegularObstacle θ j D) :
    ¬ O.OneStepReliable θ j D ↔
      (∃ x ∈ D, (O.isolated j).HasQPPath θ 1 x) ∧
      (∀ x ∈ D, ¬ (O.isolated j).HasQPPath θ O.steps x) := by
  rw [h.oneStepReliable_iff, not_or, and_comm]
  simp

/-- Once any first decision passes, it suffices to check the full
window at that very start to settle reliability on the whole domain. -/
theorem IsRegularObstacle.oneStepReliable_iff_of_one (h : O.IsRegularObstacle θ j D)
    (hx : x ∈ D) (hp : (O.isolated j).HasQPPath θ 1 x) :
    O.OneStepReliable θ j D ↔ (O.isolated j).HasQPPath θ O.steps x :=
  ⟨fun hr ↦ (hr x hx).mp hp, h.oneStepReliable_of_witness hx⟩

/-- Under the coverage and uniqueness hypotheses of the replay API, an
actual negative full trial is equivalent to infeasibility of the first QP. -/
theorem OneStepReliable.negative_iff (h : O.OneStepReliable θ j D)
    (hx : x ∈ D) (hn : 0 < O.steps)
    (ha : (O.isolated j).CanAdvance θ O.steps none x anyInput)
    (hu : (O.isolated j).UniqueReplayInputs θ O.steps none x anyInput) :
    (∃ r, (O.isolated j).QPLabel θ O.steps x r (-1)) ↔
      ¬ ((O.isolated j).problem θ (O.τ.tick 0, x)).IsFeasible :=
  (negative_iff_not_hasQPPath ha hu hn).trans
    (not_congr ((h x hx).symm.trans hasQPPath_one_iff))

end SafeAutonomyCBF.Learning.Online
