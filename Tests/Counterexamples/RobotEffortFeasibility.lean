module

import all Tests.Counterexamples.RobotObjective
import all Tests.Counterexamples.RobotEffortInterval
import all Tests.Counterexamples.RobotEffortRows

/-! # Counterexample 55. Exact feasibility for constant straight decisions

Use the actual robot QP at each state. For the specified initial force
and direction the two binding inequalities give a closed interval.
The bounds are needed on the evolving state, including the hold endpoint.
-/

open Set SafeAutonomyCBF Examples.Unicycle Examples.Robot RobotObjective

namespace RobotEffort

noncomputable section

/-- For every initial candidate in range, the remaining two checks are
the upper auxiliary force row and the lower speed row. -/
theorem Bounds.hard_iff {y : Aug} (b : Bounds y) {μ : ℝ} (hμ : μ ∈ Icc (-2 : ℝ) 4949)
    (t : ℝ) (soft : AffineConstraint Input) (f : Input → ℝ) :
    (0, μ) ∈ (integralQP t y soft f).hard ↔
      μ + y.2 ≤ forceMax ∧ 0 ≤ speedRow y μ := by
  obtain ⟨hl, ho, ha, hy, hu⟩ := b.other_rows hμ
  rw [← PointProblem.exists_slack_iff]
  rcases y with ⟨z, s⟩
  simp only [integral_iff t soft f b.noncentral]
  constructor
  · rintro ⟨_, h, _, _, _, hv, _⟩
    exact ⟨le_sub_iff_add_le.mp h.2, hv.1⟩
  · rintro ⟨hf, hv⟩
    exact ⟨_, ⟨hl, le_sub_iff_add_le.mpr hf⟩, ho, ha, hy, ⟨hv, hu⟩, le_rfl⟩

/-- Along this path we test the original decision against the current
hard set. This does not require it to minimize a new objective. -/
def program (ν t : ℝ) :=
  integralQP t (path ν t) neutral (holdEffort step (path ν t).2)

theorem at_start (ν : ℝ) : program ν 0 = trial (holdEffort step 1) := by
  rw [program, path_start]
  rfl

theorem initial_iff (ν : ℝ) :
    (0, ν) ∈ (program ν 0).hard ↔ ν ∈ Icc (-2 : ℝ) 4949 := by
  constructor
  · rw [at_start, ← PointProblem.exists_slack_iff, trial]
    rintro ⟨δ, h⟩
    rw [integral_iff 0 neutral _ noncentral] at h
    have hf : ν ≤ 3 * (1650 : ℝ) - 1 := h.1.2
    have hv : 0 ≤ ν / 1650 + (2 * (1 / 1650) + 0) := h.2.2.2.2.1.1
    constructor <;> linarith
  · intro h
    rw [program, (bounds h (left_mem_Icc.mpr (by norm_num [step]))).hard_iff h,
      speedRow_eq, path_start]
    norm_num [forceMax, mass]
    constructor <;> linarith [h.1, h.2]

def Holds (ν : ℝ) : Prop := ∀ t ∈ Icc 0 step, (0, ν) ∈ (program ν t).hard

/-- For the neutral row of the original trial, every hard-feasible
decision already passes the full program with zero slack. -/
theorem feasible_zero (ν t μ : ℝ) :
    (program ν t).Feasible ((0, μ), 0) ↔ (0, μ) ∈ (program ν t).hard := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  change neutral.linear (0, μ) - neutral.bound ≤ 0
  simp [neutral]

/-- Exact over all real rates in this straight family, including both
boundary rates. Neither endpoint test is used to certify the other rows. -/
theorem holds_iff (ν : ℝ) : Holds ν ↔ ν ∈ Icc (-420 / 241 : ℝ) (49490 / 11) := by
  constructor
  · intro h
    have hν := (initial_iff ν).mp (h 0 (left_mem_Icc.mpr (by norm_num [step])))
    have rows (t : ℝ) (ht : t ∈ Icc 0 step) :=
      ((bounds hν ht).hard_iff hν t neutral (holdEffort step (path ν t).2)).mp (h t ht)
    exact ⟨(speed_iff ν).mp fun t ht ↦ (rows t ht).2,
      (force_iff ν).mp fun t ht ↦ (rows t ht).1⟩
  · rintro ⟨hl, hu⟩ t ht
    have hν : ν ∈ Icc (-2 : ℝ) 4949 := by constructor <;> linarith
    rw [program, (bounds hν ht).hard_iff hν]
    exact ⟨(force_iff ν).mpr hu t ht, (speed_iff ν).mpr hl t ht⟩

/-- Even an initially feasible rate passing the entire lower speed row
can lose the auxiliary upper row. -/
theorem upper_obstruction :
    (0, 4949) ∈ (program 4949 0).hard ∧
    (∀ t ∈ Icc 0 step, 0 ≤ speedRow (path 4949 t) 4949) ∧
    forceMax < 4949 + (path 4949 step).2 ∧ ¬ Holds 4949 := by
  rw [initial_iff, speed_iff, holds_iff]
  norm_num [forceMax, mass, step, path]

/-- When the straight hold itself must pass every hard row, the unique
energy minimizer moves from −2 to the lower endpoint of the new interval. -/
theorem best_hold :
    Holds (-420 / 241) ∧
    ∀ ν : ℝ, Holds ν → ν ≠ -420 / 241 →
      holdEffort step 1 (0, -420 / 241) < holdEffort step 1 (0, ν) := by
  refine ⟨(holds_iff _).mpr (by norm_num), ?_⟩
  intro ν h hne
  have hlt := lt_of_le_of_ne ((holds_iff ν).mp h).1 (Ne.symm hne)
  simp only [holdEffort, step]
  linarith [sq_nonneg (ν + 420 / 241)]

end
end RobotEffort
