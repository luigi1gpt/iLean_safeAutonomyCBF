module

import ILeanSafeAutonomyCBF.Optimization.ScalarInterval
import all Tests.Counterexamples.HeldHOCBF
import all Tests.Counterexamples.HeldBraking
import all Tests.Counterexamples.HeldComparisonFlow
import all Tests.Counterexamples.HeldComparisonLaw
import all Tests.Counterexamples.HeldComparisonSampled

/-! # Counterexample 54: continuous and sampled updates of the same optimal law

Use the QP, constraints and clock of counterexample 44. Its original start
cannot be saved with this input bound. From the new common start, continuous
evaluation stays safe, while holding the optimal decisions misses a crossing.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData Counterexamples.HeldHOCBF

namespace Counterexamples.HeldComparison

noncomputable section

/-- Intersect the physical box with the affine lower bound in the original QP. -/
theorem hard_interval (p : Point) : (qp p).hard = Icc (max (-1) (feedback p)) 1 := by
  ext u
  rw [← (qp p).exists_slack_iff]
  simp only [feasible, mem_Icc, max_le_iff, feedback]
  constructor
  · rintro ⟨_, ⟨⟨hl, hu⟩, hr⟩, _⟩
    exact ⟨⟨hl, by linarith⟩, hu⟩
  · rintro ⟨⟨hl, hr⟩, hu⟩
    exact ⟨0, ⟨⟨hl, hu⟩, by linarith⟩, le_rfl⟩

theorem feasible_iff (p : Point) : (qp p).IsFeasible ↔ feedback p ≤ 1 := by
  rw [PointProblem.isFeasible_iff, hard_interval, nonempty_Icc, max_le_iff]
  exact and_iff_right (by norm_num)

/-- This is an optimizer exactly on the feasible domain. The bounded
extension of the feedback outside it is never used to certify optimality. -/
theorem optimal_iff (p : Point) (z : ℝ × ℝ) :
    (qp p).IsOptimal z ↔ feedback p ≤ 1 ∧ z = (law p, 0) := by
  rw [PointProblem.isOptimal_iff_project_Icc (hard_interval p) zero_lt_one
    (r := 0) (fun u _ ↦ by rw [sub_zero]; rfl)
    (by change (0 : ℝ →L[ℝ] ℝ) _ - 0 ≤ 0; simp)]
  rw [max_le_iff, and_iff_right (by norm_num : (-1 : ℝ) ≤ 1)]
  apply and_congr_right
  intro hf
  rw [law, min_eq_right hf, min_eq_right zero_le_one, max_comm _ (0 : ℝ),
    ← max_assoc, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]

theorem continuous_optimal {t : ℝ} (ht : 0 ≤ t) (z : ℝ × ℝ) :
    (qp (t, flow t)).IsOptimal z ↔ z = (law (t, flow t), 0) := by
  rw [optimal_iff, and_iff_right (feedback_bounds ht).2.le]

/-- The state is common and strictly inside both initial levels.
The active constraint makes the first optimal command 1/2. -/
theorem common_initial :
    flow 0 = τ.stitch pieces 0 ∧ flow 0 = (7 / 12800, -1 / 40) ∧
    plant.hocbfPsi b gain 1 (0, flow 0) = 3 / 160 ∧
    law (0, flow 0) = commands 0 ∧ commands 0 = 1 / 2 := by
  rw [flow_initial, sampled_initial, first]
  norm_num [law, feedback, commands]

theorem tick_rule (n : ℕ) :
    feedback (τ.tick n, pieces n (τ.tick n)) ≤ 1 ∧
    commands n = law (τ.tick n, pieces n (τ.tick n)) := by
  cases n with
  | zero => norm_num [feedback, law, pieces, commands, τ, Schedule.periodic]
  | succ n =>
    have h : feedback (τ.tick (n + 1), pieces (n + 1) (τ.tick (n + 1))) ≤ 0 := by
      simp only [feedback, pieces]
      linarith [tick_pos n]
    exact ⟨h.trans zero_le_one, (max_eq_left ((min_le_right _ _).trans h)).symm⟩

theorem sampled_feedback : IsSampledFeedback τ law pieces commands :=
  fun n ↦ (tick_rule n).2

theorem sampled_optimal (n : ℕ) (z : ℝ × ℝ) :
    (qp (τ.tick n, τ.stitch pieces (τ.tick n))).IsOptimal z ↔ z = (commands n, 0) := by
  rw [optimal_iff, at_tick, and_iff_right (tick_rule n).1, ← (tick_rule n).2]

/-- Already at 1/80 the held trajectory is strictly inside the two levels,
but no input could satisfy the last row at this intermediate state. -/
theorem lost_feasibility :
    let t : ℝ := 1 / 80
    let p : Point := (t, τ.stitch pieces t)
    p.2.1 = 7 / 25600 ∧ plant.hocbfPsi b gain 1 p = 1 / 320 ∧
    feedback p = 5 / 4 ∧ ¬ (qp p).IsFeasible := by
  dsimp only
  rw [feasible_iff, first_piece (by norm_num), first]
  norm_num [pieces, feedback]

/-- Counterexample 54. There is a unique continuous solution from the
given state. The entire comparison uses a single input rule and a
single pointwise program, with no ambiguity about the selected optima. -/
theorem counterexample :
    Continuous law ∧ (∀ p, law p ∈ plant.inputs) ∧
    flow 0 = τ.stitch pieces 0 ∧ flow 0 = (7 / 12800, -1 / 40) ∧
    IsSolutionFrom (plant.closedLoop law) flow 0 ∧
    (∀ x, IsSolutionFrom (plant.closedLoop law) x 0 → x 0 = flow 0 → EqOn x flow (Ici 0)) ∧
    (∀ t ≥ (0 : ℝ), 0 < (flow t).1 ∧ flow t ∈ plant.hocbfRegion b gain 2 t ∧
      plant.hocbfValue b gain 2 (t, flow t) (law (t, flow t)) = 0 ∧
      ∀ z, (qp (t, flow t)).IsOptimal z ↔ z = (law (t, flow t), 0)) ∧
    τ.Covers (Ici 0) ∧ IsHeldExecution τ plant commands pieces ∧
    IsSampledFeedback τ law pieces commands ∧
    (∀ n, τ.stitch pieces (τ.tick n) ∈ plant.hocbfRegion b gain 2 (τ.tick n) ∧
      ∀ z, (qp (τ.tick n, τ.stitch pieces (τ.tick n))).IsOptimal z ↔ z = (commands n, 0)) ∧
    (τ.stitch pieces (1 / 20)).1 = -1 / 12800 ∧
    (∀ t ≥ (0 : ℝ), (τ.stitch pieces t).1 < 0 ↔
      t ∈ Ioo ((4 - Real.sqrt 2) / 80) ((4 + Real.sqrt 2) / 80)) ∧
    ¬ plant.IsHOCBFWith b gain 2 0 := by
  refine ⟨law_continuous, law_mem, common_initial.1, flow_initial, continuous_solution,
    fun _ hx hi ↦ continuous_unique hx hi, ?_, covers, held, sampled_feedback,
    fun n ↦ ⟨tick_levels n, sampled_optimal n⟩, midpoint, fun _ ht ↦ crossing_iff ht,
    no_global_certificate⟩
  intro t ht
  exact ⟨flow_pos ht, flow_region ht, by rw [law_flow ht, flow_row], continuous_optimal ht⟩

end
end Counterexamples.HeldComparison
