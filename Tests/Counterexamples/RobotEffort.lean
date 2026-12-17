module

import Examples.RobotAttainment
import all Tests.Counterexamples.RobotObjective
import all Tests.Counterexamples.RobotEffortFlow
import all Tests.Counterexamples.RobotEffortRows
import all Tests.Counterexamples.RobotEffortInterval
import all Tests.Counterexamples.RobotEffortFeasibility

/-! # Counterexample 55. A unique exact-effort optimum loses a hard row immediately

Use the first trial of counterexample 45. We keep the initial optimum
throughout the hold. Physical admissibility, feasibility of the current QP
and feasibility of the original decision at the current state are distinct.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle Examples.Robot
open RobotObjective

namespace RobotEffort

noncomputable section

/-- The optimizer is forced, so tie breaking cannot repair the hold. -/
theorem initial_optimum (z : Input × ℝ) :
    (trial (holdEffort step 1)).IsOptimal z ↔ z = ((0, -2), 0) := by
  have hu : (trial (holdEffort step 1)).HasUniqueOptimum :=
    integral_hold_unique 0 neutral (by norm_num [step]) 1 noncentral
      ⟨_, integrated_optimal.1⟩
  exact ⟨fun h ↦ hu.unique h integrated_optimal, fun he ↦ he.symm ▸ integrated_optimal⟩

theorem energy :
    (∫ t in (0 : ℝ)..step, (0 : ℝ) ^ 2 + (path (-2) t).2 ^ 2) = 61 / 750 := by
  rw [← path_effort]
  norm_num [holdEffort, step]

theorem speed_pos {t : ℝ} (ht : t ∈ Ioc 0 step) : 0 < V (path (-2) t).1 := by
  change 0 < (t + -2 * t ^ 2 / 2) / mass
  apply div_pos _ mass_pos
  linarith [ht.1, mul_le_mul_of_nonneg_left (show t ≤ 1 / 10 from ht.2) ht.1.le]

/-- The row that fails is precisely the lower speed constraint of
liftedRows. The original trial is feasible at t = 0. -/
theorem lower_row_iff {t : ℝ} (ht : t ∈ Icc 0 step) :
    (0, -2) ∈ (liftedRows (path (-2) t) (.inr false)).inputs ↔ t = 0 := by
  have h : (0, -2) ∈ (liftedRows (path (-2) t) (.inr false)).inputs ↔
      0 ≤ speedRow (path (-2) t) (-2) := by
    simp [liftedRows, speedRows, strip, AffineConstraint.inputs, speedRow, div_eq_mul_inv,
      mul_comm]
  rw [h]
  constructor
  · intro hv
    exact le_antisymm (le_of_not_gt fun hp ↦ (immediate_failure hp).not_ge hv) ht.1
  · rintro rfl
    norm_num [optimal_row]

/-- The failure persists for any slack and any choice of soft row or cost.
The upper auxiliary row still passes, as do all the rows in Bounds.other_rows. -/
theorem lost_decision {t : ℝ} (ht : t ∈ Ioc 0 step)
    (soft : AffineConstraint Input) (f : Input → ℝ) :
    -2 + (path (-2) t).2 ≤ forceMax ∧
    (∀ δ, ¬ (integralQP t (path (-2) t) soft f).Feasible ((0, -2), δ)) := by
  have hν : (-2 : ℝ) ∈ Icc (-2 : ℝ) 4949 := by norm_num
  have b := bounds hν (Ioc_subset_Icc_self ht)
  refine ⟨(force_iff _).mpr (by norm_num) t (Ioc_subset_Icc_self ht), ?_⟩
  intro δ h
  exact (immediate_failure ht.1).not_ge ((b.hard_iff hν t soft f).mp h.1).2

/-- A zero rate at the *same* intermediate state is feasible. This is
a pointwise witness, without any change to the path used for evaluation. -/
theorem replacement {t : ℝ} (ht : t ∈ Icc 0 step) :
    (program (-2) t).Feasible ((0, 0), 0) := by
  have b := bounds (ν := -2) (by norm_num) ht
  rw [feasible_zero, program, b.hard_iff (by norm_num)]
  unfold speedRow forceMax mass
  constructor <;> linarith [b.force.1, b.force.2, b.speed.1]

/-- Zero rate held from the start gives a separate feasible trajectory.
It is optimal for the frozen and rate objectives of trial 45. -/
theorem alternative :
    (trial (rawEffort 1)).IsOptimal ((0, 0), 0) ∧
    (trial rateEffort).IsOptimal ((0, 0), 0) ∧ Holds 0 ∧
    holdEffort step 1 (0, -2) < holdEffort step 1 (0, 0) :=
  ⟨frozen _ (by norm_num), rate_optimal, (holds_iff _).mpr (by norm_num),
    by norm_num [holdEffort, step]⟩

/-- Counterexample 55. Physical safety and the obstacle levels hold on
the entire closed interval, yet the exact stage optimum violates the
lower speed row on (0, step]. Even there the QP itself has a witness. -/
theorem counterexample :
    path (-2) 0 = (initial, 1) ∧
    (∀ z, (trial (holdEffort step 1)).IsOptimal z ↔ z = ((0, -2), 0)) ∧
    IsSolutionOn ((augmented mass).closedLoop (fun _ ↦ (0, -2))) (path (-2)) (Icc 0 step) ∧
    IsSolutionOn ((sys mass).closedLoop (fun p ↦ physical 1 (0, -2) p.1))
      (fun t ↦ (path (-2) t).1) (Icc 0 step) ∧
    (∀ t ∈ Icc 0 step, stateLimits (path (-2) t).1 ∧ inputLimits (physical 1 (0, -2) t) ∧
      (path (-2) t).2 / mass + V (path (-2) t).1 ∈ Icc 0 speedMax ∧
      29 ≤ margin radiusBound (path (-2) t).1 ∧
      path (-2) t ∈ (augmented mass).hocbfRegion (lifted radiusBound) unitGains 3 t ∧
      (program (-2) t).Feasible ((0, 0), 0)) ∧
    (∀ t ∈ Ioc 0 step, 0 < V (path (-2) t).1 ∧ speedRow (path (-2) t) (-2) < 0 ∧
      ∀ δ, ¬ (program (-2) t).Feasible ((0, -2), δ)) ∧
    ¬ Holds (-2) ∧ Holds 0 := by
  refine ⟨path_start _, initial_optimum, path_solution _, projected_solution _, ?_, ?_,
    by rw [holds_iff]; norm_num, alternative.2.2.1⟩
  · intro t ht
    have b := bounds (ν := -2) (by norm_num) ht
    obtain ⟨hx, hu, hv⟩ := b.limits
    exact ⟨hx, hu, hv, b.clear, b.region t, replacement ht⟩
  · intro t ht
    exact ⟨speed_pos ht, immediate_failure ht.1,
      (lost_decision ht neutral (holdEffort step (path (-2) t).2)).2⟩

end
end RobotEffort
