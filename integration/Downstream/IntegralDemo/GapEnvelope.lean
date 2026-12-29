module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two independent checks for a signed ACC model

The positive box uses the old vertex interface. At rest the same signed
law has an unattained speed infimum. Changing only the gap changes the
optimum from a realizable force to one without a classical initial hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven.Gap

namespace IntegralDemo.GapEnvelope

noncomputable section

def car : Model := ⟨1, one_pos, fun v ↦ Real.sign v + v + v ^ 2, 1, 0, 0⟩

def region (v z : ℝ) : Box :=
  ⟨v, z, 1/20, 2/5, 2/5, 2/5, 2/5, by norm_num⟩

def moving : Decision where
  A := car
  B := region 1 2
  vertex := 19/20
  minimum := by
    have hm := signed_quadratic_minimum (A := car) (B := region 1 2)
      (c₀ := 1) (c₁ := 1) (by norm_num [region]) one_pos (fun y _ ↦ by simp [car])
    norm_num [region, car, min_def, max_def] at hm
    exact hm
  lo := -1/2
  hi := 10
  ordered := by norm_num
  reference := 1/2
  target := 1
  ε := 1
  ε_pos := one_pos
  penalty := 1
  positive := one_pos

theorem moving_agrees :
    (∀ v ∈ (region 1 2).speeds, 0 < v) ∧
    moving.asFloor.qp (car.drag (19/20) / car.mass - 2 * (19/20)) = moving.qp :=
  ⟨(region 1 2).positive_iff.mpr (by norm_num [region]), moving.asFloor_qp⟩

def stopped (z : ℝ) : FloorDecision := { moving.asFloor with B := region 0 z }

theorem envelope (z : ℝ) :
    IsGLB (car.speedTerms (region 0 z)) (-1) ∧ ¬ ∃ v, Minimum car (region 0 z) v := by
  apply unit_signed_infimum
  · norm_num [region]
  · norm_num [region]
  · intro y _
    simp only [car, div_one]
    ring

theorem force_limit (z u : ℝ) :
    u ∈ ((stopped z).qp (-1)).hard ↔ -1/2 ≤ u ∧ u ≤ 10 ∧ u ≤ z - 1 := by
  have h : IsGLB ((stopped z).A.speedTerms (stopped z).B) (-1) := (envelope z).1
  rw [(stopped z).hard_iff h, robust_iff_glb h, mem_Icc, and_assoc]
  have hc : (-1 + (stopped z).A.boxOffset (stopped z).B) * (stopped z).A.mass = z - 1 := by
    simp only [stopped, moving, Decision.asFloor, car, region, Model.boxOffset]
    ring
  rw [hc]
  rfl

theorem conservative :
    (-2 : ℝ) ∈ lowerBounds (car.speedTerms (region 0 1)) ∧
    ¬ ((stopped 1).qp (-2)).IsFeasible ∧ ((stopped 1).qp (-1)).HasUniqueOptimum := by
  refine ⟨fun _ hy ↦ le_trans (by norm_num : (-2 : ℝ) ≤ -1) ((envelope 1).1.1 hy), ?_⟩
  rw [FloorDecision.feasible_iff, FloorDecision.unique_iff, FloorDecision.feasible_iff]
  norm_num [FloorDecision.cap, stopped, moving, Decision.asFloor, car, region, Model.boxOffset]

theorem balanced_optimal : ((stopped 1).qp (-1)).IsOptimal (0, 1) := by
  refine ⟨⟨(force_limit 1 0).mpr (by norm_num), ?_⟩, fun y hy ↦ ?_⟩
  · norm_num [stopped, moving, Decision.asFloor, FloorDecision.qp, region, Model.speedDrift, car]
  · have hu := ((force_limit 1 y.1).mp hy.1).2.2
    have hδ := hy.2
    norm_num [PointProblem.cost, stopped, moving, Decision.asFloor, FloorDecision.qp,
      region, Model.speedDrift, car] at hu hδ ⊢
    nlinarith [sq_nonneg y.1, sq_nonneg (y.2 - 1)]

def trace (t : ℝ) : Reading := ⟨0, 1 + t, 0, 0, 0⟩

theorem run : Follows car 0 trace (Icc 0 (1/4)) := by
  constructor <;> intro t _
  · simp [trace, Model.speedDrift, car]
    exact
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · simp [car, trace]
    exact
      ((hasDerivAt_id' t).const_add 1).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt

def check : Guard (region 0 1) trace (Icc 0 (1/4)) :=
  run.guard _ (fun _ ↦ 0) (fun c ↦ match c with
    | .distance => 1
    | _ => 0)
    (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    (fun i ↦ by cases i <;> norm_num)
    (fun _ _ i ↦ by cases i <;> norm_num [monitorSlope, car, Model.speedDrift, trace])
    (fun i ↦ by cases i <;> norm_num [Box.signal, Box.radius, trace, region])

theorem balanced_safe : ∀ t ∈ Icc (0 : ℝ) (1/4),
    0 ≤ (trace t).gap ∧ 0 ≤ car.rate (trace t) + (trace t).gap :=
  FloorDecision.safe_hold (Q := stopped 1) (envelope 1).1.1 check run balanced_optimal.1.1
    (by norm_num [trace, Reading.gap])
    (by norm_num [trace, Reading.gap, Model.rate, car, stopped, moving, Decision.asFloor])

/-- Positive elapsed time and an initial derivative are both essential. -/
theorem optimum_without_hold {T : ℝ} (hT : 0 < T) :
    ((stopped 2).qp (-1)).IsOptimal (1/2, 0) ∧
    ((stopped 2).qp (-1)).HasUniqueOptimum ∧
    ¬ ∃ x : ℝ → Reading, (x 0).v = 0 ∧ (x 0).z = 2 ∧ Follows car (1/2) x (Icc 0 T) := by
  have ho : ((stopped 2).qp (-1)).IsOptimal (1/2, 0) := by
    refine ⟨⟨(force_limit 2 (1/2)).mpr (by norm_num), ?_⟩, fun y _ ↦ ?_⟩
    · norm_num [stopped, moving, Decision.asFloor, FloorDecision.qp, region, Model.speedDrift, car]
    · norm_num [PointProblem.cost, stopped, moving, Decision.asFloor, FloorDecision.qp, car]
      positivity
  refine ⟨ho, ((stopped 2).unique_iff (-1)).mpr ⟨_, ho.1⟩, ?_⟩
  rintro ⟨x, hv, _, hr⟩
  have hb := signed_rest_balance (v := fun t ↦ (x t).v)
    (g := fun y ↦ 1/2 - y - y^2) hT one_pos (by fun_prop) hv (by
      intro t ht
      have h := (hr.speed t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self
      simp only [Model.speedDrift, car, div_one] at h
      convert h using 1
      ring)
  norm_num at hb

end

end IntegralDemo.GapEnvelope
