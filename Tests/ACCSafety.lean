module

import ILeanSafeAutonomyCBF
import Examples.ACCSafety
import Examples.ACCTracking
import Mathlib.Tactic.NormNum

/-! # Regression tests for ACC safety, admissibility and the speed objective -/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC Examples.ACC.Book

namespace ACCSafetyTests

noncomputable section

abbrev car := sys vp (-limit) limit

/-- The same weight works on a finite range, but there is no global chain
certificate of this particular type for the unbounded gap on the plane. -/
theorem scope (a : ℝ) :
    IsClassK (quadratic 0.02 0) 200 ∧
    ¬ car.HasHOCBFChain (output δ) (quadratic 0.02) 2 a :=
  ⟨isClassK_quadratic (by norm_num) (by norm_num), quadratic_not_global_chain (by norm_num)⟩

/-- A reversed box is empty even if the barrier allows its nominal lower bound. -/
theorem reversed_box (t : ℝ) :
    ¬ ((sys vp 1 0).hocbfInputs (output δ) (linear 1) 2 (t, initial)).Nonempty := by
  rw [linear_feasible_iff]
  exact fun h ↦ one_pos.not_ge h.1

/-- The same lower endpoint witnesses any family of simultaneous upper bounds. -/
example {lo hi : ℝ} (bounds : Bool → ℝ) :
    IsJointlyFeasible (Icc lo hi) (fun i ↦ Iic (bounds i)) ↔
      lo ≤ hi ∧ lo ≤ bounds false ∧ lo ≤ bounds true := by
  rw [isJointlyFeasible_Icc_upper_iff]
  simp only [Bool.forall_bool]

/-- The high-order intersection is preserved for the literal book row
on any given segment. The input condition is required on the entire segment. -/
theorem quadratic_book_segment {a d : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsSolutionOn (car.closedLoop k) x (Icc a d)) (hstart : x a = initial)
    (hu : ∀ t ∈ Icc a d, k (t, x t) ∈ car.bookInputs (output δ) (quadratic 0.02) 2 (t, x t)) :
    ∀ t ∈ Icc a d, δ ≤ (x t).2 ∧
      0 ≤ rel vp (x t) + 0.02 * gap δ (x t) ^ 2 := by
  have ha : x a ∈ car.hocbfRegion (output δ) (quadratic 0.02) 2 a := by
    rw [hstart, quadratic_region]
    norm_num [initial, gap, rel, vp, δ]
  have hm := quadratic_mem_on hx ha (fun t ht ↦ by
    rw [quadratic_inputs, ← quadratic_book_inputs]
    exact hu t ht)
  intro t ht
  have h := (quadratic_region _ _ _ _ _ _ _).mp (hm t ht)
  exact ⟨sub_nonneg.mp h.1, h.2⟩

/-- The objective concerns speed only. It is not a full-state CLF. -/
theorem target :
    tracking desiredSpeed initial = 16 ∧ vp < desiredSpeed ∧
    ¬ car.IsCLF (tracking desiredSpeed) := by
  refine ⟨?_, ?_, not_full_state_clf _ _ _ _⟩ <;> norm_num [tracking, desiredSpeed, initial, vp]

/-- A bounded measurable signal gives the stated OCP cost on any translated horizon. -/
example (u : ℝ → ℝ) (x : ℝ → ℝ × ℝ) {a d : ℝ} (had : a < d)
    (hu : Measurable u) (hb : ∀ t ∈ Icc a d, u t ∈ car.inputs) :
    let P := effortProblem vp (-limit) limit δ initial (d - a) (sub_pos.mpr had)
    P.CostIntegrable (fun s ↦ u (a + s)) ∧
      P.cost x (fun s ↦ u (a + s)) = effort u a d ∧ 0 ≤ effort u a d := by
  exact ⟨(effortProblem_integrable_iff _ _ _ _ _ _ _ had u).mpr
    (effort_integrable had.le hu hb), effortProblem_cost _ _ _ _ _ _ _ had x u,
    effort_nonneg u had.le⟩

/-- With this constant slower leader, safety on the infinite ray precludes
convergence of the ego speed to the nominal 24 metres per second. -/
theorem no_safe_target {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ} {a : ℝ}
    (hx : IsSolutionFrom (car.closedLoop k) x a) (hs : ∀ t ≥ a, δ ≤ (x t).2) :
    ¬ Tendsto (fun t ↦ (x t).1) atTop (𝓝 desiredSpeed) :=
  fun hv ↦ target.2.1.not_ge (speed_limit_le_lead hx hs hv)

end

end ACCSafetyTests
