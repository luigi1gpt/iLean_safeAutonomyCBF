module

import ILeanSafeAutonomyCBF
import IntegralDemo.BiasedHighExtrema
import all IntegralDemo.BiasedHigh
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Canonical levels on the biased second-order hold

The position and velocity errors are nonzero after the start. We check the
drift recursion as a function identity on all jets. In the conservative
bound the chosen input has exactly zero row, so strict improvement has
to come from the highest error coefficient.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ModelMatching
open IntegralDemo.HighHold IntegralDemo.BiasedHigh

namespace IntegralDemo.HighestTower

noncomputable section

/-- The order-one level depends on the first derivative of the position
error, even when the corresponding term vanishes at the initial time. -/
theorem levels : ∀ i < 2, Q.level i = Q.tower i := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · funext z
    change upper z = fderiv ℝ (⇑baseMap) z (Q.driftVec z) + base z
    rw [baseMap.hasFDerivAt.fderiv]
    rfl

theorem regular (z : J) : ∀ i < 2, DifferentiableAt ℝ (Q.level i) z := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact baseMap.differentiableAt
  · exact upperMap.differentiableAt

theorem output_derivative (q : E) : fderiv ℝ Q.b q ≠ 0 := by
  change fderiv ℝ Prod.fst q ≠ 0
  rw [fderiv_fst]
  intro h
  exact one_ne_zero (congrArg (fun f : E →L[ℝ] ℝ ↦ f (1, 0)) h)

theorem coefficient (z : J) : Q.highest z = ContinuousLinearMap.fst ℝ ℝ ℝ := by
  rw [Q.highest_eq_of_tower (by decide) levels (regular z)]
  exact fderiv_fst

theorem nondegenerate (z : J) : Q.highest z ≠ 0 :=
  Q.highest_ne_zero_of_tower (by decide) levels (regular z)
    (output_derivative _)

/-- Keep the column bounds, and reduce the certified base bound from 3/2
to zero. The new envelope is only a lower bound. -/
def lower : Envelope Unit := ⟨0, 0, 0, B.lo, B.hi⟩

theorem bound : HighBound Q lower := by
  refine ⟨?_, exact_bounds.bound.lo, exact_bounds.bound.hi⟩
  intro p hp
  exact le_trans (by norm_num [lower, B, Envelope.withRemainder]) (exact_bounds.bound.base p hp)

theorem active : lower.row u₀ = 0 := by
  simp [lower, Envelope.row, Robust.robustRow, Robust.signedTerm, u₀]

/-- The nonzero-coefficient branch certifies the whole closed hold. -/
theorem confirmed : ∀ t ∈ I, 0 ≤ Q.b (x t) ∧ Q.Safe (jetAt 2 x y I t) ∧
    0 ≤ Q.terminal (jetAt 2 x y I t) (command Q.dir u₀)
      (iteratedDerivWithin 2 (stateError x y) I t) := by
  have reg : monitor.Regular I :=
    regular_highObserve (fun t ht ↦ (joint.model t ht).continuousWithinAt) smooth unique_diff
  have closed := (HighMonitor.bounds_until_first reg
    (interior ⟨le_rfl, zero_lt_one⟩) contact).2
  exact bound.on_hold (F := F) (x := x) (y := y) (a := 0) (b := 1) (u := u₀)
    (by decide) zero_lt_one active.ge (fun _ _ ↦ mem_univ _) rfl joint smooth actual
    (fun _ _ ↦ .inr (nondegenerate _)) (fun _ _ _ hz ↦ hz.le) rfl initial_levels
    (fun _ ht ↦ interior ht) closed

/-- The same coefficient and initial checks also work directly with the
unmodified extrema and the first-hit version of Theorem 7.2. -/
theorem exact_hold : ∀ t ∈ I, 0 ≤ Q.b (x t) ∧ Q.Safe (jetAt 2 x y I t) ∧
    0 ≤ Q.terminal (jetAt 2 x y I t) (command Q.dir u₀)
      (iteratedDerivWithin 2 (stateError x y) I t) :=
  theorem72_on_hold (F := F) (x := x) (y := y) (a := 0) (b := 1) (u := u₀)
    (by decide) exact_bounds zero_row (fun _ _ ↦ mem_univ _) rfl joint smooth actual
    (fun _ _ ↦ nondegenerate _) (fun _ _ _ hz ↦ hz.le) rfl initial_levels
    (interior ⟨le_rfl, zero_lt_one⟩) contact

theorem physical {t : ℝ} (ht : t ∈ I) :
    ∀ i ≤ 2, 0 ≤ physicalLevel (Q.b ∘ x) Q.α I i t :=
  (Q.physical_iff (by decide) joint smooth unique_diff actual ht).mpr (confirmed t ht).2

/-- The result includes the first contact with a nonzero model error. -/
theorem terminal :
    stateError x y 1 ≠ 0 ∧ lower.row u₀ = 0 ∧
    (∀ i ≤ 2, 0 ≤ physicalLevel (Q.b ∘ x) Q.α I i 1) :=
  ⟨nonzero zero_lt_one, active, physical (right_mem_Icc.mpr zero_le_one)⟩

/-- A second route uses the degree on an open domain. No direct computation
of the highest coefficient is required. -/
theorem from_degree (z : J) : Q.highest z ≠ 0 := by
  apply HighData.highest_ne_zero_of_degree degree.2 (by simp) _ _ _ levels (regular z)
  · exact contDiffAt_fst
  · exact contDiffAt_snd.prodMk contDiffAt_const
  · exact contDiffAt_const

/-- Pass only regularity of the physical output to the new hold interface. -/
theorem from_gradient : ∀ t ∈ I, 0 ≤ Q.b (x t) ∧ Q.Safe (jetAt 2 x y I t) ∧
    0 ≤ Q.terminal (jetAt 2 x y I t) (command Q.dir u₀)
      (iteratedDerivWithin 2 (stateError x y) I t) := by
  have reg : monitor.Regular I :=
    regular_highObserve (fun t ht ↦ (joint.model t ht).continuousWithinAt) smooth unique_diff
  have closed := (HighMonitor.bounds_until_first reg
    (interior ⟨le_rfl, zero_lt_one⟩) contact).2
  exact bound.on_hold_of_tower (F := F) (x := x) (y := y) (a := 0) (b := 1) (u := u₀)
    (by decide) zero_lt_one active.ge (fun _ _ ↦ mem_univ _) rfl joint smooth levels actual
    (fun _ _ ↦ .inr (output_derivative _)) (fun _ _ _ hz ↦ hz.le) rfl initial_levels
    (fun _ ht ↦ interior ht) closed

end

end IntegralDemo.HighestTower
