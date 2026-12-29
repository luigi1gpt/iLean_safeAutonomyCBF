module

import all Tests.FlatPlant
import all Tests.FlatRow
import ILeanSafeAutonomyCBF.EventDriven.HighUniform
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Tactic.NormNum

/-! # Counterexample 163. Relative degree alone does not give strict improvement

This tests the weakening of the one-hold theorem that deletes the strict
row / nonzero highest-error condition for general lifted levels. The
lower recursion is checked along the whole solution, even after the exit.
Its failure at an independent box point keeps the uniform hypothesis
and canonical layer constructions outside the scope of the example.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open FlatPlant FlatRow

namespace Counterexamples.FlatHighest

noncomputable section

theorem physical_run :
    IsJointRunOn (field model) P.A (fun _ ↦ command P.dir 0) x x T := by
  rw [command_zero]
  exact FlatPlant.run

theorem constrained_origin :
    P.level 0 (jetAt 2 x x T 0) = 0 ∧ P.level 1 (jetAt 2 x x T 0) = 0 := by
  rw [jet, x_initial]
  norm_num [P]

/-- As soon as the held solution moves, the actual trace exits the
restricted search domain while remaining in the independent box. -/
theorem outside {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) :
    (jetAt 2 x x T t, iteratedDerivWithin 2 (stateError x x) T t) ∈ P.monitorBox ∧
    (jetAt 2 x x T t, iteratedDerivWithin 2 (stateError x x) T t) ∉ P.points := by
  have hm : t ∈ T := ⟨ht.1.le, ht.2.le⟩
  refine ⟨HighData.mem_monitorBox (x := x) (y := x) (a := 0) (by decide)
    (domain hm) x_initial.symm (within t hm), ?_⟩
  intro h
  have hx : x t = 0 := only_origin _ h
  have he := congrArg r hx
  exact ht.1.ne' (he : t = 0)

theorem witness :
    (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) ∧ P.b (x (1 / 8)) = -(1 / 1536) ∧
    P.terminal (jetAt 2 x x T (1 / 8)) (command P.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T (1 / 8)) = -(433 / 1536) := by
  rw [terminal]
  norm_num [P, x, p]

/-- The hypotheses of the general single-hold implications are displayed
explicitly, except for the strict improvement condition, which is false
at every instant. The physical input coefficient stays at least 1/2. -/
theorem counterexample163 :
    1 < (2 : ℕ) ∧ (0 : ℝ) < 1 / 4 ∧
    MatchesOutput (field model) P.A P.b P.X P.X 2 ∧
    CoordinatesMatch (field model) P.A P.c P.X P.X ![2, 1, 1] ∧
    (∀ z ∈ P.X, 1 / 2 ≤ model.lieG (model.iteratedLieF P.b 1) z 1) ∧
    HighExact P R 0 ∧ HighBound P (R.withRemainder 0) ∧
    IsLeast (P.base '' P.points) 0 ∧
    (∀ u, (R.withRemainder 0).row u = u ()) ∧
    (R.withRemainder 0).row 0 = 0 ∧ command P.dir 0 = 0 ∧
    MapsTo x T P.X ∧ P.center = x 0 ∧
    IsJointRunOn (field model) P.A (fun _ ↦ command P.dir 0) x x T ∧
    stateError x x = (fun _ ↦ 0) ∧ ContDiffOn ℝ 2 (stateError x x) T ∧
    (∀ t ∈ T, P.Consistent (jetAt 2 x x T t) (command P.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T t)) ∧
    (∀ i < 2, ∀ z < (0 : ℝ), P.α i z ≤ 0) ∧ P.α 1 0 = 0 ∧
    P.Safe (jetAt 2 x x T 0) ∧ M.Inside 0 ∧ FirstAfter M.Hit 0 (1 / 4) ∧
    (∀ t ∈ Ico (0 : ℝ) (1 / 4), M.Inside t) ∧ (∀ t ∈ T, M.Within t) ∧
    (∀ z, P.highest z = 0 ∧ fderiv ℝ P.b (z.1 + errorZero z) ≠ 0) ∧
    (∀ t ∈ Ico (0 : ℝ) (1 / 4),
      ¬(0 < (R.withRemainder 0).row 0 ∨ P.highest (jetAt 2 x x T t) ≠ 0)) ∧
    ¬ P.UniformOn {0} ∧
    (∀ t ∈ Ioo (0 : ℝ) (1 / 4), P.b (x t) < 0 ∧
      P.terminal (jetAt 2 x x T t) (command P.dir 0)
        (iteratedDerivWithin 2 (stateError x x) T t) < 0) ∧
    (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) (1 / 4) ∧ P.b (x (1 / 8)) = -(1 / 1536) := by
  refine ⟨by decide, by norm_num, matched, coordinates, ?_, exact_bounds, exact_bounds.bound,
    joint, row, row_zero, command_zero, domain, x_initial.symm, physical_run, error_zero,
    smooth, fun t _ ↦ consistent t, fun _ _ _ h ↦ h.le, rfl, initial, start, first, inside,
    within, fun z ↦ ⟨highest z, output_deriv z⟩, fun t _ ↦ no_strict t, not_uniform,
    fun _ ht ↦ ⟨negative ht.1, terminal_negative ht.1⟩, witness.1, witness.2.1⟩
  intro z hz
  change 1 / 2 ≤ model.lieG (model.iteratedLieF p 1) z 1
  rw [coefficient]
  exact coefficient_lower hz

end

end Counterexamples.FlatHighest
