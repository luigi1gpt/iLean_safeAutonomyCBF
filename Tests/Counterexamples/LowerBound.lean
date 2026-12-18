module

import all Tests.Counterexamples.BarrierDegree
import ILeanSafeAutonomyCBF.Feasibility.LowerBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 73 to replacing the initial lower-bound test

Use the plant x' = −u from counterexample 61 with |u| ≤ 1 and H(x,u) = x − u.
The applied input 1 satisfies H at the start of the solution x(t) = 1 − t.
The conservative lower bound has zero comparison residual all along this
solution, but starts negative. By t = 3 no legal input satisfies H ≥ 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Counterexamples.BarrierDegree

namespace Counterexamples.LowerBound

noncomputable section

def y (t : ℝ) := 1 - t

theorem solution {a d : ℝ} : IsSolutionOn ((S 0).closedLoop (fun _ ↦ 1)) y (Icc a d) := by
  intro t _
  have he : (S 0).closedLoop (fun _ ↦ 1) (t, y t) = -1 := by simp [closedLoop, S]
  rw [he]
  exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt

theorem in_domain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) : y t ∈ Icc (-2 : ℝ) 1 := by
  unfold y
  constructor <;> linarith [ht.1, ht.2]

theorem row (x u : ℝ) : (S 0).cbfValue id id x u = x - u := by
  simp [cbfValue, drift_zero, input, add_comm, sub_eq_add_neg]

theorem applied (L β : ℝ → ℝ) (x : ℝ) :
    (S 0).cbfValue L β x 1 = -deriv L x + β (L x) := by
  simp [cbfValue, lieF, lieG, S]

theorem initial : (1 : ℝ) ∈ (S 0).safeInputs id id (y 0) := by
  exact ⟨⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩, by norm_num [row, y]⟩

theorem terminal : (S 0).safeInputs id id (y 3) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro u ⟨hu, h⟩
  have hmin : -1 ≤ u := hu.1
  rw [row, y] at h
  linarith

def lower (x : ℝ) := -2 * Real.exp (x + 2)

theorem smooth (n) : ContDiff ℝ n lower :=
  contDiff_const.mul (contDiff_id.add contDiff_const).exp

/-- Zero witnesses the inequality. It is strictly worse than the corner −1. -/
theorem bound : (S 0).HasFeasibilityLowerBound id id (Icc (-2) 1) lower 1 := by
  refine ⟨zero_le_one, fun x hx ↦ ⟨0, ⟨neg_one_lt_zero.le, zero_le_one⟩, ?_⟩⟩
  rw [one_mul, row, lower]
  linarith [hx.1, Real.add_one_le_exp (x + 2)]

theorem equality (x : ℝ) : (S 0).cbfValue lower id x 1 = 0 := by
  have hd : HasDerivAt lower (lower x) x := by
    change HasDerivAt lower (-2 * Real.exp (x + 2)) x
    rw [← mul_one (Real.exp (x + 2))]
    exact ((hasDerivAt_id' x).add_const 2).exp.const_mul (-2)
  rw [applied, hd.deriv, id_eq, neg_add_cancel]

theorem counterexample73 :
    (S 0).IsCBFWith id id ∧
    (S 0).HasFeasibilityLowerBound id id (Icc (-2) 1) lower 1 ∧
    (∀ n, ContDiff ℝ n lower) ∧
    IsSolutionOn ((S 0).closedLoop (fun _ ↦ 1)) y (Icc 0 3) ∧
    (∀ t ∈ Icc (0 : ℝ) 3, y t ∈ Icc (-2 : ℝ) 1 ∧ (S 0).cbfValue lower id (y t) 1 = 0) ∧
    (1 : ℝ) ∈ (S 0).safeInputs id id (y 0) ∧ lower (y 0) < 0 ∧
    (S 0).safeInputs id id (y 3) = ∅ := by
  exact ⟨certified neg_one_lt_zero.le, bound, smooth, solution,
    fun t ht ↦ ⟨in_domain t ht, equality _⟩, initial,
    mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _), terminal⟩

/-- Repeat the experiment using the exact level, initially positive. -/
def exactLevel (x : ℝ) := x + 1

theorem exact_bound : (S 0).HasFeasibilityLowerBound id id univ exactLevel 1 := by
  refine ⟨zero_le_one, fun x _ ↦ ⟨-1, (corner 0).1, ?_⟩⟩
  simp [row, exactLevel]

theorem residual (t : ℝ) : (S 0).cbfValue exactLevel doubled (y t) 1 = 3 - 2 * t := by
  have hd : HasDerivAt exactLevel 1 (y t) := (hasDerivAt_id' _).add_const 1
  rw [applied, hd.deriv, doubled, exactLevel, y]
  linarith

/-- Imposing the comparison only at the initial state does not suffice. -/
theorem initial_comparison_only :
    0 < exactLevel (y 0) ∧ 0 < (S 0).cbfValue exactLevel doubled (y 0) 1 ∧
    (S 0).cbfValue exactLevel doubled (y 3) 1 < 0 ∧ (S 0).safeInputs id id (y 3) = ∅ := by
  exact ⟨by norm_num [exactLevel, y], by norm_num [residual], by norm_num [residual], terminal⟩

/-- Up to t = 3/2 the actual comparison holds. Feasibility follows, although
the applied input itself violates H at every strictly positive time. -/
theorem feasible_not_applied :
    ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ exactLevel (y t) ∧
      ((S 0).safeInputs id id (y t)).Nonempty ∧
      (0 < t → (1 : ℝ) ∉ (S 0).safeInputs id id (y t)) := by
  have hr : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ (S 0).cbfValue exactLevel doubled (y t) 1 := by
    intro t ht
    rw [residual]
    linarith [ht.2]
  have h := exact_bound.along solution (fun _ _ ↦ mem_univ _) (by norm_num [exactLevel, y])
    (contDiff_id.add contDiff_const) (fun r h ↦ by unfold doubled; linarith) hr
  intro t ht
  refine ⟨(h t ht).1, (h t ht).2, ?_⟩
  rintro ht' ⟨_, hu⟩
  rw [row, y] at hu
  linarith

end

end Counterexamples.LowerBound
