module

public import Mathlib.Analysis.Normed.Operator.Basic

set_option linter.style.header false

/-! # A scalar affine inequality in the input (Section 2.5)

At a fixed time and state a row has the form linear u ≤ bound.
Constants are absorbed into the bound. Negate both sides for a lower bound.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF

/-- One affine inequality, without the common admissible input set. -/
structure AffineConstraint (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  linear : U →L[ℝ] ℝ
  bound : ℝ

/-- All inputs satisfying this row, including its boundary. -/
def AffineConstraint.inputs {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (row : AffineConstraint U) : Set U :=
  {u | row.linear u ≤ row.bound}

end SafeAutonomyCBF
