module

public import ILeanSafeAutonomyCBF.Constraints.BoxSupport
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP

set_option linter.style.header false

/-! # Section 4.1: the exact margin of the actual HOCBF input row -/

public section

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {z : ℝ × E}

/-- The affine slack is the complete recursive expression, with its sign
unchanged. The identity applies even to zero-weight gains. -/
theorem hocbfRow_slack (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (z : ℝ × E) (u : U) :
    (S.hocbfRow b α m z).slack u = S.hocbfValue b α m z u := by
  simp [AffineConstraint.slack, hocbfRow, hocbfValue]

/-- Pointwise feasibility for a single hard row, including a tight optimum. -/
theorem hocbfInputs_nonempty_iff_margin (hc : IsCompact S.inputs) (hn : S.inputs.Nonempty) :
    (S.hocbfInputs b α m z).Nonempty ↔ 0 ≤ (S.hocbfRow b α m z).margin S.inputs := by
  rw [AffineConstraint.le_margin_iff _ hc hn]
  simp only [hocbfRow_slack]
  rfl

/-- On a Euclidean box a single corner suffices, without a prior
nonemptiness hypothesis. The corner can change with the row. -/
theorem hocbfInputs_euclidean_iff {ι : Type*} [Fintype ι]
    {A : ControlAffineSystem E (EuclideanSpace ℝ ι)} {l h : ι → ℝ}
    (ha : A.inputs = (InputBox.euclidean l h).inputs) :
    (A.hocbfInputs b α m z).Nonempty ↔
      l ≤ h ∧ 0 ≤ A.hocbfValue b α m z ((A.hocbfRow b α m z).minCorner l h) := by
  rw [← hocbfRow_slack, ← AffineConstraint.feasible_euclidean_iff, ← ha]
  simp only [Set.nonempty_def, Set.mem_inter_iff, mem_hocbfRow_iff, mem_hocbfInputs_iff]

end SafeAutonomyCBF.ControlAffineSystem
