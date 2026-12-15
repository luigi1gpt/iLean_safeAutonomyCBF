module

public import ILeanSafeAutonomyCBF.Constraints.Affine
public import ILeanSafeAutonomyCBF.Constraints.InputBox
public import Mathlib.Analysis.Convex.Basic

set_option linter.style.header false

/-! # Geometry of the hard input constraints in (2.21)

The general coordinate box is convex. Compactness below uses the standard
coordinates of a scalar or finite-dimensional Euclidean input.
-/

public section

namespace SafeAutonomyCBF

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {ι : Type*}

/-- An affine inequality defines a closed set, even when the linear part vanishes. -/
theorem AffineConstraint.isClosed_inputs (row : AffineConstraint U) : IsClosed row.inputs :=
  isClosed_le row.linear.continuous continuous_const

/-- Each row defines a convex set of allowed inputs. -/
theorem AffineConstraint.convex_inputs (row : AffineConstraint U) : Convex ℝ row.inputs :=
  (convex_Iic row.bound).linear_preimage row.linear.toLinearMap

/-- An arbitrary intersection of two-sided linear bounds is convex. -/
theorem InputBox.convex_inputs (B : InputBox U ι) : Convex ℝ B.inputs := by
  rw [inputs, Set.ofPred_forall]
  exact convex_iInter fun i ↦
    (convex_Icc (B.lower i) (B.upper i)).linear_preimage (B.coord i).toLinearMap

/-- A scalar box is compact, including the empty and singleton cases. -/
theorem InputBox.isCompact_scalar (l h : ℝ) : IsCompact (InputBox.scalar l h).inputs := by
  rw [show (InputBox.scalar l h).inputs = Set.Icc l h from Set.ext fun _ ↦ mem_scalar]
  exact isCompact_Icc

/-- A finite Euclidean input box is compact without a consistency assumption on its bounds. -/
theorem InputBox.isCompact_euclidean [Fintype ι] (l h : ι → ℝ) :
    IsCompact (InputBox.euclidean l h).inputs := by
  let e := PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)
  have he : (InputBox.euclidean l h).inputs = e ⁻¹' Set.Icc l h := by
    ext u
    rw [mem_euclidean]
    exact forall_and
  exact he ▸ e.isCompact_preimage.mpr isCompact_Icc

end SafeAutonomyCBF
