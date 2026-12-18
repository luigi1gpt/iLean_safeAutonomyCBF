module

public import ILeanSafeAutonomyCBF.Constraints.InputGeometry
import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-! # Single-row feasibility margins for §4.1

For a row `linear u ≤ bound`, maximize the slack by minimizing the linear
part. On an ordinary Euclidean box the minimizer is an explicit corner.
Different rows may select different corners.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.AffineConstraint

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Signed slack, positive on the strict side of the row. -/
def slack (row : AffineConstraint U) (u : U) : ℝ := row.bound - row.linear u

/-- Real supremum of the slack. Using it as a feasibility test requires
nonemptiness and attainment, for example on a nonempty compact set. -/
def margin (row : AffineConstraint U) (D : Set U) : ℝ := sSup (row.slack '' D)

private theorem margin_eq (row : AffineConstraint U) {D : Set U} {u : U} (hu : u ∈ D)
    (hm : ∀ v ∈ D, row.slack v ≤ row.slack u) : row.margin D = row.slack u := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨u, hu, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hm v hv

/-- A prescribed slack is attainable on a compact nonempty input set
exactly when it does not exceed the margin. -/
theorem le_margin_iff (row : AffineConstraint U) {D : Set U} (hc : IsCompact D)
    (hne : D.Nonempty) {δ : ℝ} :
    δ ≤ row.margin D ↔ ∃ u ∈ D, δ ≤ row.slack u := by
  have hcont : Continuous row.slack := continuous_const.sub row.linear.continuous
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  rw [row.margin_eq hu (isMaxOn_iff.mp hm)]
  exact ⟨fun h ↦ ⟨u, hu, h⟩, fun ⟨v, hv, h⟩ ↦ h.trans (isMaxOn_iff.mp hm v hv)⟩

/-- Zero margin permits contact with the boundary. -/
theorem feasible_iff_margin_nonneg (row : AffineConstraint U) {D : Set U}
    (hc : IsCompact D) (hne : D.Nonempty) :
    (D ∩ row.inputs).Nonempty ↔ 0 ≤ row.margin D := by
  rw [row.le_margin_iff hc hne]
  simp only [slack, sub_nonneg]
  rfl

variable {ι : Type*} [Fintype ι] (row : AffineConstraint (EuclideanSpace ℝ ι))

/-- Select the lower endpoint at a nonnegative coefficient and the upper
endpoint at a negative coefficient. Zero coefficients allow either choice. -/
def minCorner (l h : ι → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ if 0 ≤ row.linear (EuclideanSpace.basisFun ι ℝ i) then l i else h i

variable {l h : ι → ℝ}

/-- The minimizing corner respects all the bounds, including fixed coordinates. -/
theorem minCorner_mem (hlh : l ≤ h) : row.minCorner l h ∈ (InputBox.euclidean l h).inputs := by
  intro i
  change l i ≤ (if _ then l i else h i) ∧ (if _ then l i else h i) ≤ h i
  split
  · exact ⟨le_rfl, hlh i⟩
  · exact ⟨hlh i, le_rfl⟩

/-- Exact margin obtained by evaluating a single explicit input. -/
theorem margin_euclidean (hlh : l ≤ h) :
    row.margin (InputBox.euclidean l h).inputs = row.slack (row.minCorner l h) := by
  apply row.margin_eq (row.minCorner_mem hlh)
  intro u hu
  apply sub_le_sub_left
  let e := EuclideanSpace.basisFun ι ℝ
  have decomp (v : EuclideanSpace ℝ ι) : row.linear v = ∑ i, v i * row.linear (e i) := by
    calc
      _ = row.linear (∑ i, e.repr v i • e i) := congrArg row.linear (e.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, e, EuclideanSpace.basisFun_repr]
  rw [decomp, decomp u]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hl, hh⟩ := InputBox.mem_euclidean.mp hu i
  change (if 0 ≤ row.linear (e i) then l i else h i) * _ ≤ _
  split
  · exact mul_le_mul_of_nonneg_right hl ‹_›
  · exact mul_le_mul_of_nonpos_right hh (le_of_not_ge ‹_›)

/-- Exact pointwise feasibility test, including inconsistent bounds. -/
theorem feasible_euclidean_iff :
    ((InputBox.euclidean l h).inputs ∩ row.inputs).Nonempty ↔
      l ≤ h ∧ 0 ≤ row.slack (row.minCorner l h) := by
  by_cases hlh : l ≤ h
  · rw [row.feasible_iff_margin_nonneg (InputBox.isCompact_euclidean l h)
      ⟨_, row.minCorner_mem hlh⟩, row.margin_euclidean hlh, and_iff_right hlh]
  · exact ⟨fun ⟨u, hu, _⟩ ↦ (hlh fun i ↦ (hu i).1.trans (hu i).2).elim,
      fun h ↦ (hlh h.1).elim⟩

end SafeAutonomyCBF.AffineConstraint
