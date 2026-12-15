module

public import ILeanSafeAutonomyCBF.Constraints.JointFeasibility
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Order.Lattice

set_option linter.style.header false

/-! # Pointwise optimization with a scalar soft constraint

The slack is free in ℝ subject to a lower bound. Even when the hard input set
is compact, the lifted feasible set can be unbounded. Minimizing over the slack
first permits an existence proof on the input space alone.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

/-- An objective of degree at most two, with arbitrary linear and constant parts.
This algebraic condition alone imposes no convexity. -/
def IsQuadraticObjective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) : Prop :=
  ∃ (A : X →L[ℝ] X →L[ℝ] ℝ) (b : X →L[ℝ] ℝ) (c : ℝ), ∀ x, f x = A x x + b x + c

/-- Squared norm is quadratic for real inner product spaces. -/
theorem isQuadraticObjective_norm_sq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    IsQuadraticObjective (fun x : X ↦ ‖x‖ ^ 2) := by
  refine ⟨innerSL ℝ, 0, 0, fun x ↦ ?_⟩
  change ‖x‖ ^ 2 = inner ℝ x x + 0 + 0
  rw [real_inner_self_eq_norm_sq, add_zero, add_zero]

/-- Data for a pointwise decision (u, δ) with one relaxable inequality. -/
structure PointProblem (U : Type*) where
  hard : Set U
  residual : U → ℝ
  effort : U → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

namespace PointProblem

variable {U : Type*} (Q : PointProblem U)

/-- Cost at a single decision, without integration. -/
def cost (z : U × ℝ) : ℝ := Q.effort z.1 + Q.weight * z.2 ^ 2

/-- The same input must satisfy the hard constraints and the relaxed row. -/
def Feasible (z : U × ℝ) : Prop := z.1 ∈ Q.hard ∧ Q.residual z.1 ≤ z.2

/-- The full feasible set, including the slack coordinate. -/
def feasibleSet : Set (U × ℝ) := {z | Q.Feasible z}

/-- Existence of a feasible pair. -/
def IsFeasible : Prop := ∃ z, Q.Feasible z

/-- A global minimizer must itself be feasible. -/
def IsOptimal (z : U × ℝ) : Prop :=
  Q.Feasible z ∧ ∀ y, Q.Feasible y → Q.cost z ≤ Q.cost y

/-- Attainment of the minimum. -/
def HasOptimum : Prop := ∃ z, Q.IsOptimal z

/-- Uniqueness concerns the full pair. -/
def HasUniqueOptimum : Prop := ∃! z, Q.IsOptimal z

/-- Projection of zero onto the allowed slack ray. -/
def bestSlack (u : U) : ℝ := max 0 (Q.residual u)

/-- Cost after minimizing over the slack. -/
def reducedCost (u : U) : ℝ := Q.cost (u, Q.bestSlack u)

/-- No hard-feasible input is lost by imposing a freely relaxed row. -/
theorem exists_slack_iff (u : U) : (∃ δ, Q.Feasible (u, δ)) ↔ u ∈ Q.hard :=
  ⟨fun ⟨_, h⟩ ↦ h.1, fun hu ↦ ⟨Q.bestSlack u, hu, le_max_right _ _⟩⟩

/-- The hard input set alone controls nonemptiness. -/
theorem isFeasible_iff : Q.IsFeasible ↔ Q.hard.Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.1, hz.1⟩
  · rintro ⟨u, hu⟩
    exact ⟨(u, Q.bestSlack u), hu, le_max_right _ _⟩

/-- The canonical slack gives a lower bound, including for zero weight. -/
theorem reducedCost_le {u : U} {δ : ℝ} (h : Q.residual u ≤ δ) :
    Q.reducedCost u ≤ Q.cost (u, δ) := by
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ Q.weight_nonneg
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (show 0 ≤ Q.bestSlack u from le_max_left _ _)]
  exact max_le (abs_nonneg _) (h.trans (le_abs_self _))

/-- With positive weight, equality forces the unique best slack for this input. -/
theorem cost_eq_reducedCost_iff (hp : 0 < Q.weight) {u : U} {δ : ℝ}
    (h : Q.residual u ≤ δ) : Q.cost (u, δ) = Q.reducedCost u ↔ δ = Q.bestSlack u := by
  refine ⟨fun he ↦ ?_, by rintro rfl; rfl⟩
  have hs : |δ| = |Q.bestSlack u| := by
    have heq : Q.weight * δ ^ 2 = Q.weight * Q.bestSlack u ^ 2 := add_left_cancel he
    have hs := mul_left_cancel₀ hp.ne' heq
    exact le_antisymm (sq_le_sq.mp hs.le) (sq_le_sq.mp hs.ge)
  rcases le_total (Q.residual u) 0 with hn | hn
  · rw [bestSlack, max_eq_left hn, abs_zero, abs_eq_zero] at hs
    simpa [bestSlack, max_eq_left hn] using hs
  · rwa [abs_of_nonneg (hn.trans h), abs_of_nonneg (show 0 ≤ Q.bestSlack u from
      le_max_left _ _)] at hs

/-- Solving the reduced problem with the canonical slack solves the full problem. -/
theorem isOptimal_bestSlack_iff (u : U) :
    Q.IsOptimal (u, Q.bestSlack u) ↔ u ∈ Q.hard ∧ IsMinOn Q.reducedCost Q.hard u := by
  constructor
  · rintro ⟨hf, hmin⟩
    exact ⟨hf.1, isMinOn_iff.mpr fun v hv ↦
      hmin (v, Q.bestSlack v) ⟨hv, le_max_right _ _⟩⟩
  · rintro ⟨hu, hmin⟩
    exact ⟨⟨hu, le_max_right _ _⟩, fun y hy ↦
      (isMinOn_iff.mp hmin y.1 hy.1).trans (Q.reducedCost_le hy.2)⟩

/-- A global optimum cannot waste a positive slack penalty. -/
theorem IsOptimal.slack {Q : PointProblem U} {z : U × ℝ} (h : Q.IsOptimal z)
    (hp : 0 < Q.weight) : z.2 = Q.bestSlack z.1 :=
  (Q.cost_eq_reducedCost_iff hp h.1.2).mp (le_antisymm
    (h.2 (z.1, Q.bestSlack z.1) ⟨h.1.1, le_max_right _ _⟩) (Q.reducedCost_le h.1.2))

/-- Existence needs compactness only on the hard input set. -/
theorem hasOptimum_of_compact [TopologicalSpace U] (hne : Q.IsFeasible)
    (hc : IsCompact Q.hard) (he : ContinuousOn Q.effort Q.hard)
    (hr : ContinuousOn Q.residual Q.hard) : Q.HasOptimum := by
  have hcont : ContinuousOn Q.reducedCost Q.hard :=
    he.add (continuousOn_const.mul (((continuousOn_const (c := (0 : ℝ))).sup hr).pow 2))
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn (Q.isFeasible_iff.mp hne) hcont
  exact ⟨_, (Q.isOptimal_bestSlack_iff u).mpr ⟨hu, hmin⟩⟩

/-- Strict convexity on the feasible set gives uniqueness once existence is known. -/
theorem HasOptimum.unique_of_strictConvexOn [AddCommGroup U] [Module ℝ U]
    {Q : PointProblem U} (h : Q.HasOptimum)
    (hstrict : StrictConvexOn ℝ Q.feasibleSet Q.cost) : Q.HasUniqueOptimum := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz, fun y hy ↦ hstrict.eq_of_isMinOn
    (isMinOn_iff.mpr hy.2) (isMinOn_iff.mpr hz.2) hy.1 hz.1⟩

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A finite-dimensional QP has a quadratic objective and a finite family
of affine inequalities on the full decision. The row type is explicit. -/
def IsQuadraticProgram (κ : Type*) : Prop :=
  FiniteDimensional ℝ U ∧ Finite κ ∧ IsQuadraticObjective Q.cost ∧
    ∃ rows : κ → AffineConstraint (U × ℝ),
      Q.feasibleSet = jointInputs univ fun i ↦ (rows i).inputs

/-- Adding the squared slack term to quadratic effort preserves quadraticity. -/
theorem quadratic_cost (he : IsQuadraticObjective Q.effort) : IsQuadraticObjective Q.cost := by
  obtain ⟨A, b, c, he⟩ := he
  let π₁ := ContinuousLinearMap.fst ℝ U ℝ
  let π₂ := ContinuousLinearMap.snd ℝ U ℝ
  refine ⟨A.bilinearComp π₁ π₁ + Q.weight • π₂.smulRight π₂, b.comp π₁, c, fun z ↦ ?_⟩
  change Q.effort z.1 + Q.weight * z.2 ^ 2 =
    A z.1 z.1 + Q.weight * (z.2 * z.2) + b z.1 + c
  rw [he, sq, add_right_comm _ c, add_right_comm _ (b z.1)]

end PointProblem

end SafeAutonomyCBF
