module

public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram
import ILeanSafeAutonomyCBF.Constraints.InputGeometry
import ILeanSafeAutonomyCBF.Optimization.QuadraticCost
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Scalar tracking with one affine relaxed row (§4.3)

After intersecting the hard rows, the force lies in a possibly empty closed
interval. A state-dependent offset and scale convert force into acceleration.
At a fixed state they are constants. The soft row may be active and the
decision set need not be bounded in the slack coordinate.
-/

public section

open Set

namespace SafeAutonomyCBF.PointProblem

/-- A QP in the library has a convex feasible set even when its objective
is indefinite. The finite affine description is enough. -/
theorem IsQuadraticProgram.convex {U κ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Q : PointProblem U} (h : Q.IsQuadraticProgram κ) : Convex ℝ Q.feasibleSet := by
  obtain ⟨rows, he⟩ := h.2.2.2
  rw [he, jointInputs, univ_inter]
  exact convex_iInter fun i ↦ (rows i).convex_inputs

/-- With zero weight, raising the slack preserves feasibility and cost, so
there cannot be a unique optimal pair. No assumptions on the effort are needed. -/
theorem HasUniqueOptimum.weight_pos {U : Type*} {Q : PointProblem U}
    (h : Q.HasUniqueOptimum) : 0 < Q.weight := by
  obtain ⟨z, hz, huniq⟩ := h
  refine lt_of_le_of_ne Q.weight_nonneg fun he ↦ ?_
  have hs : z.2 < z.2 + 1 := lt_add_one _
  have heq := huniq (z.1, z.2 + 1)
    ⟨⟨hz.1.1, hz.1.2.trans hs.le⟩, fun y hy ↦ by
      simpa only [cost, ← he, zero_mul, add_zero] using hz.2 y hy⟩
  exact hs.ne' (congrArg Prod.snd heq)

variable {Q : PointProblem ℝ} {lo hi r m a b : ℝ}

/-- Two hard bounds and one relaxed affine inequality suffice. The lower
bound has a negative input coefficient and a negated right-hand side. -/
theorem isQuadraticProgram_relaxed_Icc (hd : Q.hard = Icc lo hi)
    (he : ∀ u, Q.effort u = ((u - r) / m) ^ 2) (hs : ∀ u, Q.residual u = a * u + b) :
    Q.IsQuadraticProgram (Option Bool) := by
  let f := ContinuousLinearMap.id ℝ ℝ
  have hq : IsQuadraticObjective Q.effort := by
    refine ⟨(m⁻¹ ^ 2) • f.smulRight f, (-2 * r * m⁻¹ ^ 2) • f, (r / m) ^ 2, fun u ↦ ?_⟩
    change Q.effort u = m⁻¹ ^ 2 * (u * u) + -2 * r * m⁻¹ ^ 2 * u + (r / m) ^ 2
    rw [he]
    ring
  let π₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let rows : Option Bool → AffineConstraint (ℝ × ℝ)
    | none => ⟨a • π₁ - π₂, -b⟩
    | some false => ⟨-π₁, -lo⟩
    | some true => ⟨π₁, hi⟩
  refine ⟨inferInstance, inferInstance, Q.quadratic_cost hq, rows, ?_⟩
  ext z
  change Q.Feasible z ↔ _
  rw [Feasible, hd, hs, mem_jointInputs, and_iff_right (mem_univ _)]
  have hsoft : a * z.1 + b ≤ z.2 ↔ z ∈ (rows none).inputs := by
    change _ ↔ a * z.1 - z.2 ≤ -b
    rw [← le_sub_iff_add_le, sub_le_iff_le_add, sub_eq_neg_add]
  constructor
  · rintro ⟨⟨hl, hu⟩, h⟩ (_ | (_ | _))
    · exact hsoft.mp h
    · exact neg_le_neg hl
    · exact hu
  · intro hf
    exact ⟨⟨neg_le_neg_iff.mp (hf (some false)), hf (some true)⟩, hsoft.mpr (hf none)⟩

/-- Nonemptiness of the closed interval exactly characterizes attainment.
Compactness is used after eliminating the slack, even for zero weight. -/
theorem hasOptimum_iff_relaxed_Icc (hd : Q.hard = Icc lo hi)
    (he : ∀ u, Q.effort u = ((u - r) / m) ^ 2) (hs : ∀ u, Q.residual u = a * u + b) :
    Q.HasOptimum ↔ lo ≤ hi := by
  have hf : Q.IsFeasible ↔ lo ≤ hi := by rw [Q.isFeasible_iff, hd, nonempty_Icc]
  constructor
  · rintro ⟨z, hz⟩
    exact hf.mp ⟨z, hz.1⟩
  · intro h
    apply Q.hasOptimum_of_compact (hf.mpr h) (hd.symm ▸ isCompact_Icc)
    · rw [funext he]
      exact (((continuous_id.sub continuous_const).div_const _).pow 2).continuousOn
    · rw [funext hs]
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn

private theorem strict_tracking (he : ∀ u, Q.effort u = ((u - r) / m) ^ 2)
    (hm : 0 < m) (hp : 0 < Q.weight) :
    StrictConvexOn ℝ univ Q.cost := by
  let T : ℝ × ℝ → ℝ × ℝ := fun z ↦ ((z.1 - r) / m, z.2)
  have hc (z : ℝ × ℝ) : Q.cost z = ‖(T z).1‖ ^ 2 + Q.weight * (T z).2 ^ 2 := by
    rw [cost, he, Real.norm_eq_abs, sq_abs]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy s t h₁ h₂ hst
  have hn : T x ≠ T y := by
    intro h
    have hu : (x.1 - r) / m = (y.1 - r) / m := congrArg Prod.fst h
    rw [div_left_inj₀ hm.ne', sub_left_inj] at hu
    have hδ := congrArg Prod.snd h
    exact hxy (Prod.ext hu hδ)
  have ht : T (s • x + t • y) = s • T x + t • T y := by
    refine Prod.ext ?_ rfl
    change (s * x.1 + t * y.1 - r) / m = s * ((x.1 - r) / m) + t * ((y.1 - r) / m)
    obtain rfl := eq_sub_of_add_eq hst
    ring
  rw [hc, hc, hc, ht]
  exact (strictConvexOn_quadraticCost hp).2 (mem_univ _) (mem_univ _) hn h₁ h₂ hst

/-- A positive scale and positive slack penalty give a unique full decision
exactly on nonempty intervals. This includes singleton inputs and active slack. -/
theorem hasUniqueOptimum_iff_relaxed_Icc (hd : Q.hard = Icc lo hi)
    (he : ∀ u, Q.effort u = ((u - r) / m) ^ 2) (hs : ∀ u, Q.residual u = a * u + b)
    (hm : 0 < m) (hp : 0 < Q.weight) :
    Q.HasUniqueOptimum ↔ lo ≤ hi := by
  have ho := hasOptimum_iff_relaxed_Icc hd he hs
  refine ⟨fun h ↦ ho.mp (ExistsUnique.exists h), fun h ↦ ?_⟩
  exact (ho.mpr h).unique_of_strictConvexOn ((strict_tracking he hm hp).subset
    (subset_univ _) (isQuadraticProgram_relaxed_Icc hd he hs).convex)

end SafeAutonomyCBF.PointProblem
