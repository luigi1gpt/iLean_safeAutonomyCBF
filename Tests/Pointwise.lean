module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equation (2.21) at a fixed state of the scalar integrator

At x = 1 the hard constraints are -1 ≤ u ≤ 1 and u + 1 ≥ 0. With V(x) = x²
and ε = 2, the relaxed constraint is 2u + 2 ≤ δ. The objective u² + δ²
attains 4/5 at (-4/5, 2/5), so the optimal slack is strictly positive.
-/

open Set SafeAutonomyCBF Examples.SingleIntegrator

namespace PointwiseTests

noncomputable section

def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-1) 1
  sys := { integrator with
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := (InputBox.scalar (-1) 1).isClosed_inputs }
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

theorem residual (u : ℝ) : (D.pointwise 1).residual u = 2 * u + 2 := by
  have hV : D.V = quadratic := by
    funext x
    change (x - 0) * (x - 0) = x ^ 2
    rw [sub_zero, sq]
  change integrator.clfValue D.V 2 1 u = _
  rw [hV, quadratic_value]
  norm_num

theorem cost (u δ : ℝ) : (D.pointwise 1).cost (u, δ) = u ^ 2 + δ ^ 2 := by
  change ‖u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

theorem feasible : (D.pointwise 1).Feasible (-4 / 5, 2 / 5) := by
  apply (D.pointwise_feasible_iff 1).mpr
  refine ⟨?_, ?_, ?_⟩
  · change (-4 / 5 : ℝ) ∈ (InputBox.scalar (-1) 1).inputs
    norm_num
  · change 0 ≤ integrator.cbfValue id id 1 (-4 / 5)
    norm_num [value]
  · change (D.pointwise 1).residual (-4 / 5) ≤ 2 / 5
    norm_num [residual]

example : (-4 / 5 : ℝ) ∈ P.sys.barrierInputs P.b D.α D.V D.ε 1 (2 / 5) :=
  (D.pointwise_mem_iff 1).mp feasible

theorem nonempty : (D.pointwise 1).IsFeasible :=
  (D.pointwise_isFeasible_iff 1).mpr ⟨_, feasible.1⟩

theorem certificate : P.sys.IsCBFWith P.b D.α := by
  refine ⟨P.smooth, D.classK, ?_, barrier.regular⟩
  intro x hx
  have hu : (0 : ℝ) ∈ P.sys.inputs := by
    change (0 : ℝ) ∈ (InputBox.scalar (-1) 1).inputs
    norm_num
  refine le_iSup_of_le (⟨0, hu⟩ : P.sys.inputs) (EReal.coe_nonneg.mpr ?_)
  change 0 ≤ integrator.cbfValue id id x 0
  rw [value, zero_add]
  exact hx

example (x : ℝ) (hx : 0 ≤ x) : (D.pointwise x).IsFeasible :=
  D.pointwise_isFeasible_of_cbf x (InputBox.isCompact_scalar (-1) 1) certificate hx

example : (D.pointwise 1).IsQuadraticProgram (Option Unit × Bool) :=
  D.pointwise_isQP 1 isQuadraticObjective_norm_sq

example : ConvexOn ℝ (D.pointwise 1).feasibleSet (D.pointwise 1).cost :=
  (convexOn_quadraticCost (U := ℝ) zero_le_one).subset (subset_univ _) (D.pointwise_convex 1)

example : (D.pointwise 1).HasOptimum :=
  D.pointwise_hasOptimum 1 (InputBox.isCompact_scalar (-1) 1) nonempty
    (continuous_norm.pow 2)

theorem minimum : (D.pointwise 1).cost (-4 / 5, 2 / 5) = 4 / 5 := by
  norm_num [cost]

/-- Expand the squared distance to the candidate and use the relaxed inequality. -/
theorem optimal : (D.pointwise 1).IsOptimal (-4 / 5, 2 / 5) := by
  refine ⟨feasible, ?_⟩
  rintro ⟨u, δ⟩ h
  have hrow : 2 * u + 2 ≤ δ := by rw [← residual]; exact h.2
  rw [minimum, cost]
  linarith [sq_nonneg (u + 4 / 5), sq_nonneg (δ - 2 / 5)]

example : (D.pointwise 1).bestSlack (-4 / 5) = 2 / 5 :=
  (optimal.slack zero_lt_one).symm

example : IsMinOn (D.pointwise 1).reducedCost (D.pointwise 1).hard (-4 / 5) := by
  have hδ : (2 / 5 : ℝ) = (D.pointwise 1).bestSlack (-4 / 5) := optimal.slack zero_lt_one
  exact (((D.pointwise 1).isOptimal_bestSlack_iff _).mp (hδ ▸ optimal)).2

theorem unique {z : ℝ × ℝ} (h : (D.pointwise 1).IsOptimal z) :
    z = (-4 / 5, 2 / 5) := by
  have hu := D.pointwise_hasUniqueOptimum 1 (InputBox.isCompact_scalar (-1) 1) nonempty
    zero_lt_one (fun _ ↦ rfl)
  exact ExistsUnique.unique hu h optimal

/-- Holding x = 1 with u = 0 and δ = 2 gives a feasible trajectory of (2.20). -/
theorem hold : D.Feasible (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 2) := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (0 + 0) (Icc 0 1) t
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _
  · intro t _
    change (0 : ℝ) ∈ (InputBox.scalar (-1) 1).inputs
    norm_num
  · intro t _
    change 0 ≤ integrator.cbfValue id id 1 0
    norm_num [value]
  · intro t _
    change (D.pointwise 1).residual 0 ≤ 2
    norm_num [residual]

/-- A feasible trajectory supplies a feasible decision, which need not minimize (2.21). -/
example : (D.pointwise 1).Feasible (0, 2) ∧ ¬ (D.pointwise 1).IsOptimal (0, 2) := by
  refine ⟨hold.pointwise_feasible (left_mem_Icc.mpr P.T_pos.le), ?_⟩
  intro h
  have hcost := h.2 _ feasible
  norm_num [minimum, cost] at hcost

-- A negative residual permits negative slack. The unique best slack is zero.
def Q : PointProblem ℝ where
  hard := Icc (-1) 1
  residual := fun u ↦ u - 1
  effort := fun u ↦ u ^ 2
  weight := 1
  weight_nonneg := zero_le_one

example : Q.Feasible (0, -1) ∧ Q.bestSlack 0 = 0 ∧ Q.IsOptimal (0, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Q, PointProblem.Feasible]
  · norm_num [Q, PointProblem.bestSlack]
  · norm_num [Q, PointProblem.Feasible]
  · intro z _
    simpa [Q, PointProblem.cost] using add_nonneg (sq_nonneg z.1) (sq_nonneg z.2)

example {δ : ℝ} (h : -1 ≤ δ) : Q.cost (0, δ) = Q.reducedCost 0 ↔ δ = 0 := by
  have hr : Q.residual 0 ≤ δ := by simpa [Q] using h
  rw [Q.cost_eq_reducedCost_iff zero_lt_one hr]
  norm_num [Q, PointProblem.bestSlack]

/-- CON-015. Fixing the second input at zero still gives a compact box. -/
theorem compact_flat_box : IsCompact (InputBox.euclidean ![-1, 0] ![1, 0]).inputs :=
  InputBox.isCompact_euclidean ![-1, 0] ![1, 0]

/-- OPT-001. Continuity alone needs no sign constraint on the coefficient.
This negative weight is outside the admissible data of a pointwise QP. -/
theorem continuous_negative_weight :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖z.1‖ ^ 2 - z.2 ^ 2) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (continuous_quadraticCost (U := EuclideanSpace ℝ (Fin 2)) (-1))

end

end PointwiseTests
