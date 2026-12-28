module

public import ILeanSafeAutonomyCBF.EventDriven.Program
public import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# From the event objective to the original OCP

In (7.17) the integral of the squared slack replaces the terminal penalty
of (2.17). On the same path with the same quadratic effort, their difference
governs the ordering. Optimality over the full OCP also requires comparison
with every integrable feasible competitor, including time-varying controls.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace SafeAutonomyCBF.EventDriven.Program

variable {E U κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : E → U → E} {T : ℝ} {x₀ : E} {x y : ℝ → E} {u v : ℝ → U}
  {δ η : ℝ → ℝ} {z : (κ → ℝ) × ℝ} {w : κ → ℝ} {d : ℝ}

/-- The initial decision of an actual hold satisfies the frozen constraints. -/
theorem FeasibleOn.start_feasible [Fintype κ] {Q : Program E U κ}
    (h : Q.FeasibleOn T F x₀ x y w δ) :
    Q.point.Feasible (w, δ 0) := by
  have ht := Set.left_mem_Icc.mpr h.duration.le
  refine (Q.feasible_iff _ _).mpr ⟨h.run.admissible 0 ht, h.robust, ?_⟩
  simpa only [h.model_start] using h.relaxed 0 ht

variable (Q : Program E U κ)

/-- A frozen minimizer that survives the hold is best among feasible constant
pairs on that hold. This does not compare it with time-varying slacks. -/
theorem const_hold_le_of_optimal [Fintype κ]
    (ho : Q.point.IsOptimal (w, d))
    (h : Q.FeasibleOn T F x₀ x y w (fun _ ↦ d))
    {x' y' : ℝ → E} {w' : κ → ℝ} {d' : ℝ}
    (h' : Q.FeasibleOn T F x₀ x' y' w' (fun _ ↦ d')) :
    Q.integral T (fun _ ↦ command Q.dir w) (fun _ ↦ d) ≤
      Q.integral T (fun _ ↦ command Q.dir w') (fun _ ↦ d') :=
  ((Q.optimal_iff_const_integral h.duration w d).mp ho).2 w' d' h'.start_feasible

section Gap

variable (P : OCP E U ι)

/-- Terminal penalty less the integrated slack penalty. Both objectives
use the original horizon, and their two penalty weights may differ. -/
def penaltyGap (x : ℝ → E) (δ : ℝ → ℝ) : ℝ :=
  P.weight * ‖x P.T - P.target‖ ^ 2 - ∫ t in (0 : ℝ)..P.T, Q.p * δ t ^ 2

/-- For a constant slack the penalty is scaled by the duration. -/
theorem penaltyGap_const (x : ℝ → E) (d : ℝ) :
    Q.penaltyGap P x (fun _ ↦ d) =
      P.weight * ‖x P.T - P.target‖ ^ 2 - P.T * (Q.p * d ^ 2) := by
  rw [penaltyGap, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

variable (hsq : ∀ r, 0 ≤ r → P.running r = r ^ 2)
include hsq

/-- The integrability of both objectives gives that of the penalty by subtraction. -/
theorem ocp_cost_eq_integral_add_gap (x : ℝ → E) (hu : P.CostIntegrable u)
    (hδ : Q.CostIntegrable P.T u δ) :
    P.cost x u = Q.integral P.T u δ + Q.penaltyGap P x δ := by
  have he : (fun t ↦ P.running ‖u t‖) = fun t ↦ ‖u t‖ ^ 2 :=
    funext fun t ↦ hsq _ (norm_nonneg _)
  unfold OCP.CostIntegrable at hu
  rw [he] at hu
  unfold CostIntegrable at hδ
  have hi : IntervalIntegrable (fun t ↦ Q.p * δ t ^ 2) volume 0 P.T := by
    simpa only [add_sub_cancel_left] using hδ.sub hu
  unfold OCP.cost integral penaltyGap
  rw [he, intervalIntegral.integral_add hu hi]
  linarith only

/-- Comparison with the point cost is valid on each constant input path. -/
theorem ocp_cost_const [Fintype κ] (x : ℝ → E) (w : κ → ℝ) (d : ℝ) :
    P.cost x (fun _ ↦ command Q.dir w) =
      P.T * Q.point.cost (w, d) + Q.penaltyGap P x (fun _ ↦ d) := by
  rw [Q.ocp_cost_eq_integral_add_gap P hsq x intervalIntegrable_const
    (Q.integral_const P.T w d).1, (Q.integral_const P.T w d).2]

/-- Exact budget for preserving a non-strict ordering of two original costs. -/
theorem ocp_le_iff_gap (x y : ℝ → E)
    (hu : P.CostIntegrable u) (hδ : Q.CostIntegrable P.T u δ)
    (hv : P.CostIntegrable v) (hη : Q.CostIntegrable P.T v η) :
    P.cost x u ≤ P.cost y v ↔ Q.penaltyGap P x δ - Q.penaltyGap P y η ≤
      Q.integral P.T v η - Q.integral P.T u δ := by
  rw [Q.ocp_cost_eq_integral_add_gap P hsq x hu hδ,
    Q.ocp_cost_eq_integral_add_gap P hsq y hv hη]
  constructor <;> intro h <;> linarith only [h]

/-- A strict overshoot of the event advantage reverses the comparison. -/
theorem ocp_reverse_iff_gap (x y : ℝ → E)
    (hu : P.CostIntegrable u) (hδ : Q.CostIntegrable P.T u δ)
    (hv : P.CostIntegrable v) (hη : Q.CostIntegrable P.T v η) :
    P.cost y v < P.cost x u ↔ Q.integral P.T v η - Q.integral P.T u δ <
      Q.penaltyGap P x δ - Q.penaltyGap P y η := by
  rw [← not_le, ← not_le, Q.ocp_le_iff_gap P hsq x y hu hδ hv hη]

/-- A common gap preserves ordering even when the two slack profiles differ. -/
theorem ocp_le_iff_of_gap_eq (x y : ℝ → E)
    (hu : P.CostIntegrable u) (hδ : Q.CostIntegrable P.T u δ)
    (hv : P.CostIntegrable v) (hη : Q.CostIntegrable P.T v η)
    (he : Q.penaltyGap P x δ = Q.penaltyGap P y η) :
    P.cost x u ≤ P.cost y v ↔ Q.integral P.T u δ ≤ Q.integral P.T v η := by
  rw [Q.ocp_le_iff_gap P hsq x y hu hδ hv hη, he, sub_self, sub_nonneg]

/-- Assign a comparison slack to every feasible integrable competitor.
No event-feasibility restriction may silently discard an OCP competitor. -/
theorem ocp_isOptimal_iff_gap (hx : P.Feasible x u) (hu : P.CostIntegrable u)
    (hδ : Q.CostIntegrable P.T u δ) (σ : (ℝ → E) → (ℝ → U) → ℝ → ℝ)
    (hi : ∀ y v, P.Feasible y v → P.CostIntegrable v → Q.CostIntegrable P.T v (σ y v)) :
    P.IsOptimal x u ↔ ∀ y v, P.Feasible y v → P.CostIntegrable v →
      Q.penaltyGap P x δ - Q.penaltyGap P y (σ y v) ≤
        Q.integral P.T v (σ y v) - Q.integral P.T u δ := by
  constructor
  · intro ho y v hy hv
    exact (Q.ocp_le_iff_gap P hsq x y hu hδ hv (hi y v hy hv)).mp (ho.2.2 y v hy hv)
  · intro h
    exact ⟨hx, hu, fun y v hy hv ↦
      (Q.ocp_le_iff_gap P hsq x y hu hδ hv (hi y v hy hv)).mpr (h y v hy hv)⟩

end Gap

variable {P : OCP E U ι} {a c : ℝ}

/-- Use the frozen program as a lower bound for the entire OCP.
The witness can compress a time-varying control to a single decision.
Only the proposed trajectory must attain the bound. -/
theorem ocp_isOptimal_of_lower_bound [Fintype κ] (ha : 0 < a) (hf : Q.point.IsOptimal z)
    (hx : P.Feasible x u) (hi : P.CostIntegrable u)
    (ht : P.cost x u ≤ a * Q.point.cost z + c)
    (hcover : ∀ y v, P.Feasible y v → P.CostIntegrable v →
      ∃ w, Q.point.Feasible w ∧ a * Q.point.cost w + c ≤ P.cost y v) :
    P.IsOptimal x u := by
  refine ⟨hx, hi, fun y v hy hv ↦ ?_⟩
  obtain ⟨w', hw', hb⟩ := hcover y v hy hv
  exact ht.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (hf.2 _ hw') ha.le) c).trans hb)

/-- An alternative certificate using the minimum over actual holds with
integrable slack profiles. Its competitors need not have constant slack. -/
theorem ocp_isOptimal_of_hold_bound [Fintype κ] (ha : 0 < a)
    (hf : Q.IsOptimalOn P.T F x₀ x y w δ)
    (hx : P.Feasible x (fun _ ↦ command Q.dir w))
    (hi : P.CostIntegrable (fun _ ↦ command Q.dir w))
    (ht : P.cost x (fun _ ↦ command Q.dir w) ≤
      a * Q.integral P.T (fun _ ↦ command Q.dir w) δ + c)
    (hcover : ∀ r v, P.Feasible r v → P.CostIntegrable v →
      ∃ s t k η, Q.FeasibleOn P.T F x₀ s t k η ∧
        Q.CostIntegrable P.T (fun _ ↦ command Q.dir k) η ∧
        a * Q.integral P.T (fun _ ↦ command Q.dir k) η + c ≤ P.cost r v) :
    P.IsOptimal x (fun _ ↦ command Q.dir w) := by
  refine ⟨hx, hi, fun r v hr hv ↦ ?_⟩
  obtain ⟨s, t, k, η, hk, hη, hb⟩ := hcover r v hr hv
  have hm := hf.2.2 s t k η hk hη
  exact ht.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hm ha.le) c).trans hb)

end SafeAutonomyCBF.EventDriven.Program
