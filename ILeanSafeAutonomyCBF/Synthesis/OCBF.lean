module

public import ILeanSafeAutonomyCBF.OptimalControl.HardSafety
public import ILeanSafeAutonomyCBF.OptimalControl.HardFeasibility
public import ILeanSafeAutonomyCBF.OptimalControl.SoftTracking
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Joint tracking and hard constraints (8.28)–(8.34)

Budgets default to zero. Derivatives of the target are evaluated at the
measured state. Use a differentiable target to interpret the resulting row.
Only the tracking inequality is relaxed. All input bounds remain hard.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP

structure OCBFSpec (E σ κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  rows : HardSpec σ κ
  output : E →L[ℝ] ℝ
  target : ℝ × E → ℝ
  rate : ℝ
  rate_pos : 0 < rate
  weight : ℝ
  nonneg : 0 ≤ weight
  softBudget : ℝ → ℝ := 0
  hardBudget : ℝ → ℝ := 0

namespace Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (t : ℝ) (x : E)

/-- Equation (8.32) with reference motion included in the drift. -/
def softRow (P : FreeOCP E U ι κ σ) (C : OCBFSpec E σ κ) (t : ℝ) (x : E) :
    AffineConstraint U :=
  let y := MovingTarget.error C.output C.target (t, x)
  ⟨(2 * y) • MovingTarget.inputRow P.sys C.output C.target (t, x),
    -(2 * y * MovingTarget.nominal P.sys C.output C.target (t, x) 0 +
      C.rate * y ^ 2 + 2 * |y| * C.softBudget t)⟩

/-- The upper-bound convention of (8.33)–(8.34) reverses the input slope. -/
def hardRow (P : FreeOCP E U ι κ σ) (C : OCBFSpec E σ κ) (t : ℝ) (x : E)
    (j : HardRow σ κ) : AffineConstraint U :=
  ⟨-P.hardSlope C.rows j t x,
    P.hardValue C.rows j t x 0 - ‖P.hardGradient C.rows j t x‖ * C.hardBudget t⟩

/-- Point problem. The effort uses the input reference at this state. -/
def ocbf : PointProblem U :=
  BarrierQP.problem P.sys.inputs (hardRow P C t x) (softRow P C t x)
    (fun u ↦ ‖u - D.reference t x‖ ^ 2) C.weight C.nonneg

theorem ocbf_cost (u : U) (δ : ℝ) :
    (D.ocbf C t x).cost (u, δ) = ‖u - D.reference t x‖ ^ 2 + C.weight * δ ^ 2 := rfl

theorem hardRow_iff (P : FreeOCP E U ι κ σ) (C : OCBFSpec E σ κ)
    (t : ℝ) (x : E) (j : HardRow σ κ) (u : U) :
    u ∈ (hardRow P C t x j).inputs ↔
      ‖P.hardGradient C.rows j t x‖ * C.hardBudget t ≤ P.hardValue C.rows j t x u := by
  change -P.hardSlope C.rows j t x u ≤ _ - _ ↔ _
  rw [P.hardValue_affine C.rows j t x u]
  constructor <;> intro h <;> linarith only [h]

theorem ocbf_hard :
    (D.ocbf C t x).hard = P.hardInputs C.rows (C.hardBudget t) t x := by
  ext u
  change u ∈ jointInputs P.sys.inputs (fun j ↦ (hardRow P C t x j).inputs) ↔ _
  rw [mem_jointInputs]
  exact and_congr_right' (forall_congr' fun j ↦ hardRow_iff P C t x j u)

theorem ocbf_residual (u : U) :
    (D.ocbf C t x).residual u =
      2 * MovingTarget.error C.output C.target (t, x) *
        MovingTarget.nominal P.sys C.output C.target (t, x) u +
      C.rate * MovingTarget.error C.output C.target (t, x) ^ 2 +
      2 * |MovingTarget.error C.output C.target (t, x)| * C.softBudget t := by
  change (softRow P C t x).linear u - (softRow P C t x).bound = _
  simp only [softRow, smul_apply, smul_eq_mul]
  rw [MovingTarget.nominal_affine P.sys C.output C.target (t, x) u]
  ring

theorem ocbf_feasible_iff (u : U) (δ : ℝ) :
    (D.ocbf C t x).Feasible (u, δ) ↔
      u ∈ P.hardInputs C.rows (C.hardBudget t) t x ∧
      u ∈ softInputs (P := P) C.output C.target C.rate (C.softBudget t) (fun _ ↦ δ) t x := by
  rw [PointProblem.Feasible, ocbf_hard, ocbf_residual]
  rfl

theorem ocbf_isFeasible_iff :
    (D.ocbf C t x).IsFeasible ↔ (P.hardInputs C.rows (C.hardBudget t) t x).Nonempty := by
  rw [PointProblem.isFeasible_iff, ocbf_hard]

/-- Remark 8.1: test feasibility at zero slack. Active inequalities are allowed. -/
theorem ocbf_exact_unique (hβ : 0 < C.weight)
    (hf : (D.ocbf C t x).Feasible (D.reference t x, 0)) :
    ∀ z, (D.ocbf C t x).IsOptimal z ↔ z = (D.reference t x, 0) := by
  have hz : (D.ocbf C t x).cost (D.reference t x, 0) = 0 := by simp [ocbf_cost]
  rintro ⟨u, δ⟩
  constructor
  · intro h
    have he := h.2 _ hf
    rw [hz, ocbf_cost] at he
    have hn := sq_nonneg ‖u - D.reference t x‖
    have hp := mul_nonneg hβ.le (sq_nonneg δ)
    have hu : ‖u - D.reference t x‖ ^ 2 = 0 := by linarith
    have hd : C.weight * δ ^ 2 = 0 := by linarith
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu)))
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hd).resolve_left hβ.ne'))
  · intro h
    rw [h]
    refine ⟨hf, ?_⟩
    rintro ⟨v, e⟩ _
    rw [hz, ocbf_cost]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hβ.le (sq_nonneg _))

end Tracking

end SafeAutonomyCBF.FreeOCP
