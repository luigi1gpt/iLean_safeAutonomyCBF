module

public import Examples.ACCQP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Equation (4.36) in coordinates

Keep the two versions of the actuator block separate. All the other rows,
the decision (force, slack), and the objective are identical.
-/

open SafeAutonomyCBF

namespace Examples.ACCResistance

@[expose] public noncomputable section

inductive Form
  | printed
  | physical

/-- Product of a two-entry row and the decision column. -/
def dot (r z : ℝ × ℝ) := r.1 * z.1 + r.2 * z.2

namespace Model

variable (A : Model) (p q vd ε w : ℝ) (hw : 0 ≤ w) (x : ℝ × ℝ)

/-- The two rows of A_limit z ≤ b_limit, with both signs visible. -/
def limitsBlock (f : Form) (z : ℝ × ℝ) : Prop :=
  dot (1, 0) z ≤ A.ca * A.mass * A.gravity ∧
    match f with
    | .printed => dot (1, 0) z ≤ -A.cd * A.mass * A.gravity
    | .physical => dot (-1, 0) z ≤ A.cd * A.mass * A.gravity

theorem printed_iff (z : ℝ × ℝ) : A.limitsBlock .printed z ↔ z.1 ≤ A.lower := by
  simp only [limitsBlock, dot, one_mul, zero_mul, add_zero]
  exact ⟨And.right, fun h ↦ ⟨h.trans A.ordered, h⟩⟩

theorem physical_iff (z : ℝ × ℝ) : A.limitsBlock .physical z ↔ z.1 ∈ A.system.inputs := by
  change _ ↔ A.lower ≤ z.1 ∧ z.1 ≤ A.upper
  simp only [limitsBlock, dot, one_mul, zero_mul, add_zero, neg_le,
    lower, upper, neg_mul, and_comm]

/-- Every other row of (4.36), including the -1 slack coefficient. -/
def matrixRows (f : Form) (z : ℝ × ℝ) : Prop :=
  A.limitsBlock f z ∧
  dot (2 * (x.1 - vd) / A.mass, -1) z ≤
    2 * (x.1 - vd) * A.resistance x.1 / A.mass - ε * (x.1 - vd) ^ 2 ∧
  dot (1 / A.mass, 0) z ≤ A.cap p q x ∧
  dot (p * q / (A.mass * (p + q)), 0) z ≤
    p * q * A.resistance x.1 / (A.mass * (p + q)) + A.candidate p q x

theorem matrix_iff (f : Form) (z : ℝ × ℝ) :
    A.matrixRows p q vd ε x f z ↔ A.limitsBlock f z ∧ A.soft vd ε x z.1 ≤ z.2 ∧
      z.1 / A.mass ≤ A.cap p q x ∧ ratio p q * (z.1 / A.mass) ≤
        ratio p q * (A.resistance x.1 / A.mass) + A.candidate p q x := by
  unfold matrixRows
  refine and_congr_right' (and_congr ?_ (and_congr ?_ ?_))
  · simp only [dot, soft, acceleration, div_eq_mul_inv]
    constructor <;> intro h <;> linarith only [h]
  · rw [show dot (1 / A.mass, 0) z = z.1 / A.mass by unfold dot; ring]
  · simp only [dot, ratio, div_eq_mul_inv, mul_inv]
    constructor <;> intro h <;> linarith only [h]

theorem physical_feasible (z : ℝ × ℝ) :
    A.matrixRows p q vd ε x .physical z ↔ (A.program p q vd ε w hw x).Feasible z := by
  rw [A.matrix_iff, A.physical_iff]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _) ∧ _
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h ↦ ⟨h.1.1, h.2, h.1.2⟩⟩

/-- Evaluate H by rows and then take the dot products in (4.36). -/
def matrixCost (z : ℝ × ℝ) :=
  let Hz := (dot (2 / A.mass ^ 2, 0) z, dot (0, 2 * w) z)
  dot z Hz / 2 + dot (-2 * A.resistance x.1 / A.mass ^ 2, 0) z

/-- The omitted constant depends on the state, not the decision. -/
theorem cost_shift (z : ℝ × ℝ) :
    A.matrixCost w x z + (A.resistance x.1 / A.mass) ^ 2 =
      (A.program p q vd ε w hw x).cost z := by
  simp only [matrixCost, dot, PointProblem.cost, program, effort, acceleration]
  ring

/-- Exact equivalence of the two argmin predicates at this state. -/
theorem physical_optimal (z : ℝ × ℝ) :
    (A.program p q vd ε w hw x).IsOptimal z ↔
      A.matrixRows p q vd ε x .physical z ∧
      ∀ y, A.matrixRows p q vd ε x .physical y → A.matrixCost w x z ≤ A.matrixCost w x y := by
  simp only [PointProblem.IsOptimal, A.physical_feasible p q vd ε w hw, ← A.cost_shift,
    add_le_add_iff_right]

end Model
end
end Examples.ACCResistance
