module

public import ILeanSafeAutonomyCBF.CBF.Basic
public import ILeanSafeAutonomyCBF.CLF.Basic
public import ILeanSafeAutonomyCBF.Constraints.JointFeasibility

set_option linter.style.header false

/-! # Hard CBF and relaxed CLF inequalities (Equation (2.20)) -/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The hard safety inequality in upper-bound form, with both sides negated. -/
def cbfRow (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ) (x : E) :
    AffineConstraint U :=
  ⟨-S.lieG b x, S.lieF b x + α (b x)⟩

/-- Only the CLF inequality has a slack, fixed here at its current value. -/
def relaxedCLFRow (S : ControlAffineSystem E U) (V : E → ℝ) (ε : ℝ) (x : E) (δ : ℝ) :
    AffineConstraint U :=
  ⟨S.lieG V x, δ - (S.lieF V x + ε * V x)⟩

/-- Admissible inputs simultaneously satisfying both inequalities at a given state. -/
def barrierInputs (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (V : E → ℝ) (ε : ℝ) (x : E) (δ : ℝ) : Set U :=
  jointInputs S.inputs fun i : Bool ↦
    if i then (S.relaxedCLFRow V ε x δ).inputs else (S.cbfRow b α x).inputs

variable {S : ControlAffineSystem E U} {b V : E → ℝ} {α : ℝ → ℝ} {ε δ : ℝ} {x : E} {u : U}

@[simp]
theorem mem_cbfRow_iff :
    u ∈ (S.cbfRow b α x).inputs ↔ 0 ≤ S.cbfValue b α x u := by
  change -S.lieG b x u ≤ S.lieF b x + α (b x) ↔ 0 ≤ S.lieF b x + S.lieG b x u + α (b x)
  rw [neg_le_iff_add_nonneg, add_right_comm]

@[simp]
theorem mem_relaxedCLFRow_iff :
    u ∈ (S.relaxedCLFRow V ε x δ).inputs ↔ S.clfValue V ε x u ≤ δ := by
  change S.lieG V x u ≤ δ - (S.lieF V x + ε * V x) ↔ S.lieF V x + S.lieG V x u + ε * V x ≤ δ
  rw [le_sub_iff_add_le', add_right_comm]

@[simp]
theorem mem_barrierInputs_iff :
    u ∈ S.barrierInputs b α V ε x δ ↔
      u ∈ S.inputs ∧ 0 ≤ S.cbfValue b α x u ∧ S.clfValue V ε x u ≤ δ := by
  simp [barrierInputs, Bool.forall_bool]

end SafeAutonomyCBF.ControlAffineSystem
