module

public import ILeanSafeAutonomyCBF.Dynamics.Trajectory

set_option linter.style.header false

/-! # Forward invariance and safe sets (Definition 2.2 and Equation (2.12)) -/

@[expose] public noncomputable section

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Definition 2.2, for a fixed closed-loop vector field. -/
def IsForwardInvariant (F : ℝ × E → E) (C : Set E) : Prop :=
  ∀ x : ℝ → E, IsSolution F x → x 0 ∈ C → ∀ t : ℝ, 0 ≤ t → x t ∈ C

/-- With forward completeness, each safe initial state has a global safe solution. -/
theorem IsForwardInvariant.exists_safe_solution {F : ℝ × E → E} {C : Set E}
    (hinv : IsForwardInvariant F C) (hc : IsForwardComplete F) {z : E} (hz : z ∈ C) :
    ∃ x, IsSolution F x ∧ x 0 = z ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ C := by
  obtain ⟨x, hx, h0⟩ := hc z
  exact ⟨x, hx, h0, hinv x hx (h0.symm ▸ hz)⟩

/-- Equation (2.12). -/
def safeSet (b : E → ℝ) : Set E := {x | 0 ≤ b x}

end SafeAutonomyCBF
