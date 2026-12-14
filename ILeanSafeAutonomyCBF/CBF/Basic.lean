module

public import ILeanSafeAutonomyCBF.Foundations.ClassK
public import ILeanSafeAutonomyCBF.Invariance.Basic
public import ILeanSafeAutonomyCBF.Dynamics.LieDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.EReal.Basic

set_option linter.style.header false

/-! # Control barrier functions (Definition 2.3) -/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The interval of the class K witness must cover all safe values of b.
The ray case allows unbounded barrier values. -/
def IsClassKFor (α : ℝ → ℝ) (b : E → ℝ) : Prop :=
  (∃ a, IsClassK α a ∧ ∀ x ∈ safeSet b, b x < a) ∨ ClassKOn α (Ici 0)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem IsClassKFor.zero {α : ℝ → ℝ} {b : E → ℝ} (h : IsClassKFor α b) : α 0 = 0 := by
  rcases h with ⟨_, ha, _⟩ | h
  · exact ha.2.zero
  · exact h.zero

namespace ControlAffineSystem

variable (S : ControlAffineSystem E U)

/-- The expression inside the supremum in (2.13), at a specific input. -/
def cbfValue (b : E → ℝ) (α : ℝ → ℝ) (x : E) (u : U) : ℝ :=
  S.lieF b x + S.lieG b x u + α (b x)

/-- Admissible inputs that actually satisfy the CBF inequality. -/
def safeInputs (b : E → ℝ) (α : ℝ → ℝ) (x : E) : Set U :=
  {u ∈ S.inputs | 0 ≤ S.cbfValue b α x u}

/-- Definition 2.3 with a specified class K witness. The extended real supremum
handles empty and unbounded input sets without assuming the optimum is attained. -/
structure IsCBFWith (b : E → ℝ) (α : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 b
  classK : IsClassKFor α b
  sup_nonneg : ∀ x ∈ safeSet b, (0 : EReal) ≤
    ⨆ u : S.inputs, (S.cbfValue b α x u : EReal)
  regular : ∀ x, b x = 0 → S.lieG b x ≠ 0

/-- Definition 2.3, quantifying over the class K function as in the book. -/
def IsCBF (b : E → ℝ) : Prop := ∃ α, S.IsCBFWith b α

end ControlAffineSystem

end SafeAutonomyCBF
