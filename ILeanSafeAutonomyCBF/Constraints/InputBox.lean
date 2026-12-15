module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

/-! # Componentwise input limits (Equation (2.19)) -/

@[expose] public noncomputable section

namespace SafeAutonomyCBF

/-- Lower and upper bounds on continuous linear coordinates. In general the
coordinates need not separate points, and the allowed set may be empty. -/
structure InputBox (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] (ι : Type*) where
  coord : ι → U →L[ℝ] ℝ
  lower : ι → ℝ
  upper : ι → ℝ

namespace InputBox

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {ι : Type*}

/-- All coordinates must meet both of their bounds, including the endpoints. -/
def inputs (B : InputBox U ι) : Set U :=
  {u | ∀ i, B.lower i ≤ B.coord i u ∧ B.coord i u ≤ B.upper i}

/-- The box can serve as the closed admissible set of a control-affine system. -/
theorem isClosed_inputs (B : InputBox U ι) : IsClosed B.inputs := by
  rw [inputs, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    (isClosed_Icc (a := B.lower i) (b := B.upper i)).preimage (B.coord i).continuous

/-- A one-dimensional input interval. -/
def scalar (l h : ℝ) : InputBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ := l
  upper _ := h

@[simp]
theorem mem_scalar {l h u : ℝ} :
    u ∈ (scalar l h).inputs ↔ l ≤ u ∧ u ≤ h :=
  ⟨fun hu ↦ hu (), fun hu _ ↦ hu⟩

/-- The book's finite-dimensional input box with the Euclidean norm. -/
def euclidean [Fintype ι] (l h : ι → ℝ) : InputBox (EuclideanSpace ℝ ι) ι where
  coord := EuclideanSpace.proj
  lower := l
  upper := h

@[simp]
theorem mem_euclidean [Fintype ι] {l h : ι → ℝ} {u : EuclideanSpace ℝ ι} :
    u ∈ (euclidean l h).inputs ↔ ∀ i, l i ≤ u i ∧ u i ≤ h i :=
  Iff.rfl

end InputBox

end SafeAutonomyCBF
