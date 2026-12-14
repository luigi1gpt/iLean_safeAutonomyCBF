module

public import Mathlib.Analysis.Calculus.Deriv.Basic

set_option linter.style.header false

/-! # Solutions and forward completeness for time-dependent vector fields -/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {x : ℝ → E} {t₀ : ℝ}

/-- A solution on a time domain. At endpoints of a closed interval the derivative
is taken from inside the interval. -/
def IsSolutionOn (F : ℝ × E → E) (x : ℝ → E) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, HasDerivWithinAt x (F (t, x t)) T t

/-- A solution restricts to any smaller time domain. -/
theorem IsSolutionOn.mono {T T' : Set ℝ} (hx : IsSolutionOn F x T) (h : T' ⊆ T) :
    IsSolutionOn F x T' :=
  fun t ht ↦ (hx t (h ht)).mono h

/-- A solution on the full time ray starting at t₀, with a right derivative at t₀. -/
def IsSolutionFrom (F : ℝ × E → E) (x : ℝ → E) (t₀ : ℝ) : Prop :=
  IsSolutionOn F x (Ici t₀)

/-- A solution defined for all nonnegative times. At zero we use a right derivative. -/
def IsSolution (F : ℝ × E → E) (x : ℝ → E) : Prop :=
  IsSolutionFrom F x 0

theorem IsSolution.fromTime (hx : IsSolution F x) (ht₀ : 0 ≤ t₀) :
    IsSolutionFrom F x t₀ :=
  IsSolutionOn.mono (T := Ici 0) hx (Ici_subset_Ici.mpr ht₀)

/-- The forward completeness assumption after (2.11), kept separate from safety. -/
def IsForwardComplete (F : ℝ × E → E) : Prop :=
  ∀ z : E, ∃ x, IsSolution F x ∧ x 0 = z

end SafeAutonomyCBF
