module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
public import ILeanSafeAutonomyCBF.Synthesis.RelaxationGeometry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Decision dimensions in Section 6.3.2

Count the ambient spaces of the uneliminated programs, independently of
the rank of the active constraints. A shared increasing cost model is an
additional hypothesis, not a theorem about the wall time of two solvers.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.AdaptiveComparison

variable (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {m : ℕ}

/-- Decision space for m−1 auxiliary controls, one multiplier and m−1 slacks. -/
abbrev PenaltyDecision (U : Type*) (m : ℕ) :=
  PACBF.Choice (U × (Fin (m - 1) → ℝ)) (m - 1)

theorem penalty_finrank (hm : 0 < m) :
    Module.finrank ℝ (PenaltyDecision U m) = Module.finrank ℝ U + 2 * m - 1 := by
  unfold PenaltyDecision PACBF.Choice
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
    Fintype.card_fin, Module.finrank_self]
  omega

/-- The two decision dimensions never tie for positive order. -/
theorem dimension_order (hm : 0 < m) :
    let dP := Module.finrank ℝ (PenaltyDecision U m)
    let dR := Module.finrank ℝ ((U × ℝ) × ℝ)
    (dR < dP ↔ 2 ≤ m) ∧ (dP < dR ↔ m = 1) := by
  dsimp only
  rw [penalty_finrank U hm, RACBF.decision_finrank]
  omega

/-- Compare a shared strictly increasing dimension-only cost function. -/
theorem model_order (hm : 0 < m) {f : ℕ → ℝ} (hf : StrictMono f) :
    f (Module.finrank ℝ ((U × ℝ) × ℝ)) < f (Module.finrank ℝ (PenaltyDecision U m)) ↔
      2 ≤ m :=
  hf.lt_iff_lt.trans (dimension_order U hm).1

/-- When row evaluation and other work are counted separately, the
difference of these costs must be smaller than the dimension saving. -/
theorem total_cost_iff (f : ℕ → ℝ) (dP dR : ℕ) (extraP extraR : ℝ) :
    f dR + extraR < f dP + extraP ↔ extraR - extraP < f dP - f dR := by
  constructor <;> intro h <;> linarith

end SafeAutonomyCBF.AdaptiveComparison
