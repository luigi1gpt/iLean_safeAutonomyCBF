module

public import ILeanSafeAutonomyCBF.CBF.Basic
public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-! # Barrier certificate along an actual solution on a closed interval

Used by both finite-horizon control and sampled execution. The sign
assumption on negative values is separate from the class K condition. -/

public section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {α : ℝ → ℝ}

/-- A hard barrier row along a given trajectory on any closed interval.
The argument needs neither a global solution nor a continuous control signal. -/
theorem IsSolutionOn.safe_of_cbf {a c : ℝ} {k : ℝ × E → U} {y : ℝ → E}
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a c)) (hb : ContDiff ℝ 1 b)
    (hα : ∀ r : ℝ, r < 0 → α r ≤ 0) (ha : y a ∈ safeSet b)
    (hrow : ∀ t ∈ Icc a c, 0 ≤ S.cbfValue b α (y t) (k (t, y t))) :
    ∀ t ∈ Icc a c, y t ∈ safeSet b := by
  let db := fun t ↦ fderiv ℝ b (y t) (S.closedLoop k (t, y t))
  refine nonneg_of_deriv_nonneg_of_neg_on (y := b ∘ y) (dy := db) ha ?_ ?_
  · intro t ht
    exact (hb.differentiable one_ne_zero (y t)).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
  · intro t ht hneg
    unfold db ControlAffineSystem.closedLoop
    rw [map_add]
    exact (hrow t ht).trans (add_le_of_nonpos_right (hα _ hneg))

end SafeAutonomyCBF
