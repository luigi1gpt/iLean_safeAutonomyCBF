module

import Examples.PACBFHoldOptimum
import Examples.PACBFHoldDerivative
import Examples.PACBFHoldReserve

/-! # Counterexample 131. Loss of the optimal frozen ACC row during the hold

The force, auxiliary derivative and last gain stay fixed while the first
penalty evolves. Under a constant admissible disturbance the main row
immediately becomes negative, even if both slacks can be reset. Throughout
the hold the physical gap and first level remain positive, and the program
allows a new feasible choice at each time.
-/

open Set Examples.PACBFHold Examples.PACBFNoise
open Examples.ACC (gap)
open Examples.ACCResistance (table)
open Examples.PACBFForce (start)

namespace Counterexamples.PACBFHold

noncomputable section

theorem immediate_failure {f : ℝ → ℝ × ℝ} (hf : Sol worst start uStar f) :
    ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε,
      margin 0 f t < 0 ∧ ∀ δ, ¬(current 0 f t).Feasible ((uStar, nu 0), rStar, δ) := by
  obtain ⟨ε, hε, hmax, hneg⟩ := worst_margin_failure hf
  refine ⟨ε, hε, hmax, fun t ht ↦ ⟨hneg t ht, fun δ hδ ↦ ?_⟩⟩
  exact (hneg t ht).not_ge ((fixed_iff (le_refl 0) f ht.1.le).mp ⟨δ, hδ⟩)

/-- The bad disturbance has an actual solution, and its row failure is
independent of both solution extensions outside the hold and slack choices. -/
theorem counterexample131 :
    Q.IsOptimal (best 0) ∧ (∀ z, Q.IsOptimal z → z = best 0) ∧
    Q.offset (best 0).1 + (best 0).2.1 * Q.slope = 0 ∧
    (∀ ω : Noise, ∃ f, Sol ω start uStar f) ∧
    (∀ (ω : Noise) f g, Sol ω start uStar f → Sol ω start uStar g →
      EqOn f g (Icc (0 : ℝ) (1 / 10))) ∧
    (∀ (ω : Noise) f, Sol ω start uStar f → ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      891 / 10 ≤ gap table.l₀ (f t) ∧ 37 / 100 ≤ level 0 f t ∧
        (current 0 f t).IsFeasible) ∧
    initialSlope ∈ Ioo (-(203 / 100)) (-(202 / 100)) ∧
    ∀ f, Sol worst start uStar f →
      level 0 f 0 = 89 / 100 ∧ margin 0 f 0 = 0 ∧
      HasDerivWithinAt (level 0 f) (-(89 / 100) * rStar) (Ici 0) 0 ∧
      HasDerivWithinAt (margin 0 f) initialSlope (Ici 0) 0 ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 10), HasDerivWithinAt (level 0 f)
        (margin 0 f t - rStar * level 0 f t) (Icc (0 : ℝ) (1 / 10)) t) ∧
      ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε,
        margin 0 f t < 0 ∧ ∀ δ, ¬(current 0 f t).Feasible ((uStar, nu 0), rStar, δ) :=
  ⟨initial_optimal, initial_unique, best_margin 0, exists_flow,
    fun _ _ _ hf hg ↦ unique_flow hf hg,
    fun _ _ hf ↦ segment_safe hf (le_refl 0), initialSlope_bounds,
    fun _ hf ↦ ⟨level_start 0 hf.1, margin_start 0 hf.1, worst_level_initial hf,
      worst_margin_initial hf, fun _ ht ↦ worst_level_deriv hf 0 ht, immediate_failure hf⟩⟩

end

end Counterexamples.PACBFHold
