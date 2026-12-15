module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Quadratic effort and slack penalty in Equation (2.21)

The standard product norm on the pair need not be a Hilbert norm.
We compute the convexity gap using the input and slack separately.
-/

public section

namespace SafeAutonomyCBF

variable {U : Type*} [NormedAddCommGroup U]

/-- The joint objective is continuous even when the slack is unpenalized. -/
theorem continuous_quadraticCost (p : ℝ) :
    Continuous (fun z : U × ℝ ↦ ‖z.1‖ ^ 2 + p * z.2 ^ 2) :=
  (continuous_fst.norm.pow 2).add (continuous_const.mul (continuous_snd.pow 2))

variable [InnerProductSpace ℝ U] {p : ℝ}

private theorem quadraticCost_gap (z w : U × ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖(a • z + b • w).1‖ ^ 2 + p * (a • z + b • w).2 ^ 2 =
      a • (‖z.1‖ ^ 2 + p * z.2 ^ 2) + b • (‖w.1‖ ^ 2 + p * w.2 ^ 2) -
        a * b * (‖z.1 - w.1‖ ^ 2 + p * (z.2 - w.2) ^ 2) := by
  change ‖a • z.1 + b • w.1‖ ^ 2 + p * (a * z.2 + b * w.2) ^ 2 = _
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  obtain rfl := eq_sub_of_add_eq hab
  simp only [smul_eq_mul]
  ring

/-- The sum of squared effort and weighted squared slack is convex for any
nonnegative penalty, including zero. -/
theorem convexOn_quadraticCost (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun z : U × ℝ ↦ ‖z.1‖ ^ 2 + p * z.2 ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  dsimp only
  rw [quadraticCost_gap z w ha hb hab]
  exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg _) (mul_nonneg hp (sq_nonneg _))))

/-- A positive penalty gives strict convexity in the whole decision pair. -/
theorem strictConvexOn_quadraticCost (hp : 0 < p) :
    StrictConvexOn ℝ Set.univ (fun z : U × ℝ ↦ ‖z.1‖ ^ 2 + p * z.2 ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ hne a b ha hb hab
  dsimp only
  rw [quadraticCost_gap z w ha.le hb.le hab]
  refine sub_lt_self _ (mul_pos (mul_pos ha hb) ?_)
  by_cases hu : z.1 = w.1
  · have hδ : z.2 ≠ w.2 := fun he ↦ hne (Prod.ext hu he)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hδ)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu)))
      (mul_nonneg hp.le (sq_nonneg _))

end SafeAutonomyCBF
