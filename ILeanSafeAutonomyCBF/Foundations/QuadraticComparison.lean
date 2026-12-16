module

public import ILeanSafeAutonomyCBF.Foundations.ClassK
public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-!
# Quadratic gains for the ACC barrier

A positive multiple of the square is class K on finite positive ranges.
It does not have either of two stronger properties, a Lipschitz constant on
the whole nonnegative ray or a nonpositive extension at negative arguments.
The scalar comparison below needs neither property.
-/

public section

open Set

namespace SafeAutonomyCBF

/-- The gain p r² has Lipschitz constant 2 p d on the finite range [0, d). -/
theorem isClassK_quadratic {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    IsClassK (fun r ↦ p * r ^ 2) d := by
  refine ⟨hd, ⟨_, LipschitzOnWith.of_dist_le' (K := p * (d + d)) ?_⟩, ?_, by simp⟩
  · intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_pos hp,
      abs_of_nonneg (add_nonneg hx.1 hy.1), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hx.2.le hy.2.le) hp.le) (abs_nonneg _)
  · exact fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left ((sq_lt_sq₀ hx.1 hy.1).mpr hxy) hp

/-- No single Lipschitz bound works for a positive quadratic on [0, ∞). -/
theorem quadratic_not_lipschitzOn_ray {p : ℝ} (hp : 0 < p) :
    ¬ ∃ K, LipschitzOnWith K (fun r : ℝ ↦ p * r ^ 2) (Ici 0) := by
  rintro ⟨K, hk⟩
  obtain ⟨x, hx⟩ := exists_gt ((K : ℝ) / p)
  have hx0 := lt_of_le_of_lt (div_nonneg K.coe_nonneg hp.le) hx
  have h := hk.dist_le_mul x hx0.le 0 le_rfl
  rw [Real.dist_eq, Real.dist_eq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, sub_zero,
    abs_of_nonneg (mul_nonneg hp.le (sq_nonneg x)), abs_of_pos hx0, sq, ← mul_assoc] at h
  exact (mul_lt_mul_of_pos_right ((div_lt_iff₀' hp).mp hx) hx0).not_ge h

/-- The same polynomial on negative arguments fails the gain sign hypothesis
used in the basic comparison theorem. -/
theorem quadratic_pos_of_neg {p r : ℝ} (hp : 0 < p) (hr : r < 0) :
    0 < p * r ^ 2 :=
  mul_pos hp (sq_pos_of_ne_zero hr.ne)

/-- Comparison for y' + p y² ≥ 0 along a differentiable solution segment.
A lower bound c of p y exists by compactness. Wherever y is negative,
y' + c y ≥ y' + p y², so the derivative of exp(c t) y is nonnegative.
No sign restriction on p or prior range bound on y is needed. -/
theorem nonneg_of_quadratic_deriv {a d p : ℝ} {y v : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a d, HasDerivWithinAt y (v t) (Icc a d) t)
    (hinit : 0 ≤ y a)
    (hineq : ∀ t ∈ Icc a d, 0 ≤ v t + p * (y t) ^ 2) :
    ∀ t ∈ Icc a d, 0 ≤ y t := by
  have hpy : ContinuousOn (fun t ↦ p * y t) (Icc a d) :=
    continuousOn_const.mul (fun t ht ↦ (hd t ht).continuousWithinAt)
  obtain ⟨c, hc⟩ := isCompact_Icc.bddBelow_image hpy
  let w := fun t ↦ Real.exp (c * t) * y t
  let w' := fun t ↦ Real.exp (c * t) * (v t + c * y t)
  have hw (t : ℝ) (ht : t ∈ Icc a d) : HasDerivWithinAt w (w' t) (Icc a d) t := by
    have he := ((hasDerivAt_id' t).const_mul c).exp
    simpa only [w, w', Pi.mul_def, mul_one, mul_add, mul_assoc, add_comm] using
      he.hasDerivWithinAt.mul (hd t ht)
  have hneg (t : ℝ) (ht : t ∈ Icc a d) (hwneg : w t < 0) : 0 ≤ w' t := by
    have hy : y t < 0 := lt_of_not_ge fun h ↦ hwneg.not_ge (mul_nonneg (Real.exp_pos _).le h)
    have hbound : c ≤ p * y t := hc (mem_image_of_mem _ ht)
    apply mul_nonneg (Real.exp_pos _).le
    apply (hineq t ht).trans
    rw [sq, ← mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonpos_right hbound hy.le) _
  have hw0 : 0 ≤ w a := mul_nonneg (Real.exp_pos _).le hinit
  have h := nonneg_of_deriv_nonneg_of_neg_on (y := w) hw0 hw hneg
  exact fun t ht ↦ (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp (h t ht)

end SafeAutonomyCBF
