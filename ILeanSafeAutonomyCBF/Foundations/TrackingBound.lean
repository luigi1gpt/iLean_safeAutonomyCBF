module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Real.Sqrt

set_option linter.style.header false

/-! # Tracking bounds from scalar comparison estimates -/

public section

open Filter Topology

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {K : E}
  {v : ℝ → ℝ} {a c c₁ D : ℝ}

private theorem tracking_lt_of_value_lt {t R : ℝ}
    (h₁ : 0 < c₁) (hR : 0 < R) (hlower : c₁ * ‖x t - K‖ ^ 2 ≤ v t)
    (hv : v t < c₁ * R ^ 2) : ‖x t - K‖ < R :=
  (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ((mul_lt_mul_iff_right₀ h₁).mp (hlower.trans_lt hv))

/-- Every radius strictly greater than the asymptotic error bound contains
the trajectory from some time onward. This gives an actual eventual bound. -/
theorem tracking_eventually_le (hc : 0 < c) (h₁ : 0 < c₁) (hD : 0 ≤ D)
    (hlower : ∀ t ≥ a, c₁ * ‖x t - K‖ ^ 2 ≤ v t)
    (hb : ∀ t ≥ a, v t ≤ Real.exp (-c * (t - a)) * v a +
      D / c * (1 - Real.exp (-c * (t - a))))
    {R : ℝ} (hR : Real.sqrt (D / (c * c₁)) < R) :
    ∀ᶠ t in atTop, ‖x t - K‖ ≤ R := by
  have hpos := (Real.sqrt_nonneg _).trans_lt hR
  have hlim : D / c < c₁ * R ^ 2 := by
    have hs := (Real.sqrt_lt (div_nonneg hD (mul_pos hc h₁).le) hpos.le).mp hR
    rw [div_lt_iff₀' (mul_pos hc h₁), mul_assoc] at hs
    exact (div_lt_iff₀' hc).mpr hs
  have ht : Tendsto (fun t : ℝ ↦ t - a) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
  have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hbound : Tendsto (fun t ↦ Real.exp (-c * (t - a)) * v a +
      D / c * (1 - Real.exp (-c * (t - a)))) atTop (𝓝 (D / c)) := by
    simpa only [Function.comp_def, zero_mul, sub_zero, mul_one, zero_add] using
      (he.mul_const (v a)).add ((he.const_sub 1).const_mul (D / c))
  filter_upwards [eventually_ge_atTop a, hbound.eventually_lt_const hlim] with t hta hlt
  exact (tracking_lt_of_value_lt h₁ hpos (hlower t hta) ((hb t hta).trans_lt hlt)).le

/-- The ultimate tracking radius, stated as a real-valued limsup bound. -/
theorem tracking_limsup_le (hc : 0 < c) (h₁ : 0 < c₁) (hD : 0 ≤ D)
    (hlower : ∀ t ≥ a, c₁ * ‖x t - K‖ ^ 2 ≤ v t)
    (hb : ∀ t ≥ a, v t ≤ Real.exp (-c * (t - a)) * v a +
      D / c * (1 - Real.exp (-c * (t - a)))) :
    limsup (fun t ↦ ‖x t - K‖) atTop ≤ Real.sqrt (D / (c * c₁)) := by
  refine le_of_forall_gt_imp_ge_of_dense fun R hR ↦ ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_le _ fun _ ↦ norm_nonneg _)
    (tracking_eventually_le hc h₁ hD hlower hb hR)

/-- A vanishing value function with a quadratic lower bound gives tracking
of a fixed target, including targets other than the origin. -/
theorem tracking_tendsto_of_value (h₁ : 0 < c₁)
    (hlower : ∀ t ≥ a, c₁ * ‖x t - K‖ ^ 2 ≤ v t)
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto x atTop (𝓝 K) := by
  refine Metric.tendsto_nhds.mpr fun R hR ↦ ?_
  have hpos := mul_pos h₁ (sq_pos_of_pos hR)
  filter_upwards [eventually_ge_atTop a, hv.eventually_lt_const hpos] with t hta hlt
  rw [dist_eq_norm]
  exact tracking_lt_of_value_lt h₁ hR (hlower t hta) hlt

end SafeAutonomyCBF
