module

public import ILeanSafeAutonomyCBF.Foundations.ExponentialBound
public import ILeanSafeAutonomyCBF.Invariance.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-! # Barrier violation and distance to the safe set (Equations (2.9)–(2.10))

All differential inequalities are along the given trajectory, including outside
the safe set. Decay of the scalar violation alone does not imply attraction.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF

variable {E : Type*} {b : E → ℝ} {x : ℝ → E} {d : ℝ → ℝ} {a c t : ℝ}

/-- The nonnegative part of the signed Lyapunov candidate in (2.10). -/
def barrierViolation (b : E → ℝ) (z : E) : ℝ := max 0 (-b z)

/-- Apply the integrating factor to the signed function before taking the
positive part. No derivative of the maximum at a crossing is required. -/
theorem barrierViolation_le_exp
    (hd : ∀ s ≥ a, HasDerivWithinAt (b ∘ x) (d s) (Ici a) s)
    (hle : ∀ s ≥ a, 0 ≤ d s + c * b (x s)) (ht : a ≤ t) :
    barrierViolation b (x t) ≤ Real.exp (-c * (t - a)) * barrierViolation b (x a) := by
  have h := exp_bound_of_deriv (v := fun s ↦ -b (x s)) (v' := fun s ↦ -d s)
    (c := c) (fun s hs ↦ (hd s hs).neg) (fun s hs ↦ by
      rw [mul_neg, ← neg_add]
      exact neg_nonpos.mpr (hle s hs)) ht
  exact max_le (mul_nonneg (Real.exp_pos _).le (le_max_left _ _))
    (h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le))

/-- A positive rate in (2.9) makes the violation tend to zero on the ray. -/
theorem tendsto_barrierViolation (hc : 0 < c)
    (hd : ∀ s ≥ a, HasDerivWithinAt (b ∘ x) (d s) (Ici a) s)
    (hle : ∀ s ≥ a, 0 ≤ d s + c * b (x s)) :
    Tendsto (fun t ↦ barrierViolation b (x t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ ↦ t - a) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
  have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hb : Tendsto (fun t ↦ Real.exp (-c * (t - a)) * barrierViolation b (x a)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using he.mul_const (barrierViolation b (x a))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ ↦ le_max_left _ _)
    ((eventually_ge_atTop a).mono fun _ h ↦ barrierViolation_le_exp hd hle h)

variable [PseudoMetricSpace E]

/-- A uniform error bound on the tail suffices. For a geometric interpretation
check nonemptiness separately: Mathlib assigns infDist zero to the empty set. -/
theorem tendsto_infDist_of_errorBound {ω : ℝ → ℝ}
    (hv : Tendsto (fun t ↦ barrierViolation b (x t)) atTop (𝓝 0))
    (hω : ContinuousAt ω 0) (hzero : ω 0 = 0)
    (hbound : ∀ᶠ t in atTop, Metric.infDist (x t) (safeSet b) ≤ ω (barrierViolation b (x t))) :
    Tendsto (fun t ↦ Metric.infDist (x t) (safeSet b)) atTop (𝓝 0) := by
  have h := hω.tendsto.comp hv
  rw [hzero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hbound

/-- Alternatively, on a compact tail continuity gives a positive minimum of
the violation away from the safe set. It also gives a safe point in K. -/
theorem tendsto_infDist_of_compact {K : Set E}
    (hv : Tendsto (fun t ↦ barrierViolation b (x t)) atTop (𝓝 0))
    (hK : IsCompact K) (hx : ∀ᶠ t in atTop, x t ∈ K) (hb : ContinuousOn b K) :
    (K ∩ safeSet b).Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (x t) (safeSet b)) atTop (𝓝 0) := by
  have hcont : ContinuousOn (barrierViolation b) K := continuousOn_const.sup hb.neg
  have pos (y : E) (hy : y ∉ safeSet b) : 0 < barrierViolation b y :=
    lt_max_of_lt_right (neg_pos.mpr (lt_of_not_ge hy))
  constructor
  · obtain ⟨t, ht⟩ := hx.exists
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn ⟨x t, ht⟩ hcont
    refine ⟨y, hy, ?_⟩
    by_contra h
    obtain ⟨s, hs, hlt⟩ := (hx.and (hv.eventually_lt_const (pos y h))).exists
    exact hlt.not_ge (hmin hs)
  refine tendsto_order.2 ⟨fun r hr ↦ Eventually.of_forall fun _ ↦
    hr.trans_le Metric.infDist_nonneg, ?_⟩
  intro ε hε
  let A := K ∩ {z | ε ≤ Metric.infDist z (safeSet b)}
  by_cases ha : A.Nonempty
  · have hA : IsCompact A := hK.inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    obtain ⟨y, hy, hmin⟩ := hA.exists_isMinOn ha (hcont.mono inter_subset_left)
    have hn : y ∉ safeSet b := fun h ↦
      hε.not_ge (hy.2.trans_eq (Metric.infDist_zero_of_mem h))
    filter_upwards [hx, hv.eventually_lt_const (pos y hn)] with t ht hlt
    exact lt_of_not_ge fun h ↦ hlt.not_ge (hmin (show x t ∈ A from ⟨ht, h⟩))
  · exact hx.mono fun t ht ↦ lt_of_not_ge fun h ↦ ha ⟨x t, ht, h⟩

end SafeAutonomyCBF
