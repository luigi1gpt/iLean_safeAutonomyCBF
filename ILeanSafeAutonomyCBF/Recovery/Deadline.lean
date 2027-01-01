module

public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Recovery of an executed first-order constraint, Section 8.2.3.1

An integral of the *actual* derivative characterizes recovery when the
signal is nondecreasing. An integrable lower bound instead gives a sufficient
budget. Uniform growth gives a deadline without assuming integrability.
All derivatives are one-sided at a switch.
-/

@[expose] public section

open Set MeasureTheory

namespace SafeAutonomyCBF.Recovery

/-- Scalar output and actual derivative on one interval of execution. -/
def Evolves (y dy : ℝ → ℝ) (a d : ℝ) : Prop :=
  ∀ t ∈ Icc a d, HasDerivWithinAt y (dy t) (Icc a d) t

namespace Evolves

variable {y dy c z dz : ℝ → ℝ} {a d t s ε T : ℝ}

private theorem restricted {g : ℝ → ℝ} (hi : IntervalIntegrable g volume a d)
    (ht : t ∈ Icc a d) : IntervalIntegrable g volume a t := by
  apply hi.mono_set
  rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
  exact Icc_subset_Icc le_rfl ht.2

variable (h : Evolves y dy a d)

include h

private theorem cont : ContinuousOn y (Icc a d) :=
  fun u hu ↦ (h u hu).continuousWithinAt

/-- Change in the constraint value up to an arbitrary deadline. -/
theorem balance (hi : IntervalIntegrable dy volume a d) (ht : t ∈ Icc a d) :
    (∫ u in a..t, dy u) = y t - y a := by
  have sub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (h.cont.mono sub) (fun u hu ↦ (h u (sub (Ioo_subset_Icc_self hu))).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))) (restricted hi ht)

private theorem mono (hn : ∀ u ∈ Icc a d, 0 ≤ dy u) : MonotoneOn y (Icc a d) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := dy) (convex_Icc a d)
    h.cont (fun u hu ↦ (h u (interior_subset hu)).mono interior_subset)
    fun u hu ↦ hn u (interior_subset hu)

/-- With nonnegative actual rate, reaching the boundary or interior by
the deadline is equivalent to covering the initial deficit. -/
theorem recovered_iff (hi : IntervalIntegrable dy volume a d)
    (hn : ∀ u ∈ Icc a d, 0 ≤ dy u) (ht : t ∈ Icc a d) :
    (∃ s ∈ Icc a t, 0 ≤ y s) ↔ -y a ≤ ∫ u in a..t, dy u := by
  rw [h.balance hi ht]
  constructor
  · rintro ⟨r, hr, hr₀⟩
    have := h.mono hn ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2
    linarith
  · exact fun he ↦ ⟨t, right_mem_Icc.mpr ht.1, by linarith⟩

/-- Strict recovery needs a strict excess over the initial deficit. -/
theorem positive_iff (hi : IntervalIntegrable dy volume a d)
    (hn : ∀ u ∈ Icc a d, 0 ≤ dy u) (ht : t ∈ Icc a d) :
    (∃ s ∈ Icc a t, 0 < y s) ↔ -y a < ∫ u in a..t, dy u := by
  rw [h.balance hi ht]
  constructor
  · rintro ⟨r, hr, hr₀⟩
    have := h.mono hn ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2
    linarith
  · exact fun he ↦ ⟨t, right_mem_Icc.mpr ht.1, by linarith⟩

/-- Integrating a lower bound on the executed rate bounds the actual
output, even if the rate changes sign. -/
theorem lower (hi : IntervalIntegrable dy volume a d) (hc : IntervalIntegrable c volume a d)
    (hr : ∀ u ∈ Icc a d, c u ≤ dy u) (ht : t ∈ Icc a d) :
    y a + (∫ u in a..t, c u) ≤ y t := by
  have hi' := intervalIntegral.integral_mono_on ht.1 (restricted hc ht) (restricted hi ht)
    fun u hu ↦ hr u ⟨hu.1, hu.2.trans ht.2⟩
  rw [h.balance hi ht] at hi'
  linarith

private theorem first_zero (h₀ : y a < 0) (ht : t ∈ Icc a d)
    (hex : ∃ r ∈ Icc a t, 0 ≤ y r) :
    ∃ s ∈ Icc a t, y s = 0 ∧ ∀ u ∈ Ico a s, y u < 0 := by
  have sub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  have zero {r} (hr : r ∈ Icc a t) (hr₀ : 0 ≤ y r) : ∃ s ∈ Icc a r, y s = 0 :=
    intermediate_value_Icc hr.1 (h.cont.mono (Icc_subset_Icc le_rfl (sub hr).2))
      (show (0 : ℝ) ∈ Icc (y a) (y r) from ⟨h₀.le, hr₀⟩)
  obtain ⟨r, hr, hr₀⟩ := hex
  obtain ⟨q, hq, hq₀⟩ := zero hr hr₀
  have hz : IsClosed {u ∈ Icc a t | y u = 0} :=
    isClosed_Icc.isClosed_eq (h.cont.mono sub) continuousOn_const
  obtain ⟨s, ⟨hs, hs₀⟩, hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset hz (fun _ hu ↦ hu.1)).exists_isLeast
      ⟨q, ⟨hq.1, hq.2.trans hr.2⟩, hq₀⟩
  refine ⟨s, hs, hs₀, fun u hu ↦ lt_of_not_ge fun hnu ↦ ?_⟩
  obtain ⟨v, hv, hv₀⟩ := zero ⟨hu.1, hu.2.le.trans hs.2⟩ hnu
  exact hu.2.not_ge ((hmin ⟨⟨hv.1, hv.2.trans (hu.2.le.trans hs.2)⟩, hv₀⟩).trans hv.2)

/-- An accumulated lower bound suffices. The inequality need only hold
while the constraint is negative, with no post-recovery rate assumption. -/
theorem hit_of_budget (h₀ : y a < 0) (hi : IntervalIntegrable dy volume a d)
    (hc : IntervalIntegrable c volume a d)
    (hr : ∀ u ∈ Icc a d, y u < 0 → c u ≤ dy u) (ht : t ∈ Icc a d)
    (hb : -y a ≤ ∫ u in a..t, c u) :
    ∃ s ∈ Icc a t, y s = 0 ∧ ∀ u ∈ Ico a s, y u < 0 := by
  apply h.first_zero h₀ ht
  by_contra! neg
  have sub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  have hi' := intervalIntegral.integral_mono_on ht.1 (restricted hc ht) (restricted hi ht)
    fun u hu ↦ hr u (sub hu) (neg u hu)
  rw [h.balance hi ht] at hi'
  linarith [neg t (right_mem_Icc.mpr ht.1)]

/-- A uniform rate yields a linear growth bound on every subinterval.
Integrability or continuity of the rate is unnecessary here. -/
theorem growth (hr : ∀ u ∈ Icc a d, ε ≤ dy u)
    (hs : s ∈ Icc a d) (ht : t ∈ Icc a d) (hst : s ≤ t) :
    ε * (t - s) ≤ y t - y s := by
  refine (convex_Icc a d).mul_sub_le_image_sub_of_le_deriv h.cont
    (fun u hu ↦ ((h u (interior_subset hu)).mono interior_subset).differentiableWithinAt)
    (C := ε) ?_ s hs t ht hst
  intro u hu
  rw [((h u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)).deriv]
  exact hr u (interior_subset hu)

/-- A positive lower bound only on the violating region is enough for
a first hit within the stated deadline. -/
theorem hit_of_rate (hε : 0 < ε) (h₀ : y a < 0)
    (hr : ∀ u ∈ Icc a d, y u < 0 → ε ≤ dy u)
    (hd : a + (-y a) / ε ≤ d) :
    ∃ s ∈ Icc a (a + (-y a) / ε), y s = 0 ∧ ∀ u ∈ Ico a s, y u < 0 := by
  let b := a + (-y a) / ε
  have hb : a ≤ b := le_add_of_nonneg_right (div_nonneg (neg_nonneg.mpr h₀.le) hε.le)
  apply h.first_zero h₀ ⟨hb, hd⟩
  by_contra! neg
  have sub : Icc a b ⊆ Icc a d := Icc_subset_Icc le_rfl hd
  have he : Evolves y dy a b := fun u hu ↦ (h u (sub hu)).mono sub
  have hg := he.growth (fun u hu ↦ hr u (sub hu) (neg u hu))
    (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  dsimp [b] at hg
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hε.ne'] at hg
  linarith [neg b (right_mem_Icc.mpr hb)]

/-- Continuing the same lower bound past the first zero gives strict
positivity at every later time in the given solution interval. -/
theorem crossing (hε : 0 < ε) (h₀ : y a < 0)
    (hr : ∀ u ∈ Icc a d, ε ≤ dy u) (hd : a + (-y a) / ε ≤ d) :
    ∃ s ∈ Icc a (a + (-y a) / ε), y s = 0 ∧ (∀ u ∈ Ico a s, y u < 0) ∧
      ∀ u ∈ Ioc s d, 0 < y u := by
  obtain ⟨r, hr', hzero, hbefore⟩ := h.hit_of_rate hε h₀ (fun u hu _ ↦ hr u hu) hd
  refine ⟨r, hr', hzero, hbefore, fun u hu ↦ ?_⟩
  have hg := h.growth hr ⟨hr'.1, hr'.2.trans hd⟩ ⟨hr'.1.trans hu.1.le, hu.2⟩ hu.1.le
  rw [hzero, sub_zero] at hg
  exact (mul_pos hε (sub_pos.mpr hu.1)).trans_le hg

/-- The recovery phase reaches the closed safe set by the planned switch.
The subsequent safety law may have a different one-sided derivative.
Its sign condition ensures nonnegativity, not strict positivity. -/
theorem switch_safe (hε : 0 < ε) (h₀ : y a < 0)
    (hr : ∀ u ∈ Icc a d, ε ≤ dy u) (hd : a + (-y a) / ε ≤ d)
    (hg : Evolves z dz d T) (hj : z d = y d)
    (hs : ∀ u ∈ Icc d T, z u < 0 → 0 ≤ dz u) :
    ∀ u ∈ Icc d T, 0 ≤ z u := by
  obtain ⟨r, hr', hzero, _⟩ := h.hit_of_rate hε h₀ (fun u hu _ ↦ hr u hu) hd
  have hrd := hr'.2.trans hd
  have hgrowth := h.growth hr ⟨hr'.1, hrd⟩ (right_mem_Icc.mpr (hr'.1.trans hrd)) hrd
  exact nonneg_of_deriv_nonneg_of_neg_on
    (by rw [hj]; linarith [mul_nonneg hε.le (sub_nonneg.mpr hrd)] : 0 ≤ z d) hg hs

end Evolves

end SafeAutonomyCBF.Recovery
