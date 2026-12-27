module

public import ILeanSafeAutonomyCBF.Invariance.TimeVarying
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

set_option linter.style.header false

/-!
# Strict boundary entry on a single hold

A strict velocity error box gives slack in a nonzero linear functional.
For a continuous safety trace, a positive derivative at each zero before
the end then suffices. Neither step presupposes safety throughout the hold.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.EventDriven

/-- A continuous trace with a safe start and positive derivatives at its
zeros stays nonnegative up to and including the endpoint. Derivatives away
from zero, continuity of the derivative and an endpoint test are unnecessary. -/
theorem nonneg_of_strict_boundary {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (ha : 0 ≤ f a)
    (hd : ∀ t ∈ Ico a b, f t = 0 → ∃ v : ℝ, HasDerivWithinAt f v (Icc a b) t ∧ 0 < v) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  intro z hz
  refine mem_of_closed_of_right_local (P := fun t ↦ 0 ≤ f t) hz.1 ha
    (isClosed_Icc.isClosed_le continuousOn_const (hc.mono (Icc_subset_Icc le_rfl hz.2))) ?_
  intro t ht hsafe
  have htb := ht.2.trans_le hz.2
  have hright : Icc a b ∈ 𝓝[>] t :=
    mem_of_superset (Ioc_mem_nhdsGT htb) fun _ hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩
  have hnear : ∀ᶠ s in 𝓝[>] t, 0 ≤ f s := by
    rcases hsafe.eq_or_lt with he | hpos
    · obtain ⟨v, hv, hvpos⟩ := hd t ⟨ht.1, htb⟩ he.symm
      have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp
        (hv.mono_of_mem_nhdsWithin hright)
      filter_upwards [hlim (Ioi_mem_nhds hvpos), self_mem_nhdsWithin] with s hs hts
      have hslope : 0 < slope f t s := hs
      exact hsafe.trans ((slope_nonneg_iff_of_le (le_of_lt hts)).mp hslope.le)
    · have hlim := (hc t ⟨ht.1, htb.le⟩).tendsto.mono_left (nhdsWithin_le_of_mem hright)
      filter_upwards [hlim (Ioi_mem_nhds hpos)] with s hs
      exact (show 0 < f s from hs).le
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  refine ⟨min w z, ⟨lt_min hw ht.2, min_le_right _ _⟩, fun s hs ↦ ?_⟩
  rcases hs.1.eq_or_lt with he | hlt
  · exact he ▸ hsafe
  · exact hsub ⟨hlt, hs.2.trans (min_le_left _ _)⟩

/-- A lower bound on the closed box is strict at every strict interior point
when the functional is nonzero. The finite family of measurements need not
be a basis or even separate points. -/
theorem strict_of_box_lower_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] {c : ι → E →L[ℝ] ℝ} {ν : ι → ℝ} {L : E →L[ℝ] ℝ} {d : E} {r : ℝ}
    (hL : L ≠ 0) (hd : ∀ i, |c i d| < ν i)
    (hmin : ∀ z, (∀ i, |c i z| ≤ ν i) → r ≤ L z) : r < L d := by
  obtain ⟨y, hy⟩ : ∃ y, 0 < L y := by
    by_contra! h
    apply hL
    refine ContinuousLinearMap.ext fun x ↦ le_antisymm (h x) ?_
    simpa using h (-x)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, |c i (d - t • y)| < ν i := by
    refine eventually_all.mpr fun i ↦ ?_
    have hc : Continuous (fun t : ℝ ↦ |c i (d - t • y)|) :=
      ((c i).continuous.comp (continuous_const.sub (continuous_id'.smul continuous_const))).abs
    exact hc.continuousWithinAt (Iio_mem_nhds (by simpa using hd i))
  obtain ⟨t, ht, htpos⟩ := (hnear.and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  refine (hmin (d - t • y) fun i ↦ (ht i).le).trans_lt ?_
  rw [map_sub, map_smul, smul_eq_mul]
  exact sub_lt_self _ (mul_pos htpos hy)

end SafeAutonomyCBF.EventDriven
