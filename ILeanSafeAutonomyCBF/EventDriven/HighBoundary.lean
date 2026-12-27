module

public import ILeanSafeAutonomyCBF.Invariance.TimeVarying
public import ILeanSafeAutonomyCBF.HOCBF.Chain
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

set_option linter.style.header false

/-!
# A right-local boundary test for a high-order scalar chain

The top inequality is available on the safe intersection only. At a safe
time, extend the last constrained level first. On the same short interval,
comparison propagates the bound to lower levels. Closedness then permits
continuation up to the endpoint.
-/

@[expose] public section

open Set Filter Topology

namespace SafeAutonomyCBF.EventDriven

private theorem nonneg_right {f : ℝ → ℝ} {v a b t z : ℝ}
    (ht : t ∈ Ico a z) (hz : z ≤ b) (hf : 0 ≤ f t)
    (hd : HasDerivWithinAt f v (Icc a b) t) (hv : f t = 0 → 0 < v) :
    ∃ u ∈ Ioc t z, ∀ s ∈ Icc t u, 0 ≤ f s := by
  have hright : Icc a b ∈ 𝓝[>] t :=
    mem_of_superset (Ioc_mem_nhdsGT (ht.2.trans_le hz)) fun _ hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩
  have hnear : ∀ᶠ s in 𝓝[>] t, 0 ≤ f s := by
    rcases hf.eq_or_lt with he | hpos
    · have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).mp
        (hd.mono_of_mem_nhdsWithin hright)
      filter_upwards [hlim (Ioi_mem_nhds (hv he.symm)), self_mem_nhdsWithin] with s hs hts
      have hslope : 0 < slope f t s := hs
      exact hf.trans ((slope_nonneg_iff_of_le (le_of_lt hts)).mp hslope.le)
    · have hlim := hd.continuousWithinAt.tendsto.mono_left (nhdsWithin_le_of_mem hright)
      filter_upwards [hlim (Ioi_mem_nhds hpos)] with s hs
      exact (show 0 < f s from hs).le
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  refine ⟨min w z, ⟨lt_min hw ht.2, min_le_right _ _⟩, fun s hs ↦ ?_⟩
  rcases hs.1.eq_or_lt with he | hlt
  · exact he ▸ hf
  · exact hsub ⟨hlt, hs.2.trans (min_le_left _ _)⟩

/-- Strict entry is tested only when the last constrained level is zero and
all constraints hold at that instant. Initial data are required at every
constrained level. The last output need not be differentiable. -/
theorem high_chain_nonneg {m : ℕ} {a b : ℝ} {y α : ℕ → ℝ → ℝ} (hm : 0 < m)
    (hd : ∀ i < m, ∀ t ∈ Icc a b,
      HasDerivWithinAt (y i) (y (i + 1) t - α i (y i t)) (Icc a b) t)
    (ha : ∀ i < m, 0 ≤ y i a) (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hz : α (m - 1) 0 = 0)
    (htop : ∀ t ∈ Ico a b, (∀ i < m, 0 ≤ y i t) → y (m - 1) t = 0 → 0 < y m t) :
    ∀ t ∈ Icc a b, ∀ i < m, 0 ≤ y i t := by
  intro z hz'
  have hlast : m - 1 < m := by omega
  refine mem_of_closed_of_right_local (P := fun t ↦ ∀ i < m, 0 ≤ y i t) hz'.1 ha ?_ ?_
  · have eq : {t | t ∈ Icc a z ∧ ∀ i < m, 0 ≤ y i t} =
        Icc a z ∩ ⋂ i : Fin m, {t ∈ Icc a z | 0 ≤ y i.val t} := by
      ext t
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h ↦ ⟨h.1, fun i ↦ ⟨h.1, h.2 i.val i.isLt⟩⟩,
        fun h ↦ ⟨h.1, fun i hi ↦ (h.2 ⟨i, hi⟩).2⟩⟩
    rw [eq]
    refine isClosed_Icc.inter (isClosed_iInter fun i ↦ ?_)
    have hc : ContinuousOn (y i.val) (Icc a b) :=
      fun t ht ↦ (hd i.val i.isLt t ht).continuousWithinAt
    exact isClosed_Icc.isClosed_le continuousOn_const (hc.mono (Icc_subset_Icc le_rfl hz'.2))
  intro t ht hsafe
  have htb := ht.2.trans_le hz'.2
  have hder := hd _ hlast t ⟨ht.1, htb.le⟩
  have hpos : y (m - 1) t = 0 →
      0 < y (m - 1 + 1) t - α (m - 1) (y (m - 1) t) := by
    intro he
    rw [Nat.sub_add_cancel hm, he, hz, sub_zero]
    exact htop t ⟨ht.1, htb⟩ hsafe he
  obtain ⟨u, hu, hhigh⟩ := nonneg_right ht hz'.2 (hsafe _ hlast) hder hpos
  have hsub : Icc t u ⊆ Icc a b := Icc_subset_Icc ht.1 (hu.2.trans hz'.2)
  have hlow := hobf_chain_nonneg (m := m - 1) (y := y) (α := α)
    (fun i hi s h ↦ (hd i (hi.trans hlast) s (hsub h)).mono hsub)
    (fun i hi ↦ hsafe i (hi.trans hlast))
    (fun i hi _ _ ↦ hs i (hi.trans hlast) _) hhigh
  refine ⟨u, hu, fun s h i hi ↦ ?_⟩
  rcases (show i ≤ m - 1 by omega).eq_or_lt with he | hlt
  · exact he.symm ▸ hhigh s h
  · exact hlow i hlt s h

end SafeAutonomyCBF.EventDriven
