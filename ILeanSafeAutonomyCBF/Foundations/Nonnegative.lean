module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false

/-! # Preservation of nonnegativity on a finite interval -/

public section

open Set

namespace SafeAutonomyCBF

/-- A scalar trajectory cannot cross below zero if its derivative is nonnegative
whenever its value is negative. The sign condition must cover the full interval. -/
theorem nonneg_of_deriv_nonneg_of_neg_on {y dy : ℝ → ℝ} {a b : ℝ}
    (hinit : 0 ≤ y a)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (dy t) (Icc a b) t)
    (hsign : ∀ t ∈ Icc a b, y t < 0 → 0 ≤ dy t) :
    ∀ t ∈ Icc a b, 0 ≤ y t := by
  intro t ht
  have hc : ContinuousOn y (Icc a b) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  -- Choose the last nonnegative point up to t.
  have hclosed : IsClosed {s ∈ Icc a t | 0 ≤ y s} :=
    isClosed_Icc.isClosed_le continuousOn_const (hc.mono hsub)
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed (fun _ hs ↦ hs.1)
  obtain ⟨r, ⟨hr, hyr⟩, hlast⟩ :=
    hcompact.exists_isGreatest ⟨a, ⟨le_rfl, ht.1⟩, hinit⟩
  have hseg : Icc r t ⊆ Icc a t := Icc_subset_Icc hr.1 le_rfl
  have htotal := hseg.trans hsub
  -- On the interior after r, maximality forces negativity, hence monotonicity.
  have hmono : MonotoneOn y (Icc r t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dy) (convex_Icc r t)
      (hc.mono htotal) (fun s hs ↦ (hd s (htotal (interior_subset hs))).mono
        (interior_subset.trans htotal)) ?_
    intro s hs
    have hst : s ∈ Ioo r t := by rwa [interior_Icc] at hs
    apply hsign s (htotal (interior_subset hs))
    exact lt_of_not_ge fun h ↦ hst.1.not_ge (hlast ⟨hseg (interior_subset hs), h⟩)
  exact hyr.trans (hmono (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2)

/-- The zero-start specialization used in the finite-horizon OCP. -/
theorem nonneg_of_deriv_nonneg_of_neg {y dy : ℝ → ℝ} {T : ℝ}
    (hinit : 0 ≤ y 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (dy t) (Icc 0 T) t)
    (hsign : ∀ t ∈ Icc 0 T, y t < 0 → 0 ≤ dy t) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t :=
  nonneg_of_deriv_nonneg_of_neg_on hinit hd hsign

end SafeAutonomyCBF
