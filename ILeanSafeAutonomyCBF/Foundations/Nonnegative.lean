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
theorem nonneg_of_deriv_nonneg_of_neg {y dy : ℝ → ℝ} {T : ℝ}
    (hinit : 0 ≤ y 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (dy t) (Icc 0 T) t)
    (hsign : ∀ t ∈ Icc 0 T, y t < 0 → 0 ≤ dy t) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  intro t ht
  have hc : ContinuousOn y (Icc 0 T) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  -- Choose the last nonnegative point up to t.
  have hclosed : IsClosed {s ∈ Icc 0 t | 0 ≤ y s} :=
    isClosed_Icc.isClosed_le continuousOn_const (hc.mono hsub)
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed (fun _ hs ↦ hs.1)
  obtain ⟨a, ⟨ha, hya⟩, hlast⟩ :=
    hcompact.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, hinit⟩
  have hseg : Icc a t ⊆ Icc 0 t := Icc_subset_Icc ha.1 le_rfl
  have htotal := hseg.trans hsub
  -- On the interior after a, maximality forces negativity, hence monotonicity.
  have hmono : MonotoneOn y (Icc a t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dy) (convex_Icc a t)
      (hc.mono htotal) (fun s hs ↦ (hd s (htotal (interior_subset hs))).mono
        (interior_subset.trans htotal)) ?_
    intro s hs
    have hst : s ∈ Ioo a t := by rwa [interior_Icc] at hs
    apply hsign s (htotal (interior_subset hs))
    exact lt_of_not_ge fun h ↦ hst.1.not_ge (hlast ⟨hseg (interior_subset hs), h⟩)
  exact hya.trans (hmono (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2)

end SafeAutonomyCBF
