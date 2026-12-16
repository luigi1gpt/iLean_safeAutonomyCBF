module

public import ILeanSafeAutonomyCBF.Foundations.ClassK
public import ILeanSafeAutonomyCBF.Foundations.Nonnegative

set_option linter.style.header false

/-! # Scalar comparison for a derivative with a gain term -/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

/-- The lower endpoint of the extended class K interval is included.
Ordinary class K on the nonnegative ray gives no information there. -/
theorem IsExtendedClassK.nonpos_of_nonpos {α : ℝ → ℝ} {a b s : ℝ}
    (h : IsExtendedClassK α a b) (hl : -b ≤ s) (hs : s ≤ 0) : α s ≤ 0 := by
  have h0 : (0 : ℝ) ∈ Ico (-b) a := ⟨neg_nonpos.mpr h.2.1.le, h.1⟩
  exact (h.2.2.1.monotoneOn ⟨hl, hs.trans_lt h.1⟩ h0 hs).trans_eq h.2.2.2

/-- For a scalar equation `y' = u - α(y)`, compare the forcing and the gain
to zero only where the value of the solution is negative. -/
theorem nonneg_of_forcing_nonneg_on_neg {a b : ℝ} {y u α : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (u t - α (y t)) (Icc a b) t)
    (hinit : 0 ≤ y a)
    (hsign : ∀ t ∈ Icc a b, y t < 0 → α (y t) ≤ 0)
    (hu : ∀ t ∈ Icc a b, y t < 0 → 0 ≤ u t) :
    ∀ t ∈ Icc a b, 0 ≤ y t :=
  nonneg_of_deriv_nonneg_of_neg_on hinit hd fun t ht hneg ↦
    sub_nonneg.mpr ((hsign t ht hneg).trans (hu t ht hneg))

end SafeAutonomyCBF
