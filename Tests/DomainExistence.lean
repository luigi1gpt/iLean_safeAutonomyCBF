module

import ILeanSafeAutonomyCBF.Feasibility.Existence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Existence from feasible starts can be strictly weaker than forward completeness

For x' = -x² the exact set of initial states admitting a global solution
is [0,∞). A negative value anywhere on a ray forces a pole in finite time.
-/

open Set SafeAutonomyCBF

namespace DomainExistenceTests

noncomputable section

def F (p : ℝ × ℝ) : ℝ := -(p.2 ^ 2)

theorem domain : IsForwardCompleteOn F (Ici 0) := by
  intro z hz
  refine ⟨fun t ↦ z * (1 + z * t)⁻¹, ?_, by simp⟩
  intro t ht
  have hp : 0 < 1 + z * t := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hz ht)
  have hd := ((((hasDerivAt_id' t).const_mul z).const_add 1).inv hp.ne').const_mul z
  rw [div_eq_mul_inv, ← inv_pow] at hd
  convert hd.hasDerivWithinAt using 1
  simp only [F]
  ring

/-- Any negative value would persist by monotonicity. Its reciprocal
would then have derivative one until it reached zero, a contradiction. -/
theorem nonnegative {x : ℝ → ℝ} (hx : IsSolution F x) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ x s := by
  by_contra! hneg
  have anti : AntitoneOn x (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ -(x t ^ 2)) (convex_Ici 0)
      (fun t ht ↦ (hx t ht).continuousWithinAt)
      (fun t ht ↦ (hx t (interior_subset ht)).mono interior_subset)
      (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
  let d := s - (x s)⁻¹
  have hsd : s < d := by unfold d; linarith [inv_lt_zero.mpr hneg]
  have hn (t : ℝ) (ht : s ≤ t) : x t < 0 :=
    (anti hs (hs.trans ht) ht).trans_lt hneg
  have hd (t : ℝ) (ht : t ∈ Icc s d) :
      HasDerivWithinAt (fun r ↦ (x r)⁻¹) 1 (Icc s d) t := by
    have h := (hx t (hs.trans ht.1)).inv (hn t ht.1).ne
    rw [F, neg_neg, div_self (pow_ne_zero 2 (hn t ht.1).ne)] at h
    exact h.mono (fun _ hu ↦ hs.trans hu.1)
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (x t)⁻¹) (fun _ ↦ 1)
    hsd (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have he' := (div_eq_iff (sub_pos.mpr hsd).ne').mp he.symm
  have hlast := inv_lt_zero.mpr (hn d hsd.le)
  dsimp [d] at he' hlast
  linarith

theorem invariant : IsFeasibilityForwardInvariant F (Ici 0) :=
  fun _ hx _ ↦ nonnegative hx

theorem runs (z : ℝ) (hz : 0 ≤ z) :
    ∃ x, IsSolution F x ∧ x 0 = z ∧ ∀ t ≥ 0, 0 ≤ x t :=
  invariant.exists_feasible_iff.mpr domain z hz

theorem not_complete : ¬ IsForwardComplete F := by
  intro hc
  obtain ⟨x, hx, he⟩ := hc (-1)
  have h := nonnegative hx 0 le_rfl
  linarith

end
end DomainExistenceTests
