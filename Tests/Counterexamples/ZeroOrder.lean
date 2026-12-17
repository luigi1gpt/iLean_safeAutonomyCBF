module

import ILeanSafeAutonomyCBF.HOCBF.OutputSafety
import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! # Counterexample 52. An empty intersection does not test the output

Use the system and trajectory on page 13 of the Chapter 3 audit. Even the
formal order-zero row and the sampled margin test pass. A second output on
the same trajectory starts strictly positive and becomes negative.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData

namespace Counterexamples.ZeroOrder

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ -1
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b : ℝ × ℝ → ℝ := Prod.snd
def α (_ : ℕ) : ℝ → ℝ := id
def k (_ : ℝ × ℝ) : ℝ := 1
def x (_ : ℝ) : ℝ := -1

theorem stationary (z : ℝ) (I : Set ℝ) : IsSolutionOn (S.closedLoop k) (fun _ ↦ z) I := by
  intro t _
  simpa [closedLoop, S, k] using (hasDerivAt_const t z).hasDerivWithinAt (s := I)

/-- Natural subtraction gives 0 - 1 = 0, so the formal row here is b + u. -/
theorem row (t : ℝ) : S.hocbfValue b α 0 (t, x t) 1 = 0 := by
  simp [hocbfValue, b, timeLieG, lieG, S, x]

def τ := Schedule.periodic 0 1 zero_lt_one
def cmd (_ : ℕ) : ℝ := 1
def pieces (_ : ℕ) := x

theorem held : IsHeldExecution τ S cmd pieces :=
  ⟨fun _ ↦ mem_univ _, fun _ ↦ stationary (-1) _, fun _ ↦ rfl⟩

/-- Apply HSD-007 itself with zero loss and zero reserve on a covering clock. -/
theorem stitched : ∀ t ∈ Ici (0 : ℝ), τ.stitch pieces t ∈ S.hocbfRegion b α 0 t := by
  have hc : τ.Covers (Ici 0) := by
    simpa [τ, Schedule.periodic] using
      τ.covers_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)
  refine held.safe_of_hocbf_margin hc (by rw [hocbfRegion_zero]; exact mem_univ _)
    (fun _ _ _ _ _ ↦ by simp)
    (L := fun _ ↦ 0) (fun _ ↦ le_rfl) ?_ ?_
  · intro n
    simp [cmd, pieces, row]
  · intro n t _
    simp [cmd, pieces, row]

theorem counterexample :
    IsSolutionFrom (S.closedLoop k) x 0 ∧ IsHeldExecution τ S cmd pieces ∧
    (∀ t ≥ (0 : ℝ), τ.stitch pieces t = x t ∧ x t ∈ S.hocbfRegion b α 0 t ∧
      1 ∈ S.hocbfInputs b α 0 (t, x t) ∧ b (t, x t) < 0) ∧
    ¬ S.HasHOCBFChain b α 0 0 :=
  ⟨stationary _ _, held, fun t ht ↦ ⟨rfl, stitched t ht, ⟨mem_univ _, (row t).ge⟩,
    neg_one_lt_zero⟩, fun h ↦ (lt_irrefl 0) h.degree.pos⟩

/-- Strictly safe output at the start still does not fix the zero-order rule. -/
def moving (p : ℝ × ℝ) : ℝ := p.2 + (p.1 - 2) ^ 2

theorem moving_row (t : ℝ) : S.hocbfValue moving α 0 (t, x t) 1 = (t - 2) ^ 2 := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (x t)).add_const ((t - 2) ^ 2)
  rw [hocbfValue, Nat.zero_sub, hocbfPsi_zero, timeLieG, lieG]
  erw [hd.fderiv]
  simp [S, moving, x, add_right_comm]

theorem strict_start :
    0 < moving (0, x 0) ∧ moving (2, x 2) < 0 ∧
    ∀ t ≥ (0 : ℝ), x t ∈ S.hocbfRegion moving α 0 t ∧
      1 ∈ S.hocbfInputs moving α 0 (t, x t) := by
  refine ⟨by norm_num [moving, x], by norm_num [moving, x], fun t _ ↦
    ⟨by simp, mem_univ _, ?_⟩⟩
  rw [moving_row]
  exact sq_nonneg _

/-- The same trajectory cannot pass the order-one intersection test. -/
theorem fails_order_one : ¬ ∀ t ∈ Ici (0 : ℝ), x t ∈ S.hocbfRegion moving α 1 t :=
  fun h ↦ strict_start.2.1.not_ge (hocbf_nonneg_on zero_lt_one h 2 (by norm_num))

/-- At order one the invariant region requires nonnegative initial state. -/
theorem positive_order :
    IsTimeVaryingInvariantFrom (S.closedLoop k) (S.hocbfRegion b α 1) 0 := by
  intro y hy ha t ht i hi
  obtain rfl : i = 0 := by omega
  refine nonneg_of_deriv_nonneg_of_neg_on (y := y) (dy := fun _ ↦ 0)
    (hocbf_nonneg_of_mem zero_lt_one ha) ?_ (fun _ _ _ ↦ le_rfl) t (right_mem_Icc.mpr ht)
  intro s hs
  simpa [closedLoop, S, k] using (hy s hs.1).mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)

theorem positive_start {y : ℝ → ℝ} (hy : IsSolutionFrom (S.closedLoop k) y 0)
    (hz : 0 ≤ y 0) : ∀ t ≥ (0 : ℝ), 0 ≤ b (t, y t) := by
  apply positive_order.hocbf_nonneg zero_lt_one hy
  intro i hi
  obtain rfl : i = 0 := by omega
  exact hz

end

end Counterexamples.ZeroOrder
