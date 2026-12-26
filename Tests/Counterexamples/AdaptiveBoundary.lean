module

import all Tests.PACBFBoundary
import all Tests.RACBFBoundary
import all Tests.PACBFDouble
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 142. The two budgets act on different coordinates

Both certificates use the same unrestricted double integrator. Compare
the frozen programs at the same physical state in the same physical box.
A cap on ν is an additional engineering constraint on the PACBF side.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison
open Tests.PACBFBoundary (P box physical_box slope offset domain)

namespace Counterexamples.AdaptiveBoundary

noncomputable section

abbrev Pen (G : Set ℝ) := penaltyCommands P G
abbrev Limited (M : ℝ) (G : Set ℝ) := penaltyCommands (auxCap P M) G
abbrev Rel := relaxationCommands ((Tests.RACBFBoundary.R box).point 0 ((1, -2), (1/2, -1)))

/-- The common state belongs to the low-level sets for both designs.
The last coefficient vanishes even though the physical gap is positive. -/
theorem certificates :
    let S := Examples.DoubleIntegrator.integrator
    PACBF.IsPACBFWith S PACBFDouble.A PACBFDouble.D
      (PACBF.value S PACBFDouble.A PACBFDouble.D) 0 ∧
    RACBF.IsRACBFWith S S Tests.RACBFBoundary.D 0 ∧
    ((1, -2), 2) ∈ PACBF.safe S PACBFDouble.A PACBFDouble.D 0 ∧
    ((1, -2), (1/2, -1)) ∈ RACBF.safe S S Tests.RACBFBoundary.D 0 ∧ P.slope = 0 :=
  ⟨Tests.PACBFBoundary.certificate, Tests.RACBFBoundary.certificate,
    Tests.PACBFBoundary.initial, Tests.RACBFBoundary.initial, slope⟩

theorem rel_eq : Rel = Icc 0 4 :=
  Tests.RACBFBoundary.projection box physical_box

theorem affine (u ν : ℝ) : P.offset (u, ν) = u - 4 + 1 * ν := by
  rw [one_mul, offset]

theorem unrestricted : Pen univ = Icc (-4) 4 :=
  zero_slope_full P slope domain affine zero_lt_one ⟨0, mem_univ _, le_rfl⟩

theorem terminal_only {B : ℝ} (hb : 0 ≤ B) : Pen (Iic B) = Icc (-4) 4 :=
  (zero_slope_eq P slope ⟨0, hb, le_rfl⟩).trans unrestricted

/-- Even a simultaneous restriction on the terminal multiplier has no
effect as long as one nonnegative choice remains. -/
theorem limited_eq {M : ℝ} {G : Set ℝ} (hm : 0 ≤ M) (hg : ∃ p ∈ G, 0 ≤ p) :
    Limited M G = cut (-4) 4 (4 - M) := by
  simpa only [one_mul] using
    auxCap_projection P slope domain affine zero_le_one hg (by linarith : -2 ≤ M)

theorem cap_eq {M : ℝ} (hm : 0 ≤ M) :
    Limited M univ = Icc (max (-4) (4 - M)) 4 :=
  limited_eq hm ⟨0, mem_univ _, le_rfl⟩

/-- A complete decision at the threshold: the soft row and the original
program are checked with the same ν as in the extra constraint. -/
theorem witness {M u r : ℝ} (hm : 0 ≤ M) (hu : u ∈ Icc (-4 : ℝ) 4)
    (ht : 4 - M ≤ u) (hr : 0 ≤ r) :
    (auxCap P M).Feasible ((u, M), r, fun _ ↦ 2 * M + 1) := by
  refine ⟨⟨(domain u M).mpr ⟨hu, by linarith⟩, le_rfl⟩, hr, ?_, ?_⟩
  · change 0 ≤ P.offset (u, M) + r * P.slope
    rw [offset, slope, mul_zero]
    linarith
  · intro i
    exact (Tests.PACBFBoundary.soft u M i).le

theorem comparison_iff {M : ℝ} (hm : 0 ≤ M) :
    (Limited M univ ⊂ Rel ↔ M < 4) ∧ (Limited M univ = Rel ↔ M = 4) ∧
      (Rel ⊂ Limited M univ ↔ 4 < M) := by
  have hp := auxCap_projection P slope domain affine zero_le_one
    ⟨0, mem_univ _, le_rfl⟩ (by linarith : -2 ≤ M)
  simpa only [sub_zero, div_one] using
    auxCap_compare hp rel_eq (by norm_num) (by norm_num) zero_lt_one

theorem box_iff {M : ℝ} (hm : 0 ≤ M) :
    Limited M univ = Icc (-4) 4 ↔ 8 ≤ M := by
  have hp := auxCap_projection P slope domain affine zero_le_one
    ⟨0, mem_univ _, le_rfl⟩ (by linarith : -2 ≤ M)
  have ht := auxCap_full_iff hp (by norm_num) zero_lt_one
  norm_num at ht
  exact ht

/-- The same frozen plants realize both strict containments. Even a
zero terminal budget allows the negative separating input at M = 6. -/
theorem separation :
    (0 : ℝ) ∈ Rel \ Limited 2 univ ∧ Limited 4 univ = Rel ∧
    (-2 : ℝ) ∈ Limited 6 (Iic 0) \ Rel ∧ (-4 : ℝ) ∈ Pen (Iic 0) \ Rel := by
  rw [rel_eq, cap_eq (by norm_num : (0 : ℝ) ≤ 2), cap_eq (by norm_num : (0 : ℝ) ≤ 4),
    limited_eq (by norm_num : (0 : ℝ) ≤ 6) (show ∃ p ∈ Iic (0 : ℝ), 0 ≤ p from
      ⟨0, le_rfl, le_rfl⟩), terminal_only le_rfl]
  norm_num [cut, max_def]

theorem counterexample142 :
    P.slope = 0 ∧ Pen univ = Icc (-4) 4 ∧ Rel = Icc 0 4 ∧
    (∀ B ≥ (0 : ℝ), Pen (Iic B) = Pen univ) ∧
    (∀ M ≥ (0 : ℝ), Limited M univ = Icc (max (-4) (4 - M)) 4 ∧
      (Limited M univ ⊂ Rel ↔ M < 4) ∧ (Limited M univ = Rel ↔ M = 4) ∧
      (Rel ⊂ Limited M univ ↔ 4 < M) ∧ (Limited M univ = Pen univ ↔ 8 ≤ M)) ∧
    (0 : ℝ) ∈ Rel \ Limited 2 univ ∧ Limited 4 univ = Rel ∧
    (-2 : ℝ) ∈ Limited 6 (Iic 0) \ Rel ∧ (-4 : ℝ) ∈ Pen (Iic 0) \ Rel := by
  refine ⟨slope, unrestricted, rel_eq, fun _ hb ↦ (terminal_only hb).trans unrestricted.symm,
    fun M hm ↦ ?_, separation⟩
  obtain ⟨hlt, heq, hgt⟩ := comparison_iff hm
  exact ⟨cap_eq hm, hlt, heq, hgt, by rw [unrestricted]; exact box_iff hm⟩

end

end Counterexamples.AdaptiveBoundary
