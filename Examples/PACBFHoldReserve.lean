module

public import Examples.PACBFHoldFlow
public import Examples.PACBFHoldRow
public import Examples.PACBFHoldOptimum
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveHoldMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # What can be certified for the first ACC hold in §6.2.3?

The same physical force is optimal for every nonnegative reserve. We
distinguish refreshing slacks, re-solving the program and meeting the
disturbed inequality with the issued physical and auxiliary commands.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFForce (start)
open Examples.PACBFNoise Examples.PACBFACC

namespace Examples.PACBFHold

@[expose] public noncomputable section

def current (m : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  point noisyRoad t 2 (9 / 20) η (f t) (penalty m t)

theorem penalty_lower {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) : 1 / 10 ≤ penalty m t :=
  le_add_of_nonneg_right (mul_nonneg (nu_nonneg hm) ht)

theorem force_legal (t : ℝ) : uStar ∈ Icc (noisyRoad.lower t) (noisyRoad.upper t) := by
  norm_num [mem_Icc, uStar, ForceBounds.lower, ForceBounds.upper, noisyRoad,
    PACBFForce.limits, table]

theorem fixed_iff {m : ℝ} (hm : 0 ≤ m) (f : ℝ → ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∃ δ, (current m f t).Feasible ((uStar, nu m), rStar, δ)) ↔ 0 ≤ margin m f t := by
  simp only [current, point, RobustGap.feasible_iff]
  constructor
  · rintro ⟨_, _, _, _, hu, _⟩
    exact hu
  · intro hu
    exact ⟨soft (f t) (penalty m t) (uStar, nu m), force_legal t,
      add_nonneg (nu_nonneg hm) (le_trans (by norm_num) (penalty_lower hm ht)),
      zero_le_one.trans rStar_bounds.1, hu, fun _ ↦ le_rfl⟩

variable {ω : Noise} {f : ℝ → ℝ × ℝ} (hf : Sol ω start uStar f)

include hf

private theorem state_bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    891 / 10 ≤ gap table.l₀ (f t) ∧ -(654 / 100) ≤ rel table.vp (f t) := by
  simp only [gap, rel, table]
  constructor <;> linarith [(speed_on hf t ht).2, (distance_on hf t ht).1, ht.2]

/-- Even at zero reserve the physical trajectory is safe on this segment,
and the program with fresh decisions is feasible at every instant. -/
theorem segment_safe {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    891 / 10 ≤ gap table.l₀ (f t) ∧ 37 / 100 ≤ level m f t ∧ (current m f t).IsFeasible := by
  obtain ⟨hb, hs⟩ := state_bounds hf t ht
  refine ⟨hb, ?_, (feasible_iff _ _ _ _ _ _ _).mpr (Or.inl (by linarith))⟩
  unfold level RobustGap.level
  linarith [mul_le_mul (penalty_lower hm ht.1) hb (by norm_num)
    (le_trans (by norm_num) (penalty_lower hm ht.1))]

/-- Keep the beneficial ν term in the exact increment. Dropping it would
lose the useful quarter-unit certificate. -/
theorem margin_lower {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    m - (5 / 2 - 71 * m / 90) * t ≤ margin m f t := by
  obtain ⟨hb, hs⟩ := state_bounds hf t ht
  have hl : 80 ≤ rel table.vp (f t) - 2 + rStar * gap table.l₀ (f t) := by
    linarith [mul_le_mul_of_nonneg_right rStar_bounds.1 (show 0 ≤ gap table.l₀ (f t) by linarith)]
  have h := RobustGap.row_lower_of_rates (p := 1 / 10) (σ := 9 / 20)
    (s₀ := -(611 / 100)) (b₀ := 90) (a₀ := aStar) (S := 43 / 10) (B := 9) (A := 0)
    (a := table.acceleration (f t).1 uStar)
    (by norm_num) (nu_nonneg hm) (zero_le_one.trans rStar_bounds.1) ht.1
    (by simpa using acceleration_on hf t ht)
    (by simp only [rel, table]; linarith [(speed_on hf t ht).2])
    (by simp only [gap, table]; linarith [(distance_on hf t ht).1]) hl
  have h₀ : RobustGap.row 2 (9 / 20) 90 (-(611 / 100)) (1 / 10) aStar (nu m) rStar = m := by
    unfold RobustGap.row RobustGap.level
    linarith only [row_initial m]
  rw [h₀] at h
  have hrate : RobustGap.lossRate (1 / 10) (nu m) rStar 0 (43 / 10) 9 80 ≤
      5 / 2 - 71 * m / 90 := by
    unfold RobustGap.lossRate nu aStar uStar
    linarith [rStar_bounds.2]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hrate ht.1) m).trans h

theorem corrected {m : ℝ} (hm : 1 / 4 ≤ m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    71 / 3600 ≤ margin m f t ∧
    (∃ δ, (current m f t).Feasible ((uStar, nu m), rStar, δ)) ∧
    ∀ w ∈ Icc (-2 : ℝ) 2, ∀ e ∈ Icc (-(9 / 20) : ℝ) (9 / 20),
      0 ≤ -table.acceleration (f t).1 uStar - e + nu m * gap table.l₀ (f t) +
        penalty m t * (rel table.vp (f t) + w) + rStar * level m f t := by
  have hm₀ : 0 ≤ m := by linarith
  have hl : 71 / 3600 ≤ margin m f t := by
    linarith [margin_lower hf hm₀ t ht, ht.2, mul_le_mul_of_nonneg_right hm ht.1]
  have hu : 0 ≤ margin m f t := by linarith
  exact ⟨hl, (fixed_iff hm₀ f ht.1).mpr hu,
    (RobustGap.row_iff (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 9 / 20)
      (le_trans (by norm_num) (penalty_lower hm₀ ht.1)) _ _ _ _ _).mp hu⟩

omit hf in
theorem cost_increase (m : ℝ) : cost η (best m) - cost η (best 0) = 2 * η * m / (90 * scale) := by
  simp only [cost, best, nu_eq m]
  ring

end

end Examples.PACBFHold
