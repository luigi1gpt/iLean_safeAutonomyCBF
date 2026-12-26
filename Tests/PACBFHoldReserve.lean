module

import Examples.PACBFHoldThreshold
import Examples.PACBFHoldBackup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A robust optimal first hold and a separate robust feedback

The first bound follows from a one-sided rate estimate. It is not a
necessity result for the true least reserve. The backup has a sharp
tube-wide threshold and is not the optimizer at the prescribed start.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.PACBFHold Examples.PACBFNoise Examples.PACBFACC
open Examples.PACBFForce (start)
open Examples.ACC (gap)
open Examples.ACCResistance (table)

namespace PACBFHoldReserve

noncomputable section

theorem sufficient_margin {m : ℝ} (hm : 225 / 971 ≤ m)
    {ω : Noise} {f : ℝ → ℝ × ℝ} (hf : Sol ω start uStar f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    ∃ δ, (current m f t).Feasible ((uStar, nu m), rStar, δ) := by
  have hm₀ : 0 ≤ m := by linarith
  exact (coversFirst_iff hm₀).mpr (threshold_bounds.2.trans hm) ω f hf t ht

/-- Some strictly positive reserves are too small. The least one works. -/
theorem threshold_test :
    (0 < threshold / 2 ∧ ¬ CoversFirst (threshold / 2)) ∧
    CoversFirst threshold ∧ CoversFirst (1 / 4) := by
  have hp := threshold_bounds.1
  have hh : 0 < threshold / 2 := by linarith
  exact ⟨⟨hh, fun h ↦ (by linarith : ¬ threshold ≤ threshold / 2)
    ((coversFirst_iff hh.le).mp h)⟩, sharp.1.2,
    (coversFirst_iff (by norm_num)).mpr (by linarith [threshold_bounds.2])⟩

theorem first_hold :
    (Q.reserve (1 / 4)).IsOptimal (best (1 / 4)) ∧
    (∀ z, (Q.reserve (1 / 4)).IsOptimal z → z = best (1 / 4)) ∧
    (best (1 / 4)).1.1 = (best 0).1.1 ∧ nu (1 / 4) = nu 0 + 1 / 360 ∧
    cost η (best (1 / 4)) - cost η (best 0) = η / (180 * scale) ∧
    ∀ ω : Noise, (∃ f, Sol ω start uStar f) ∧
      ∀ f, Sol ω start uStar f → ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        uStar ∈ (noisyRoad.box.atTime t).inputs ∧
        891 / 10 ≤ gap table.l₀ (f t) ∧ 37 / 100 ≤ level (1 / 4) f t ∧
        71 / 3600 ≤ margin (1 / 4) f t ∧
        ∃ δ, (current (1 / 4) f t).Feasible ((uStar, nu (1 / 4)), rStar, δ) := by
  have hm : (0 : ℝ) ≤ 1 / 4 := by norm_num
  refine ⟨optimal hm, Examples.PACBFHold.unique hm, rfl, ?_, ?_,
    fun ω ↦ ⟨exists_flow ω, fun f hf t ht ↦ ?_⟩⟩
  · rw [nu_eq]; norm_num
  · rw [cost_increase]; ring
  · obtain ⟨hb, hl, _⟩ := segment_safe hf hm t ht
    obtain ⟨hr, hδ, _⟩ := corrected hf (le_refl (1 / 4)) t ht
    exact ⟨(noisyRoad.mem_iff _ _).mpr (force_legal t), hb, hl, hr, hδ⟩

theorem alternative :
    (Q.reserve (1 / 4)).Feasible (policy 0 start) ∧
    ¬ (Q.reserve (1 / 4)).IsOptimal (policy 0 start) ∧
    Program.RobustRun (fun k ↦ backupPoint (1 / 4) (tick k)) policy flow (backupGood (1 / 4))
      (1 / 10) 300 0 start ∧
    (Q.reserve (1 / 2)).Feasible (policy 0 start) ∧
    ¬ (∀ k x, x ∈ tube k → (backupPoint (1 / 2) (tick k) x).Feasible (policy k x)) :=
  ⟨backup_feasible, backup_not_optimal (by norm_num : (0 : ℝ) ≤ 1 / 4),
    backup_300, (backup_feasible_iff (1 / 2)).mpr (by norm_num),
    fun h ↦ (by norm_num : ¬(1 / 2 : ℝ) ≤ 3963 / 11000)
      ((backup_tube_iff (by norm_num)).mp h)⟩

end

end PACBFHoldReserve
