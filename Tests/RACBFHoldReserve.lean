module

import Examples.RACBFHoldReserve
import Examples.RACBFHoldAuxOnly
import Examples.RACBFHoldBackup
import Mathlib.Tactic.NormNum

/-! # Tests of the two reserves for the corrected gain in §6.3.3

The auxiliary-only optimum is tested against an actual disturbance path.
The two-row optimum is tested against all full-amplitude paths.
-/

open Set SafeAutonomyCBF.PACBF Examples.RACBFHold Examples.RACBFOptimalRun
open Examples.PACBFACC (noisyRoad)
open Examples.RACBFFull (Noise)
open Examples.ACCResistance (table)

namespace RACBFHoldReserve

noncomputable section

theorem auxiliary_alone :
    (tightened (1 / 50) 0).IsOptimal auxOnly ∧
    (∀ z, (tightened (1 / 50) 0).IsOptimal z → z = auxOnly) ∧
    (∃ f, Flow init auxOnly worst f) ∧
    ∀ f, Flow init auxOnly worst f →
      (∀ t ∈ Icc (0 : ℝ) (1 / 10), 0 ≤ auxRow auxOnly (f t)) ∧
      mainRow auxOnly (f 0) = 0 ∧
      HasDerivWithinAt (auxOnlyMain f) (-(79203 / 343750)) (Ici 0) 0 ∧
      ∃ ε > (0 : ℝ), ε ≤ 1 / 10 ∧ ∀ t ∈ Ioo 0 ε, ¬ Held k noisyRoad t auxOnly (f t) := by
  have hb : (0 : ℝ) ≤ 1 / 50 := by norm_num
  have hu : noisyRoad.lower 0 ≤ uStar - 1650 * (1 / 50 + 0) := by
    norm_num [ForceBounds.lower, noisyRoad, Examples.PACBFForce.limits, table, uStar]
  have hs : auxOnly.1.1 ∈ Icc (-32373 / 10) uStar := by
    norm_num [auxOnly, best, uStar, mem_Icc]
  refine ⟨optimal hb le_rfl hu, Examples.RACBFHold.unique hb le_rfl hu, exists_flow hs worst,
    fun f hf ↦ ⟨(aux_exact hf).mpr ?_, auxOnly_start hf, auxOnly_deriv hf, ?_⟩⟩
  · norm_num [auxOnly, best, nuStar]
  · obtain ⟨ε, hε, hd, hneg⟩ := auxOnly_failure hf
    exact ⟨ε, hε, hd, fun t ht h ↦ (hneg t ht).not_ge h.2.2.2⟩

def corrected := best (1 / 50) (7 / 100)

theorem two_reserves :
    corrected.1 = (-(256068 / 100), -(18 / 100)) ∧
    (tightened (1 / 50) (7 / 100)).IsOptimal corrected ∧
    (∀ z, (tightened (1 / 50) (7 / 100)).IsOptimal z → z = corrected) ∧
    ∀ ω : Noise, (∃ f, Flow init corrected ω f) ∧
      ∀ f, Flow init corrected ω f → ∀ t ∈ Icc (0 : ℝ) (1 / 10),
        Held k noisyRoad t corrected (f t) ∧ 1 / 1000 ≤ mainRow corrected (f t) ∧
        Good k noisyRoad t corrected (f t) ∧
        ∃ z, (program k noisyRoad t (f t)).IsOptimal z := by
  refine ⟨by norm_num [corrected, best, uStar, nuStar], ?_⟩
  exact robust_best (b := 1 / 50) (m := 7 / 100)
    (by norm_num [mem_Icc]) le_rfl (by norm_num [uStar])

theorem backup_comparison :
    Q.Feasible (backup init) ∧ ¬ Q.IsOptimal (backup init) ∧
    BackupRun noisyRoad 300 ∧ BackupRun Examples.PACBFForce.limits 300 :=
  ⟨backup_initial.1, backup_initial.2, backup_road300, backup_ramp300⟩

end

end RACBFHoldReserve
