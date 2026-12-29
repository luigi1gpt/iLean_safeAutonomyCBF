module

import all Tests.EventRestart
import ILeanSafeAutonomyCBF.EventDriven.HighSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A failed link from a finite prefix to a permanent tail

Reuse the continuous scalar switch from EventRestart. For N = 0 there is
no pair of adjacent finite holds. The link to the ray still compares the
one-sided first layers. This first-order plant tests that hypothesis in
isolation and makes no claim to satisfy the other hypotheses of EVT-133.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open EventRestartTests.Switch

namespace EventTailLinkTests

noncomputable section

def τ : Schedule := Schedule.periodic (-1) 1 zero_lt_one

theorem prefix_levels {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    0 ≤ z t ∧ physicalLevel z α (Icc (-1) 0) 1 t = 1 + z t := by
  have hd : derivWithin z (Icc (-1) 0) t = 1 :=
    (old.mono Icc_subset_Iic_self t ht).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) t ht)
  constructor
  · rw [z, min_eq_left (by linarith [ht.2] : t ≤ -2 * t)]
    linarith [ht.1]
  · change derivWithin z (Icc (-1) 0) t + z t = _
    rw [hd]

/-- Both constrained levels are nonnegative on the finite hold. At its
endpoint the output stays at one while the first layer falls from 2 to -1.
Consequently the last link required by theorem72_tail cannot be supplied. -/
theorem broken_tail_link :
    Continuous z ∧
    IsSolutionOn (fun p ↦ F p.2 1) z (eventWindow τ 0) ∧
    IsSolutionOn (fun p ↦ F p.2 (-2)) z (Ici (τ.tick 1)) ∧
    (∀ t ∈ eventWindow τ 0, ∀ i < 2, 0 ≤ physicalLevel z α (eventWindow τ 0) i t) ∧
    z (τ.tick 1) = 1 ∧
    physicalLevel z α (eventWindow τ 0) 1 (τ.tick 1) = 2 ∧
    physicalLevel z α (Ici (τ.tick 1)) 1 (τ.tick 1) = -1 ∧
    ¬ LayerLink z α 2 (eventWindow τ 0) (Ici (τ.tick 1)) (τ.tick 1) ∧ z 1 < 0 := by
  have hτ : τ.tick 1 = 0 := by norm_num [τ, Schedule.periodic]
  have hw : eventWindow τ 0 = Icc (-1) 0 := by norm_num [eventWindow, τ, Schedule.periodic]
  rw [hw, hτ]
  obtain ⟨hc, hz, _, hr, _, failure⟩ := broken_link
  have hl : physicalLevel z α (Icc (-1) 0) 1 0 = 2 := by
    rw [(prefix_levels (t := 0) (by norm_num)).2, hz]
    norm_num
  refine ⟨hc, old.mono Icc_subset_Iic_self, new, ?_, hz, hl, hr, ?_, failure⟩
  · intro t ht i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (prefix_levels ht).1
    · rw [(prefix_levels ht).2]
      exact add_nonneg zero_le_one (prefix_levels ht).1
  · intro link
    linarith [link 1 (by decide)]

end

end EventTailLinkTests
