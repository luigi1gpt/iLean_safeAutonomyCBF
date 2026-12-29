module

import all Tests.HighPairHold
import all Tests.PairColumn
import ILeanSafeAutonomyCBF.EventDriven.HighPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A coupled pair model with opposite ego and full signs. The actual
command is zero. The displacement face of the common ego wins every race. -/

open Set Filter SafeAutonomyCBF.EventDriven SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.SampledData HighPairHoldTests
open PairColumnTests hiding ego

namespace HighPairNetworkTests

noncomputable section

def cols (n : ℕ) (ij : Bool × Unit) := (piece n ij.1).inputColumn ij.2

theorem full_sign (n : ℕ) (ij : Bool × Unit) (t : ℝ) : cols n ij t = -1 := by
  obtain ⟨i, _⟩ := ij
  exact column n i t

theorem period (n : ℕ) : τ.tick (n + 1) = τ.tick n + 1 := by
  simp [τ, Schedule.periodic]

theorem dwell (n : ℕ) : ColumnDwell (cols n) (τ.tick n) (τ.tick (n + 1)) (1 / 8) 1 := by
  rw [show cols n = fun _ _ ↦ -1 from funext fun ij ↦ funext fun t ↦ full_sign n ij t]
  exact ⟨fun _ ↦ continuousOn_const, fun _ ↦ by norm_num,
    fun _ _ ht ↦ by simpa using sub_nonneg.mpr ht.1⟩

theorem first (n : ℕ) :
    FirstAfter (highSeven (HighPairHoldTests.ego n) (peers n) (cols n) (τ.tick n))
      (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, .inr (.inl (.inr (.inr ⟨(), ?_⟩))), ?_⟩
  · change |τ.tick (n + 1) - τ.tick n| = 1
    rw [period, add_sub_cancel_left, abs_one]
  intro t ht
  have hn (i : Bool) : (peers n i).Inside t := by
    norm_num [HighMonitor.Inside, peers]
  have he : (HighPairHoldTests.ego n).Inside t := by
    have hlt := ht.2
    rw [period] at hlt
    refine ⟨fun _ ↦ by norm_num [HighPairHoldTests.ego],
      fun _ _ _ _ ↦ by norm_num [HighPairHoldTests.ego], ?_⟩
    intro _
    change |t - τ.tick n| < 1
    rw [abs_of_pos (sub_pos.mpr ht.1)]
    linarith
  rintro (⟨i, h⟩ | h | ⟨ij, h⟩)
  · exact (hn i).not_hit h
  · exact he.not_hit h
  · exact h (by rw [full_sign, full_sign])

def output (i : Bool) (t : ℝ) := pos 1 (x t, y i t)

theorem output_eq (i : Bool) (t : ℝ) :
    output i t = t - (if i then -12 else -10) := by
  simp [output, pos, gap, x, y]

theorem lower (i : Bool) (n k : ℕ) (hk : k < 2) (t : ℝ) (ht : t ∈ eventWindow τ n) :
    physicalLevel (output i) (fun _ ↦ id) (eventWindow τ n) k t =
      output i t + k := by
  have hd : HasDerivAt (output i) 1 t := by
    rw [funext (output_eq i)]
    exact (hasDerivAt_id' t).sub_const _
  have hu : UniqueDiffOn ℝ (eventWindow τ n) := uniqueDiffOn_Icc (τ.strict n.lt_succ_self)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp [physicalLevel]
  · simp only [physicalLevel, hd.hasDerivWithinAt.derivWithin (hu _ ht), id_eq, Nat.cast_one]
    exact add_comm _ _

theorem link (n : ℕ) (i : Bool) : LayerLink (output i) (fun _ ↦ id) 2
    (eventWindow τ n) (eventWindow τ (n + 1)) (τ.tick (n + 1)) := by
  intro k hk
  rw [lower i n k hk _ ⟨(τ.strict n.lt_succ_self).le, le_rfl⟩,
    lower i (n + 1) k hk _ ⟨le_rfl, (τ.strict (n + 1).lt_succ_self).le⟩]

theorem initial (i : Bool) :
    ∀ k < 2, 0 ≤ physicalLevel (output i) (fun _ ↦ id) (eventWindow τ 0) k (τ.tick 0) := by
  intro k hk
  rw [lower i 0 k hk _ ⟨le_rfl, (τ.strict Nat.zero_lt_one).le⟩, output_eq]
  apply add_nonneg _ (Nat.cast_nonneg _)
  cases i <;> norm_num [τ, Schedule.periodic]

theorem coupled :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ output i t := by
  refine seven_high_pair (m := 2) (τ := τ) (F := fun _ ↦ field (A 2))
    (g := fun _ ↦ pos 1) (z := x) (y := y) (α := fun _ _ ↦ id)
    (ego := HighPairHoldTests.ego) (peers := peers) (u := fun _ ↦ 0)
    (margin := fun _ ↦ 1 / 8) (speed := fun _ ↦ 1) (by decide)
    piece shared split_monitor egod peerd (fun n ↦ dwell n) (fun _ ↦ by norm_num)
    (fun _ ↦ zero_lt_one) first ?_ initial link
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show (0 : ℝ) < 1 / 8 by norm_num)

end

end HighPairNetworkTests
