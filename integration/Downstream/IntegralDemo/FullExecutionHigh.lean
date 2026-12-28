module

import ILeanSafeAutonomyCBF
import all IntegralDemo.HighSequence
import IntegralDemo.HighModel
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Full execution of a double integrator, with two dwell certificates

The actual periods are 1/2. The smallest margin among monitored faces
is 1/4. Even weakening that bound to 1/(4(n+1)) keeps a divergent sum.
-/

open scoped Topology
open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open IntegralDemo.HighHold IntegralDemo.HighSequence

namespace IntegralDemo.FullExecutionHigh

noncomputable section

/-- Both error derivatives vanish, and only position displacement grows. -/
theorem margin (n : ℕ) {η : ℝ} (hη : η ≤ 1 / 4) :
    (obs n).Dwell (τ.tick n) (τ.tick (n + 1)) η 1 := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ _ _ _ ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · simp [obs, highObserve, P, zero_error]
    linarith
  · intro t ht
    simpa [obs, highObserve, zero_error] using ht.1
  · simpa [obs, highObserve, P, zero_error] using hη
  · intro t ht
    simpa [obs, highObserve, zero_error] using ht.1
  · simp [obs, highObserve, P]
    linarith
  · intro t ht
    cases i
    · simp [obs, highObserve, P, coord, path, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    · simpa [obs, highObserve, P, coord, path] using ht.1

/-- Physical state joins by equality. The high-order inequalities use the
separate link of the two physical layers on the old and new domains. -/
theorem uniform :
    FullExecution τ (field S) Prod.fst
      (fun n ↦ command (segment n).P.dir (segment n).u) (fun _ ↦ path) :=
  high_full_of_uniform τ (fun _ ↦ path) (m := 2) (by decide) segment first initial
    (fun n ↦ (join n).transfer) (fun _ ↦ rfl) (η := 1 / 4) (L := 1)
    (by norm_num) one_pos (fun n ↦ margin n le_rfl)

def reserve (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) * (1 / 4)

theorem reserve_bounds (n : ℕ) : 0 < reserve n ∧ reserve n ≤ 1 / 4 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : 0 < (n : ℝ) + 1 := by linarith
  have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨mul_pos (div_pos one_pos hp) (by norm_num),
    mul_le_of_le_one_left (by norm_num) h⟩

/-- Only this weaker certificate tends to zero. Contact intervals stay at 1/2. -/
theorem reserve_vanishes : Tendsto reserve atTop (𝓝 0) := by
  simpa only [zero_mul] using!
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ((1 : ℝ) / 4)

theorem divergent :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, reserve n / 1) atTop atTop := by
  simpa only [reserve, div_one, Finset.sum_mul] using
    Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const
      (show (0 : ℝ) < 1 / 4 by norm_num)

theorem harmonic :
    FullExecution τ (field S) Prod.fst
      (fun n ↦ command (segment n).P.dir (segment n).u) (fun _ ↦ path) :=
  high_full_of_sum τ (fun _ ↦ path) (m := 2) (by decide) segment first initial
    (fun n ↦ (join n).transfer) (fun _ ↦ rfl) (η := reserve) (L := fun _ ↦ 1)
    (fun n ↦ (reserve_bounds n).1) (fun _ ↦ one_pos)
    (fun n ↦ margin n (reserve_bounds n).2) divergent

end

end IntegralDemo.FullExecutionHigh
