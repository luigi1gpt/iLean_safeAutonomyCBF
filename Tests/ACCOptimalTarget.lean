module

import Examples.ACCOptimalTarget
import all Tests.ACCTracking
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Physical QP tracking under (4.37)

All three finite windows and the asymptotic test refer to the same run.
The latter uses the gap dynamics, independently of the finite-time bounds.
-/

open Set Filter Topology SafeAutonomyCBF.SampledData
open Examples.ACCResistance Examples.ACCResistance.Optimal

namespace Tests.ACCOptimalTarget

noncomputable section

variable {p q : ℝ} {d : ℕ → ℝ × ℝ} {r : ℕ → ℝ → ℝ × ℝ}

theorem below_target (h : Run p q d r) (hg : Gains p q) (t : ℝ) (ht : 0 ≤ t) :
    (clock.stitch r t).1 < desired := by
  have hp : 0 < 1 / Real.sqrt (1 / 324 + 40 * t) := by positivity
  exact sub_pos.mp (hp.trans_le (h.error_time hg t ht))

/-- A tolerance misses every instant through the specified closed horizon,
including all switches and the terminal time. -/
theorem through (h : Run p q d r) (hg : Gains p q) (N : ℕ) {T ε : ℝ}
    (hT : clock.tick N = T) (he : 0 < ε)
    (hc : 1 / 324 + 4 * (N : ℝ) < (1 / ε) ^ 2) :
    ∀ t ∈ Icc 0 T, ε < desired - (clock.stitch r t).1 := by
  subst T
  intro t ht
  refine lt_of_lt_of_le ?_ (h.error_horizon hg N t ht)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), mul_comm, ← lt_div_iff₀ he]
  exact (Real.sqrt_lt' (one_div_pos.mpr he)).mpr hc

theorem no_limit (h : Run p q d r) (hg : Gains p q) :
    ¬ Tendsto (fun t ↦ (clock.stitch r t).1) atTop (𝓝 desired) := by
  apply ACCTrackingTests.no_held_tracking h.held
  intro n
  simpa [clock, Schedule.periodic] using (h.tick hg n).distance

/-- The quantifier over optimizers is nonvacuous at each tested pair. -/
def Checked (p q : ℝ) : Prop :=
  (∃ d r, Run p q d r) ∧
  ∀ d r, Run p q d r →
    (∀ t ≥ 0, (clock.stitch r t).1 < desired) ∧
    (∀ t ∈ Icc (0 : ℝ) 12, 0.045 < desired - (clock.stitch r t).1) ∧
    (∀ t ∈ Icc (0 : ℝ) 30, 0.028 < desired - (clock.stitch r t).1) ∧
    (∀ t ∈ Icc (0 : ℝ) 60, 0.020 < desired - (clock.stitch r t).1) ∧
    ¬ Tendsto (fun t ↦ (clock.stitch r t).1) atTop (𝓝 desired)

theorem check (hg : Gains p q) : Checked p q := by
  refine ⟨exists_run hg, fun _ _ h ↦
    ⟨below_target h hg, through h hg 120 ?_ ?_ ?_, through h hg 300 ?_ ?_ ?_,
      through h hg 600 ?_ ?_ ?_, no_limit h hg⟩⟩ <;>
    norm_num [clock, Schedule.periodic, step]

theorem five_pairs :
    Checked 1 1 ∧ Checked 1 2 ∧ Checked 2 2 ∧ Checked 4 4 ∧ Checked (1 / 2) 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply check <;> constructor <;> norm_num

/-- Four excluded targets, one boundary target and one strictly allowed target. -/
theorem ceilings :
    table.speedLimit 1 1 < desired ∧ table.speedLimit 1 2 < desired ∧
    table.speedLimit 2 2 < desired ∧ table.speedLimit 4 4 < desired ∧
    table.speedLimit (654 / 1031) 1 = desired ∧ desired < table.speedLimit (1 / 2) 1 := by
  norm_num [Model.speedLimit, table, desired]

theorem critical :
    (∀ p : ℝ, 0 < p → (desired ≤ table.speedLimit p 1 ↔ p ≤ 654 / 1031)) ∧
    table.speedLimit (654 / 1031) 1 = desired ∧ Checked (654 / 1031) 1 :=
  ⟨fun _ hp ↦ ACCTrackingTests.gain_threshold hp, ceilings.2.2.2.2.1,
    check (by constructor <;> norm_num)⟩

/-- Entering a 0.01 m/s tolerance at a sample requires at least 2500
elapsed holds. The estimate does not assert entry at any later sample. -/
theorem tolerance_tick (h : Run p q d r) (hg : Gains p q) (n : ℕ)
    (he : desired - (clock.stitch r (clock.tick n)).1 ≤ 0.01) : 2500 ≤ n := by
  have hz : clock.tick n = (n : ℝ) * (1 / 10) := by simp [clock, Schedule.periodic, step]
  have ht : 0 ≤ clock.tick n := by rw [hz]; positivity
  have hl := h.tolerance_time hg ht he
  rw [hz] at hl
  by_contra! hm
  have hn : (n : ℝ) ≤ 2499 := by exact_mod_cast (show n ≤ 2499 from Nat.le_of_lt_succ hm)
  linarith only [hl, hn]

end
end Tests.ACCOptimalTarget
