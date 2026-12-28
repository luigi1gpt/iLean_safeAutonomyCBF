module

import all Tests.Counterexamples.EventZeno
import ILeanSafeAutonomyCBF.EventDriven.FullSafety
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Nonuniform progress with actual contacts
The integrator and exact model have the same unit displacement between
events. Unbounded inputs here isolate the timing criterion. The bounded
input QP and the higher-order example live in the independent client.
-/

open Filter Set SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open scoped Topology

namespace FullExecutionTests

noncomputable section

def d (n : ℕ) : ℝ := 1 / (n + 1)
def a (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, d i
def u (n : ℕ) : ℝ := n + 1

theorem duration (n : ℕ) : a (n + 1) - a n = d n := by
  simp [a, Finset.sum_range_succ]

def τ : Schedule :=
  ⟨a, strictMono_nat_of_lt_succ fun n ↦ sub_pos.mp (by rw [duration]; unfold d; positivity)⟩

theorem clock : Tendsto τ.tick atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop

theorem separated : LocalDwell τ := (localDwell_iff τ).mpr clock

theorem no_uniform : ¬ ∃ δ > 0, ∀ n, δ ≤ τ.tick (n + 1) - τ.tick n := by
  rintro ⟨δ, hδ, h⟩
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact (h n).not_gt ((duration n).trans_lt hn)

def x (n : ℕ) (t : ℝ) : ℝ := n + u n * (t - a n)
def M (n : ℕ) : Monitor Unit :=
  ⟨0, 0, fun t _ ↦ x n t - x n (a n), 1, 1, 1⟩

theorem moved (n : ℕ) (t : ℝ) : x n t - x n (a n) = u n * (t - a n) := by
  simp [x]

theorem end_move (n : ℕ) : u n * (a (n + 1) - a n) = 1 := by
  rw [duration]
  unfold u d
  field_simp

theorem first (n : ℕ) : FirstAfter (M n).Hit (a n) (a (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inr ⟨(), ?_⟩), fun t ht ↦ ?_⟩
  · change |x n (a (n + 1)) - x n (a n)| = 1
    rw [moved, end_move, abs_one]
  apply Monitor.Inside.not_hit
  refine ⟨by simp [M], by simp [M], fun _ ↦ ?_⟩
  change |x n t - x n (a n)| < 1
  have hu : 0 < u n := by unfold u; positivity
  rw [moved, abs_of_pos (mul_pos hu (sub_pos.mpr ht.1))]
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 _) hu).trans_eq (end_move n)

theorem dwell (n : ℕ) : (M n).Dwell (a n) (a (n + 1)) 1 (u n) := by
  have hu : 0 < u n := by unfold u; positivity
  have zero : FaceDwell 0 1 (a n) (a (n + 1)) 1 (u n) :=
    ⟨by simp, fun t ht ↦ by simpa using mul_nonneg hu.le (sub_nonneg.mpr ht.1)⟩
  refine ⟨fun _ ↦ zero, fun _ ↦ zero, fun _ ↦ ⟨by simp [M], fun t ht ↦ ?_⟩⟩
  change |x n t - x n (a n) - (x n (a n) - x n (a n))| ≤ _
  rw [sub_self, sub_zero, moved, abs_of_nonneg (mul_nonneg hu.le (sub_nonneg.mpr ht.1))]

theorem run : FullExecution τ (fun _ v ↦ v) id u x := by
  have cover := (Monitor.inside_and_covers (τ := τ) (M := M) (margin := fun _ ↦ 1)
    (speed := u) dwell first (fun _ ↦ one_pos) (fun _ ↦ by unfold u; positivity)
    Real.tendsto_sum_range_one_div_nat_succ_atTop).2
  refine FullExecution.of_steps ⟨?_, ?_⟩ (τ.covers_ray_iff.mp cover) ?_ ?_
  · intro n t _
    exact (show HasDerivAt (x n) (u n) t by
      have h := (((hasDerivAt_id' t).sub_const (a n)).const_mul (u n)).const_add (n : ℝ)
      rw [mul_one] at h
      exact h).hasDerivWithinAt
  · intro n
    change x n (a (n + 1)) = x (n + 1) (a (n + 1))
    simp [x, end_move]
  · change 0 ≤ x 0 (a 0)
    simp [x]
  · intro n _ t ht
    change 0 ≤ (n : ℝ) + u n * (t - a n)
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by unfold u; positivity)
      (sub_nonneg.mpr ht.1))

example (t : ℝ) (ht : τ.tick 0 ≤ t) :
    HasDerivWithinAt (τ.stitch x) (τ.hold u t)
      (Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1))) t ∧ 0 ≤ τ.stitch x t :=
  (run.active ht).2

example (T : ℝ) : ∃ B : ℝ, ∀ t ∈ Icc (τ.tick 0) T, ‖τ.stitch x t‖ ≤ B :=
  run.bounded_prefix T

/-- The actual clock of counterexample 149 fails even the local criterion. -/
theorem fails_local : ¬ LocalDwell Counterexamples.EventZeno.τ := by
  intro h
  obtain ⟨n, hn⟩ := (((localDwell_iff _).mp h).eventually (eventually_ge_atTop 1)).exists
  exact (Counterexamples.EventZeno.tick_bounds n).2.not_ge hn

end

end FullExecutionTests
