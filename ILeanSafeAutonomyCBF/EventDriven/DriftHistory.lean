module

public import ILeanSafeAutonomyCBF.EventDriven.Reset
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Drift history in (7.19)–(7.20)

Index zero is the initial value, before any correction. Positive indices
number actual updates. The literal sum includes a supplied sample at zero.
Reconstruction and incremental updates both start from a fixed baseline
and use the innovations numbered 1 through k.

These sequences describe drift values. To apply them to state-dependent
models one must also identify the drift at the actual pre-reset state.
-/

@[expose] public noncomputable section

open SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

namespace DriftHistory

variable {E : Type*} [NormedAddCommGroup E]

/-- Add the entire prefix in (7.20) again to the preceding value. -/
def cumulative (b : E) (d : ℕ → E) : ℕ → E
  | 0 => b
  | k + 1 => cumulative b d k + driftSum d (k + 1)

/-- Recompute from the original baseline, using each positive index once. -/
def rebuild (b : E) (d : ℕ → E) (k : ℕ) : E :=
  b + ∑ i ∈ Finset.range k, d (i + 1)

/-- Use just the latest innovation at each update. -/
def incremental (b : E) (d : ℕ → E) : ℕ → E
  | 0 => b
  | k + 1 => incremental b d k + d (k + 1)

/-- Reconstruction gives exactly one new summand at an update. -/
theorem rebuild_succ (b : E) (d : ℕ → E) (k : ℕ) :
    rebuild b d (k + 1) = rebuild b d k + d (k + 1) := by
  rw [rebuild, Finset.sum_range_succ, rebuild, add_assoc]

/-- Both corrected rules agree on the same sequence of samples. -/
theorem incremental_eq_rebuild (b : E) (d : ℕ → E) (k : ℕ) :
    incremental b d k = rebuild b d k := by
  induction k with
  | zero => simp [incremental, rebuild]
  | succ k ih => rw [incremental, ih, rebuild_succ]

/-- Reusing the book's inclusive sum requires zero padding at index zero. -/
theorem rebuild_eq_driftSum (b : E) {d : ℕ → E} (hd : d 0 = 0) (k : ℕ) :
    rebuild b d k = b + driftSum d k := by
  induction k with
  | zero => simp [rebuild, driftSum, hd]
  | succ k ih => rw [rebuild_succ, ih, driftSum, driftSum, Finset.sum_range_succ d (k + 1),
      add_assoc]

/-- The excess from repeated addition is the sum of all earlier prefixes.
This identity includes any nonzero padding. -/
theorem cumulative_sub_incremental (b : E) (d : ℕ → E) (k : ℕ) :
    cumulative b d k - incremental b d k = ∑ i ∈ Finset.range k, driftSum d i := by
  induction k with
  | zero => simp [cumulative, incremental]
  | succ k ih =>
    have hs : driftSum d (k + 1) = driftSum d k + d (k + 1) :=
      Finset.sum_range_succ d (k + 1)
    rw [cumulative, incremental, hs, Finset.sum_range_succ, ← ih]
    abel

/-- At a fixed index earlier contributions may cancel. -/
theorem cumulative_eq_rebuild_iff (b : E) (d : ℕ → E) (k : ℕ) :
    cumulative b d k = rebuild b d k ↔ (∑ i ∈ Finset.range k, driftSum d i) = 0 := by
  rw [← cumulative_sub_incremental, incremental_eq_rebuild, sub_eq_zero]

/-- Agreement at every update excludes even a nonzero initial padding. -/
theorem cumulative_eq_incremental_iff (b : E) (d : ℕ → E) :
    (∀ k, cumulative b d k = incremental b d k) ↔ ∀ k, d k = 0 := by
  constructor
  · intro h
    have hp (k : ℕ) : driftSum d k = 0 := by
      have hs := h (k + 1)
      have split : driftSum d (k + 1) = driftSum d k + d (k + 1) :=
        Finset.sum_range_succ d (k + 1)
      rw [cumulative, incremental, h k, add_right_inj, split, add_eq_right] at hs
      exact hs
    rintro (_ | k)
    · simpa [driftSum] using hp 0
    · have hs := hp (k + 1)
      rw [show driftSum d (k + 1) = driftSum d k + d (k + 1) from
        Finset.sum_range_succ d (k + 1), hp k, zero_add] at hs
      exact hs
  · intro h k
    rw [← sub_eq_zero, cumulative_sub_incremental]
    simp [driftSum, h]

variable [NormedSpace ℝ E] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {A B : ControlAffineSystem E U} {x y : E} {b : E} {d : ℕ → E} {k : ℕ}

/-- Bind the repeated-prefix recurrence to the old and new model values. -/
theorem cumulative_reset (ha : A.f y = cumulative b d k)
    (hb : B.f x = cumulative b d (k + 1)) :
    IsModelReset A B x y x (driftSum d (k + 1)) :=
  ⟨rfl, by rw [ha, hb, cumulative]⟩

/-- Recomputing from the baseline implements a single-innovation reset. -/
theorem rebuild_reset (ha : A.f y = rebuild b d k) (hb : B.f x = rebuild b d (k + 1)) :
    IsModelReset A B x y x (d (k + 1)) :=
  ⟨rfl, by rw [ha, hb, rebuild_succ]⟩

/-- The recursive implementation has the same local reset certificate. -/
theorem incremental_reset (ha : A.f y = incremental b d k)
    (hb : B.f x = incremental b d (k + 1)) :
    IsModelReset A B x y x (d (k + 1)) :=
  ⟨rfl, by rw [ha, hb, incremental]⟩

end DriftHistory

namespace IsModelReset

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {A B : ControlAffineSystem E U} {x y z : E} {F : E → U → E} {u : U}

/-- For the full sum, strict restart is exactly a bound on the mismatch
less all samples preceding the current innovation. -/
theorem strict_sum_iff {d : ℕ → E} {k : ℕ}
    (h : IsModelReset A B x y z (driftSum d k)) (hd : d k = F x u - field A y u)
    (v : U) (c : ι → E →L[ℝ] ℝ) (ν : ι → ℝ) :
    (∀ i, |c i (F x v - field B z v)| < ν i) ↔
    ∀ i, |c i (resetMismatch F A B x y u v - ∑ j ∈ Finset.range k, d j)| < ν i := by
  rw [h.residual_sum F u v hd]

/-- A single exact innovation removes the old error but leaves any change
caused by the new command and gain values. -/
theorem innovation_residual (h : IsModelReset A B x y z (F x u - field A y u)) (v : U) :
    F x v - field B z v = resetMismatch F A B x y u v := by
  rw [h.residual, sub_self, zero_add]

/-- With a retained command, matching its gain contributions suffices. -/
theorem innovation_zero (h : IsModelReset A B x y z (F x u - field A y u))
    (hg : B.g x u = A.g y u) : F x u - field B z u = 0 := by
  rw [h.innovation_residual, resetMismatch, hg, sub_self, sub_self, sub_zero]

/-- Strict restart for either corrected update under a pointwise mismatch bound. -/
theorem innovation_strict (h : IsModelReset A B x y z (F x u - field A y u))
    (v : U) (c : ι → E →L[ℝ] ℝ) (ν : ι → ℝ)
    (hm : ∀ i, |c i (resetMismatch F A B x y u v)| < ν i) :
    ∀ i, |c i (F x v - field B z v)| < ν i := by
  rw [h.innovation_residual]
  exact hm

end IsModelReset

end SafeAutonomyCBF.EventDriven
