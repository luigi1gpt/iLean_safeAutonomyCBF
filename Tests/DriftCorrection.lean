module

import all Tests.DriftClock
import all Tests.DriftOptimum
import ILeanSafeAutonomyCBF.EventDriven.DriftHistory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two corrected drift histories on their own physical clock

Sample zero is padding. At each positive index the measured difference
comes from the preceding model's velocity at its own first contact.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.DriftHistory DriftPlant DriftClock DriftOptimum

namespace DriftCorrection

noncomputable section

def clock : ℕ → ℝ
  | 0 => 0
  | k + 1 => clock k + delay (clock k)

def sample : ℕ → E
  | 0 => 0
  | k + 1 => errorRate plant (model (clock k)) (x (clock (k + 1)))
      (y (clock k) (clock k) (clock (k + 1))) 1

theorem nonneg (k : ℕ) : 0 ≤ clock k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [clock]; exact add_nonneg ih (delay_pos ih).le

theorem contact (k : ℕ) :
    FirstAfter (mon (clock k) (clock k)).Hit (clock k) (clock (k + 1)) := by
  rw [clock]
  exact corrected (nonneg k)

theorem innovation (k : ℕ) : sample (k + 1) = vec (clock (k + 1) - clock k) 0 := by
  rw [sample, rate_eq]

theorem by_increment (k : ℕ) : incremental 0 sample k = vec (clock k) 0 := by
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp [clock, incremental]
  | succ k ih =>
    rw [incremental, ih, innovation]
    ext i
    fin_cases i <;> simp

theorem by_rebuild (k : ℕ) : rebuild 0 sample k = vec (clock k) 0 := by
  rw [← incremental_eq_rebuild, by_increment]

/-- Both realizations prescribe the drift of the next model at its
synchronized initial state, using the actual pre-contact model state. -/
def Resets (k : ℕ) : Prop :=
  IsModelReset (model (clock k)) (model (clock (k + 1))) (x (clock (k + 1)))
    (y (clock k) (clock k) (clock (k + 1))) (x (clock (k + 1))) (sample (k + 1))

theorem incremental_step (k : ℕ) : Resets k := by
  exact incremental_reset (by_increment k).symm (by_increment (k + 1)).symm

theorem rebuild_step (k : ℕ) : Resets k := by
  exact rebuild_reset (by_rebuild k).symm (by_rebuild (k + 1)).symm

theorem zero_rate {k : ℕ} (h : Resets k) :
    errorRate plant (model (clock (k + 1))) (x (clock (k + 1)))
      (y (clock (k + 1)) (clock (k + 1)) (clock (k + 1))) 1 = 0 := by
  rw [sync]
  unfold Resets at h
  rw [sample, errorRate] at h
  exact h.innovation_zero (by rw [gain, gain])

/-- Each corrected decision holds the unique optimal physical command.
The bound used by this program is valid even beyond the exactness range. -/
theorem decision (k : ℕ) :
    (Q (clock k) (clock k)).point.IsOptimal (fun _ ↦ 1, slack (clock k) (clock k)) ∧
    ∀ z, (Q (clock k) (clock k)).point.IsOptimal z →
      command (Q (clock k) (clock k)).dir z.1 = 1 :=
  ⟨optimal (nonneg k) (nonneg k), fun _ ↦ command_eq_one (nonneg k) (nonneg k)⟩

/-- Indices refer to actual contacts, rather than the uncorrected times 1, 2, 4. -/
theorem both (k : ℕ) :
    incremental 0 sample k = vec (clock k) 0 ∧ rebuild 0 sample k = vec (clock k) 0 ∧
    sample (k + 1) = vec (clock (k + 1) - clock k) 0 ∧
    (Q (clock k) (clock k)).point.IsOptimal (fun _ ↦ 1, slack (clock k) (clock k)) ∧
    (∀ z, (Q (clock k) (clock k)).point.IsOptimal z →
      command (Q (clock k) (clock k)).dir z.1 = 1) ∧
    IsJointRunOn plant (model (clock k)) (fun _ ↦ 1) x (y (clock k) (clock k))
      (Icc (clock k) (clock (k + 1))) ∧
    (mon (clock k) (clock k)).Inside (clock k) ∧
    FirstAfter (mon (clock k) (clock k)).Hit (clock k) (clock (k + 1)) ∧
    Resets k ∧
    y (clock (k + 1)) (clock (k + 1)) (clock (k + 1)) = x (clock (k + 1)) ∧
    errorRate plant (model (clock (k + 1))) (x (clock (k + 1)))
      (y (clock (k + 1)) (clock (k + 1)) (clock (k + 1))) 1 = 0 ∧
    (mon (clock (k + 1)) (clock (k + 1))).Inside (clock (k + 1)) :=
  ⟨by_increment k, by_rebuild k, innovation k, (decision k).1, (decision k).2,
    run _ _ _, restart _, contact k, incremental_step k, sync _ _,
    zero_rate (rebuild_step k), restart _⟩

theorem unit_prefix {k : ℕ} (hk : k ≤ 10) : clock k = k := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    have h : (k : ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
    have he : clock k = k := ih (by omega)
    have ht := (contact k).unique (unit (s := clock k) ⟨nonneg k, he.le.trans h⟩)
    rw [ht, he, Nat.cast_succ]

/-- The reduced delay after ten is realized by the corrected sequence. -/
theorem displacement_first :
    clock 10 = 10 ∧ clock 11 = 10 + 10 / 11 ∧ sample 11 = vec (10 / 11) 0 := by
  have h : clock 10 = 10 := by simpa using unit_prefix (k := 10) le_rfl
  have ht : clock 11 = 10 + 10 / 11 := by
    have hh := contact 10
    rw [h] at hh
    exact hh.unique early.1
  refine ⟨h, ht, ?_⟩
  rw [show (11 : ℕ) = 10 + 1 by rfl, innovation, h, show clock (10 + 1) = _ from ht,
    add_sub_cancel_left]

end

end DriftCorrection
