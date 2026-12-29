module

import all Tests.SignPlant
import ILeanSafeAutonomyCBF.EventDriven.Seven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 164. Restart after the first genuine sign event

Both columns are separated from zero at time zero. The first column
reaches zero at time one, before either agent hits a box face. After
synchronization at that very instant, departure from zero is immediate.
The literal next-event rule has no least positive-delay occurrence,
even though the trajectory is safe and the input row stays nonzero.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.RestartSign

noncomputable section

def events (a : ℝ) := seven (ego a) (fun _ : Unit ↦ neighbor a) col a

theorem continuous_column (i : Bool) : Continuous (col i) := by
  cases i
  · rw [funext fun t ↦ (columns t).1]
    exact continuous_id.sub continuous_const
  · rw [funext fun t ↦ (columns t).2]
    exact continuous_const

theorem initial_dwell : ColumnDwell col 0 1 1 1 := by
  refine ⟨fun i ↦ (continuous_column i).continuousOn, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [(columns 0).1, (columns 0).2]
  · rintro (_ | _) t ht
    · rw [(columns t).1, (columns 0).1, abs_le]
      constructor <;> linarith [ht.1]
    · simpa [(columns t).2, (columns 0).2] using ht.1

theorem at_zero : col false 1 = 0 := by rw [(columns 1).1, sub_self]

theorem first_zero : FirstAfter (SignEvent.Zero (col false)) 0 1 := by
  refine ⟨zero_lt_one, at_zero, ?_⟩
  intro t ht he
  exact (sub_neg.mpr ht.2).ne ((columns t).1.symm.trans he)

theorem first_switch : FirstAfter (switches col 0) 0 1 := by
  have h := (SignEvent.first_iff_zero (initial_dwell.continuous false)
    (abs_pos.mp (zero_lt_one.trans_le (initial_dwell.margin false)))).mpr first_zero
  refine ⟨h.1, ⟨false, h.2.1⟩, ?_⟩
  rintro t ht ⟨(_ | _), hc⟩
  · exact h.2.2 t ht hc
  · exact hc (by rw [(columns t).2, (columns 0).2])

theorem quiet (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (ego 0).Inside t ∧ (neighbor 0).Inside t :=
  inside ⟨ht.1, by linarith [ht.2]⟩

theorem first_seven : FirstAfter (events 0) 0 1 := by
  refine ⟨zero_lt_one, .inr (.inr first_switch.2.1), ?_⟩
  intro t ht
  obtain ⟨he, hn⟩ := quiet t ⟨ht.1.le, ht.2.le⟩
  rintro (⟨_, h⟩ | h | h)
  · exact hn.not_hit h
  · exact he.not_hit h
  · exact first_switch.2.2 t ht h

theorem immediate (t : ℝ) (ht : 1 < t) : SignEvent.Changed (col false) 1 t := by
  unfold SignEvent.Changed
  rw [(columns t).1, at_zero, Real.sign_of_pos (sub_pos.mpr ht), Real.sign_zero]
  exact one_ne_zero

theorem renewed (t : ℝ) (ht : 1 < t) : events 1 t :=
  .inr (.inr ⟨false, immediate t ht⟩)

theorem no_least : ¬ ∃ s, IsLeast {t ∈ Ioi (1 : ℝ) | events 1 t} s := by
  rintro ⟨s, hs, hmin⟩
  obtain ⟨t, ht, hts⟩ := exists_between (show 1 < s from hs.1)
  exact hts.not_ge (hmin ⟨ht, renewed t ht⟩)

theorem no_next : ¬ HasNextOrNone (events 1) 1 := by
  rintro (⟨s, hs⟩ | hn)
  · obtain ⟨t, ht, hts⟩ := exists_between hs.1
    exact hs.2.2 t ⟨ht, hts⟩ (renewed t ht)
  · exact hn 2 (by norm_num) (renewed 2 (by norm_num))

theorem no_margin (b η L : ℝ) (hη : 0 < η) : ¬ ColumnDwell col 1 b η L := by
  intro h
  have hm := h.margin false
  rw [at_zero, abs_zero] at hm
  exact hη.not_ge hm

theorem counterexample164 :
    (∀ z u, field A z u = ((1 + u.1, u.2), 0)) ∧
    IsJointRunOn (field A) A (fun _ ↦ 0) p p univ ∧
    HasInputDegreeOn (field A) g univ 1 ∧
    (∀ t, 0 < g (p t) ∧ 0 < fderiv ℝ g (p t) (field A (p t) 0) + g (p t)) ∧
    (∀ t, col false t = t - 1 ∧ col true t = 1) ∧
    (∀ j, Continuous (col j)) ∧ ColumnDwell col 0 1 1 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (ego 0).Inside t ∧ (neighbor 0).Inside t) ∧
    FirstAfter (SignEvent.Zero (col false)) 0 1 ∧
    FirstAfter (switches col 0) 0 1 ∧ FirstAfter (events 0) 0 1 ∧
    IsModelReset A A (p 1) (p 1) (p 1) 0 ∧
    (ego 1).Inside 1 ∧ (neighbor 1).Inside 1 ∧ col false 1 = 0 ∧
    (∀ t > 1, SignEvent.Changed (col false) 1 t) ∧
    (∀ t > 1, events 1 t) ∧ (¬ ∃ s, IsLeast {t ∈ Ioi (1 : ℝ) | events 1 t} s) ∧
    ¬ HasNextOrNone (events 1) 1 ∧
    (∀ b η L : ℝ, 0 < η → ¬ ColumnDwell col 1 b η L) := by
  obtain ⟨he, hn⟩ := inside (a := 1) (t := 1) (by norm_num)
  exact ⟨dynamics, run, degree, fun t ↦ (safe t).2, columns, continuous_column, initial_dwell,
    quiet, first_zero, first_switch, first_seven, reset 1, he, hn, at_zero, immediate,
    renewed, no_least, no_next, no_margin⟩

end

end Counterexamples.RestartSign
