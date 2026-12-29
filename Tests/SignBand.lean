module

import ILeanSafeAutonomyCBF.EventDriven.SignBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A physical column t − 1, with a unit band. Test both modes, competing
updates, tight signed bounds, silence and a degenerate threshold. -/

open Set SafeAutonomyCBF.EventDriven

namespace SignBandTests

noncomputable section

def c (t : ℝ) := t - 1
def guard (a : ℝ) := SignBand.signal 1 c a

theorem cont {T : Set ℝ} : ContinuousOn c T :=
  (continuous_id.sub continuous_const).continuousOn

theorem armed : FirstAfter (SignEvent.Changed (guard 0) 0) 0 1 := by
  apply (SignBand.first_zero zero_lt_one (by norm_num [c]) cont).mpr
  exact ⟨zero_lt_one, sub_self _, fun _ ht ↦ (sub_neg.mpr ht.2).ne⟩

theorem gap : |c 1| < 1 := by norm_num [c]

theorem edge : FirstAfter (SignEvent.Changed (guard 1) 1) 1 2 := by
  apply (SignBand.first_edge gap cont).mpr
  refine ⟨one_lt_two, by norm_num [c], ?_⟩
  intro t ht
  exact ne_of_lt (abs_lt.mpr (by constructor <;> unfold c <;> linarith [ht.1, ht.2]))

/-- Rearming at either endpoint is possible with a new trace. A jump to
zero starts another protected hold. -/
theorem rearm :
    guard 2 = c ∧ SignBand.signal 1 (fun t ↦ -c t) 2 = (fun t ↦ -c t) ∧
      SignBand.signal 1 (fun _ ↦ 0) 2 2 = 1 := by
  exact ⟨SignBand.restart gap cont edge rfl, SignBand.restart gap cont edge (abs_neg _),
    by norm_num [SignBand.signal]⟩

theorem silent : ∀ t ∈ Ici (2 : ℝ), ¬ SignEvent.Changed (guard 2) 2 t := by
  intro t ht
  rw [rearm.1]
  have pos : 0 < c t := sub_pos.mpr (one_lt_two.trans_le ht)
  simp [SignEvent.Changed, Real.sign_of_pos pos, Real.sign_of_pos (show 0 < c 2 by norm_num [c])]

/-- The lower bound is attained at the closed endpoint for u = −1. -/
theorem tight :
    (∀ t ∈ Icc (1 : ℝ) 2, ∀ u : ℝ, -|u| ≤ c t * u) ∧ c 2 * (-1) = -|(-1 : ℝ)| := by
  refine ⟨fun _ ht u ↦ ?_, by norm_num [c]⟩
  simpa only [one_mul] using SignBand.cost gap cont edge.2.2 ht u

theorem speed {a t : ℝ} (ha : a ≤ t) : |c t - c a| ≤ 1 * (t - a) := by
  rw [c, c, sub_sub_sub_cancel_right, one_mul, abs_of_nonneg (sub_nonneg.mpr ha)]

theorem full_margin : ColumnDwell (fun _ : Unit ↦ guard 1) 1 2 1 1 :=
  SignBand.columnDwell (c := fun _ ↦ c) (fun _ ↦ cont) le_rfl
    (fun _ _ ↦ by norm_num [c]) (fun _ _ ht ↦ speed ht.1)

theorem dwell : (1 : ℝ) / 1 ≤ 2 - 1 := by
  apply full_margin.dwell_le zero_lt_one zero_lt_one
  exact ⟨edge.1, ⟨(), edge.2.1⟩, fun t ht ⟨_, h⟩ ↦ edge.2.2 t ht h⟩

/-- A competing update half way to the edge leaves only half a unit
of margin for the next hold, despite the unchanged physical trace. -/
theorem interrupted :
    ColumnDwell (fun _ : Unit ↦ guard (3 / 2)) (3 / 2) 2 (1 / 2) 1 ∧
    ¬ ColumnDwell (fun _ : Unit ↦ guard (3 / 2)) (3 / 2) 2 1 1 ∧
    FirstAfter (SignEvent.Changed (guard (3 / 2)) (3 / 2)) (3 / 2) 2 := by
  refine ⟨SignBand.columnDwell (c := fun _ ↦ c) (η := 1) (fun _ ↦ cont)
    (by norm_num) (fun _ _ ↦ by norm_num [c]) (fun _ _ ht ↦ speed ht.1), ?_, ?_⟩
  · intro bad
    have h := bad.margin ()
    norm_num [guard, SignBand.signal, c] at h
  · apply (SignBand.first_edge (c := c) (η := 1) (by norm_num [c]) cont).mpr
    refine ⟨by norm_num, by norm_num [c], ?_⟩
    intro t ht
    exact ((SignBand.first_edge gap cont).mp edge).2.2 t ⟨by linarith [ht.1], ht.2⟩

theorem zero_trace (t : ℝ) :
    ¬ SignEvent.Changed (SignBand.signal 1 (fun _ ↦ 0) 1) 1 t := by
  rw [SignBand.changed_iff (by norm_num)]
  norm_num

/-- Returning to a zero threshold restores the ill-posed rule. -/
theorem no_band : ¬ HasNextOrNone (SignEvent.Changed (SignBand.signal 0 c 1) 1) 1 := by
  have now (t : ℝ) (ht : 1 < t) : SignEvent.Changed (SignBand.signal 0 c 1) 1 t := by
    simp [SignEvent.Changed, SignBand.signal, c, Real.sign_of_pos (sub_pos.mpr ht)]
  rintro (⟨b, hb⟩ | none)
  · obtain ⟨s, hs, hsb⟩ := exists_between hb.1
    exact hb.2.2 s ⟨hs, hsb⟩ (now s hs)
  · exact none 2 one_lt_two (now 2 one_lt_two)

end

end SignBandTests
