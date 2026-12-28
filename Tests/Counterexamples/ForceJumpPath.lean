module

import all Tests.Counterexamples.ForceJumpQP
import Examples.ACCGapTrace
import ILeanSafeAutonomyCBF.EventDriven.Trigger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 156, the first optimal hold and the force switch

Physical and nominal drags differ, but agree at speed one. On [0,2]
the two disturbance terms in the physical acceleration cancel for the
first command. At time two the old-command innovations are zero, even
including the sample at time zero in (7.37).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap Examples.UnknownACC

namespace Counterexamples.ForceJump

noncomputable section

def T := Icc (0 : ℝ) 2

def path (t : ℝ) : ℝ × ℝ := (1, 1 + b₀ + t)

def H : Hold where
  A := car
  B := estimate
  mass := rfl
  lead := rfl
  h₁ := 0
  h₂ := 0
  u := 3
  s₁ t := 3 * t / 40
  s₂ _ := 0
  s₃ t := 1 - t / 40
  ds₂ _ := 0
  x := path
  y := path

theorem amplitudes (t : ℝ) (ht : t ∈ T) :
    H.s₁ t ∈ Icc (-1/5) (1/5) ∧ H.s₂ t ∈ Icc (-2) 2 ∧ H.s₃ t ∈ Icc (9/10) 1 := by
  obtain ⟨h₁, h₂⟩ := ht
  norm_num [H]
  constructor <;> constructor <;> linarith

theorem real_field (t : ℝ) :
    plant H.A (H.s₁ t) (H.s₂ t) (H.s₃ t) (H.x t) H.u = (0, 1) := by
  norm_num [plant, H, car, path, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
  ring

theorem model_field (t : ℝ) :
    adaptive H.B H.h₁ H.h₂ (H.y t) H.u = (0, 1) := by
  norm_num [adaptive, H, estimate, nominal, car, path,
    Examples.ACCResistance.Model.resistance, Real.sign_of_pos]

theorem run : H.Solves T := by
  have hd (t : ℝ) : HasDerivWithinAt path (0, 1) T t :=
    ((hasDerivAt_const t (1 : ℝ)).prodMk
      ((hasDerivAt_id' t).const_add (1 + b₀))).hasDerivWithinAt
  constructor
  · intro t _
    change HasDerivWithinAt H.x (plant H.A (H.s₁ t) (H.s₂ t) (H.s₃ t) (H.x t) H.u) T t
    rw [real_field]
    exact hd t
  · intro t _
    change HasDerivWithinAt H.y (adaptive H.B H.h₁ H.h₂ (H.y t) H.u) T t
    rw [model_field]
    exact hd t
  · exact fun t _ ↦ hasDerivWithinAt_const t _ 0

theorem reading (t : ℝ) : H.reading t = ⟨1, b₀ + t, 0, 0, 0⟩ := by
  rw [Hold.reading, real_field, model_field]
  norm_num [Hold.q, Examples.ACC.gap, H, car, path, estimate, nominal]
  ring

theorem center (t : ℝ) : H.x t = H.y t ∧ (H.reading t).gap = b₀ + t ∧
    H.q t = 1 ∧ (Q (b₀ + t)).B.v = (H.x t).1 ∧ (Q (b₀ + t)).B.z = (H.reading t).gap := by
  rw [reading]
  norm_num [Reading.gap, H, path, Hold.q, car, Q, B]

def guard : Guard (B b₀) H.reading T where
  samples := {0}
  δ := 2
  measured t := (B b₀).signal (H.reading t)
  noise _ := 0
  L i := match i with
    | .distance => 1
    | _ => 0
  growth i := by cases i <;> norm_num
  cover t ht := ⟨0, rfl, by norm_num [T], ht.1, by simpa using ht.2⟩
  sensor _ _ _ _ := by simp
  change s _ _ t _ hst _ i := by
    rw [reading, reading]
    cases i <;> simp [Box.signal, B, abs_of_nonneg (sub_nonneg.mpr hst)]
  buffer s hs _ i := by
    obtain rfl : s = 0 := hs
    rw [reading]
    cases i <;> norm_num [Box.signal, Box.radius, B]

def hit (b t : ℝ) : Prop :=
  ∃ i : Channel, |(B b).signal (H.reading t) i| = (B b).radius i

theorem first : FirstAfter (hit b₀) 0 2 := by
  refine ⟨by norm_num, ⟨.distance, ?_⟩, ?_⟩
  · rw [reading]
    norm_num [Box.signal, Box.radius, B]
  · rintro t ht ⟨i, hi⟩
    rw [reading] at hi
    cases i <;> norm_num [Box.signal, Box.radius, B, abs_of_pos ht.1] at hi
    exact ht.2.ne hi

theorem safe : ∀ t ∈ T, 0 ≤ (H.reading t).gap ∧
    0 ≤ A.rate (H.reading t) + (H.reading t).gap := by
  refine Decision.safe_hold (Q := Q b₀) guard run.follows ?_ ?_ ?_
  · change (3 : ℝ) ∈ (Q b₀).qp.hard
    rw [hard₀]
    norm_num
  · rw [reading]
    norm_num [Reading.gap, b₀]
  · rw [reading]
    norm_num [Q, A, Gap.Model.rate, Reading.gap, car, b₀]

/-- The old force at the initial sample is zero. The next innovation
uses the just-completed hold up to and including the contact. -/
def innovation (n : ℕ) : ℝ × ℝ :=
  if n = 0 then (H.resetData 0).sample 1 0 0 else
    if n = 1 then (H.resetData 2).sample 1 0 3 else 0

theorem old_zero : innovation 0 = 0 ∧ innovation 1 = 0 := by
  constructor
  · apply Prod.ext <;> norm_num [innovation, H, Hold.resetData, GapReset.Data.sample, path,
      car, estimate, nominal, Examples.ACCResistance.Model.resistance, Real.sign_of_pos]
  · have hs := H.sample 2
    rw [reading] at hs
    exact hs

def offsets₀ := GapReset.update 0 (driftSum innovation 0)
def offsets₂ := GapReset.update offsets₀ (driftSum innovation 1)

theorem updated : offsets₀ = 0 ∧ offsets₂ = 0 := by
  simp [offsets₀, offsets₂, driftSum, Finset.sum_range_succ, old_zero.1, old_zero.2,
    GapReset.update]

theorem starts : (H.resetData 0).sample 1 offsets₀ 3 = 0 ∧
    GapReset.Inside ((H.resetData 0).sample 1 offsets₀ 3) (1/20) (1/20) := by
  have hs := H.sample 0
  rw [reading] at hs
  rw [updated.1]
  change (H.resetData 0).sample (H.y 0).1 (H.h₁, H.h₂) H.u = 0 ∧ _
  refine ⟨hs, ?_⟩
  change GapReset.Inside ((H.resetData 0).sample (H.y 0).1 (H.h₁, H.h₂) H.u) _ _
  rw [hs]
  norm_num [GapReset.Inside]

def after (w : ℝ) := (H.resetData 2).sample 1 offsets₂ w

theorem switched (w : ℝ) : after w = (0, (w - 3) / 20) := by
  have h : innovation 1 = (H.resetData 2).sample 1 offsets₀ 3 := by
    rw [updated.1]
    rfl
  change (H.resetData 2).sample (H.resetData 2).v
    (GapReset.update offsets₀ (driftSum innovation 1)) w = _
  rw [GapReset.Data.cumulative _ h, Finset.sum_range_one, old_zero.1, sub_zero]
  apply Prod.ext <;> norm_num [H, Hold.resetData, GapReset.Data.mismatch, path, car]
  ring

theorem restart_iff (w : ℝ) :
    GapReset.Inside (after w) (1/20) (1/20) ↔ 2 < w ∧ w < 4 := by
  rw [switched, GapReset.Inside]
  norm_num [abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem failure : after 5 = (0, 1/10) ∧ (B (b₀ + 2)).μ < |(after 5).2| := by
  rw [switched]
  norm_num [B]

theorem retained : GapReset.Inside (after 3) (1/20) (1/20) :=
  (restart_iff _).mpr (by norm_num)

theorem limited : GapReset.Inside (after (7/2)) (1/20) (1/20) :=
  (restart_iff _).mpr (by norm_num)

/-- The first contact follows the actual optimal hold. The two endpoint
innovations are measured before applying the corresponding new forces. -/
structure PathEvidence : Prop where
  disturbances : ∀ t ∈ T,
    H.s₁ t ∈ Icc (-1/5) (1/5) ∧ H.s₂ t ∈ Icc (-2) 2 ∧ H.s₃ t ∈ Icc (9/10) 1
  equations : H.Solves T
  observed : ∀ t ∈ T, H.x t = H.y t ∧ H.reading t = ⟨1, b₀ + t, 0, 0, 0⟩ ∧
    (H.reading t).gap = b₀ + t ∧ H.q t = 1 ∧
    (Q (b₀ + t)).B.v = (H.x t).1 ∧ (Q (b₀ + t)).B.z = (H.reading t).gap
  monitoring : Nonempty (Guard (B b₀) H.reading T)
  contact : FirstAfter (hit b₀) 0 2
  safety : ∀ t ∈ T, 0 ≤ (H.reading t).gap ∧ 0 ≤ A.rate (H.reading t) + (H.reading t).gap
  old : innovation 0 = 0 ∧ innovation 1 = 0
  new : offsets₀ = 0 ∧ offsets₂ = 0
  initial : (H.resetData 0).sample 1 offsets₀ 3 = 0 ∧
    GapReset.Inside ((H.resetData 0).sample 1 offsets₀ 3) (1/20) (1/20)
  jump : ∀ w, after w = (0, (w - 3) / 20)
  strict : ∀ w, GapReset.Inside (after w) (1/20) (1/20) ↔ 2 < w ∧ w < 4
  failed : after 5 = (0, 1/10) ∧ (B (b₀ + 2)).μ < |(after 5).2|
  alternatives : GapReset.Inside (after 3) (1/20) (1/20) ∧
    GapReset.Inside (after (7/2)) (1/20) (1/20)

theorem pathEvidence : PathEvidence :=
  ⟨amplitudes, run, fun t _ ↦ ⟨(center t).1, reading t, (center t).2⟩, ⟨guard⟩, first,
    safe, old_zero, updated, starts, switched, restart_iff, failure, retained, limited⟩

end

end Counterexamples.ForceJump
