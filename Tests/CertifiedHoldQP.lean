module

import ILeanSafeAutonomyCBF.Feasibility.CertifiedHold
import all Tests.FeasibilityStep
import all Tests.Counterexamples.HighOrderPlant
import all Tests.Counterexamples.HighOrderCandidate
import all Tests.HighOrderControl
import all Tests.HighOrderFeasibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Specified holds as witnesses for both QP successor theorems

First certify the chosen signals on their actual time intervals. Only the
calls to the endpoint interfaces erase the control and trajectory data.
-/

open Set SafeAutonomyCBF

noncomputable section

namespace CertifiedHoldQP.First

open FeasibilityStepTests

/-- One second of the bounded integrator under u = −x/2. -/
theorem held {x : ℝ} (hx : x ∈ X) (hf : (D.pointwise x).IsFeasible) :
    P.sys.IsCertifiedHoldOn B id X 0 1 (-x / 2) (fun t ↦ x + t * (-x / 2)) := by
  have h₀ := (feasible hx).mp hf
  change x ≤ 1 at hx
  refine ⟨one_pos, InputBox.mem_scalar.mpr ?_, segment _ _ _, ?_, ?_⟩
  · constructor <;> linarith
  · intro t ht
    change x + t * (-x / 2) ≤ 1
    linarith [mul_nonneg ht.1 h₀]
  · intro t ht
    rw [row]
    linarith [mul_le_mul_of_nonneg_right ht.2 h₀]

/-- The nonnegative level and the domain bound cover the entire segment. -/
theorem intersample {x : ℝ} (hx : x ∈ X) (hf : (D.pointwise x).IsFeasible) :
    ∀ t ∈ Icc (0 : ℝ) 1, x + t * (-x / 2) ∈ Icc (0 : ℝ) 1 := by
  have h := (held hx hf).along (by rw [level]; exact contDiff_id)
    (fun _ hr ↦ hr.le) (by simpa [level] using (feasible hx).mp hf)
  intro t ht
  exact ⟨by simpa [level] using (h t ht).2, (h t ht).1⟩

/-- FEAS-020 with the very segment checked above. -/
theorem progress :
    IsFeasibilityConstraintOn X (fun x ↦ (D.pointwise x).IsFeasible) half B := by
  refine OCP.CBFData.isFeasibilityConstraintOn_of_holds (D := D) (αf := id) corner
    (show ContDiff ℝ 1 B by rw [level]; exact contDiff_id) (fun _ h ↦ h.le)
    (fun x _ _ ↦ ⟨x / 2, rfl⟩) ?_
  intro x hx hf z hz
  have h := (held hx hf).forget
  rw [zero_mul, add_zero, one_mul, show x + -x / 2 = z by rw [show z = x / 2 from hz]; ring] at h
  exact h

end CertifiedHoldQP.First

namespace CertifiedHoldQP.High

open HighOrderPlant HighOrderCandidate HighOrderControlTests HighOrderFeasibilityTests

def track : Set State := extreme '' Ici 0

def step (z w : State) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ z = extreme a ∧ w = extreme (a + 1)

/-- Each unit segment uses the same absolute clock as the order-two plant. -/
theorem held {a : ℝ} (ha : 0 ≤ a) :
    S.IsCertifiedHoldOn (S.highFeasibilityBarrier b α 1 (-1)) αf track
      a (a + 1) (-1) extreme := by
  refine ⟨lt_add_one _, corner.1, ?_, ?_, ?_⟩
  · exact (extreme_solution (T := a + 1)).mono (Icc_subset_Icc ha le_rfl)
  · intro t ht
    exact ⟨t, ha.trans ht.1, rfl⟩
  · intro t ht
    rw [level]
    exact (extreme_rows (T := a + 1) t ⟨ha.trans ht.1, ht.2⟩).2.2.2

/-- FEAS-051 applies on the moving orbit, including starts after time zero. -/
theorem progress : IsFeasibilityConstraintOn track
    (fun z ↦ ((data initial).highPointwise α 1 rows z).IsFeasible)
    step (S.highFeasibilityBarrier b α 1 (-1)) := by
  refine OCP.CBFData.highPointwise_successor_of_holds (D := data initial)
    ⟨corner.1, fun z _ ↦ highCorner.2 z (mem_univ _)⟩ smooth sign (compatible track) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _
    exact ⟨extreme (a + 1), a, ha, rfl, rfl⟩
  · rintro _ _ _ _ ⟨a, ha, rfl, rfl⟩
    exact (held ha).forget

/-- Reuse the specified segment's terminal facts for the next step. -/
theorem samples (n : ℕ) :
    extreme n ∈ track ∧ ((data initial).highPointwise α 1 rows (extreme n)).IsFeasible ∧
      0 ≤ S.highFeasibilityBarrier b α 1 (-1) (extreme n) := by
  refine progress.along (y := fun i ↦ extreme i) ?_ ?_ ?_ ?_ ?_ n
  · rintro _ _ _ hb _ ⟨a, ha, rfl, rfl⟩
    exact (held ha).endpoint smooth sign hb
  · intro i
    exact ⟨i, Nat.cast_nonneg i, rfl, by rw [Nat.cast_add, Nat.cast_one]⟩
  · exact ⟨0, le_rfl, by rw [Nat.cast_zero]⟩
  · rw [Nat.cast_zero, extreme_start]
    exact ⟨_, optimum.2.1.pointwise (left_mem_Icc.mpr (problem initial).T_pos.le)⟩
  · rw [Nat.cast_zero, extreme_start]
    exact initialB

end CertifiedHoldQP.High

end
