module

import ILeanSafeAutonomyCBF
import IntegralDemo.Model
import all IntegralDemo.ParameterSearch
import all IntegralDemo.Horizon
import all IntegralDemo.ReplayChoice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both reliable one-step cases through the public API

The integrator has a successful sixty-call witness at the boundary.
Adding a constant drift and shortening the sampling period gives a
physically viable interval on which even the first QP fails everywhere.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning
open IntegralDemo.ParameterSearch

namespace IntegralDemo.RegularDepth

noncomputable section

def full : Online ℝ ℝ ℝ Unit := { O with steps := 60 }

/-- Changing the stored horizon leaves this single row and the actual
decisions unchanged. Rebuild the prefix for the updated model. -/
private theorem lift_record {x : ℝ} (h : O.feedbackLabel 1 60 none x 1 60) :
    (full.isolated ()).HasQPPath 1 full.steps x := by
  obtain ⟨r, k, hk, hr, hv⟩ := Online.feedbackLabel_none_iff.mp ⟨60, h⟩
  exact ⟨r, k, hk, ⟨hr.start, hr.optimal, hr.ode⟩, hv⟩

private theorem passed {x : ℝ} (hx : 0 ≤ x) :
    (full.isolated ()).HasQPPath 1 full.steps x := by
  have hw : O.Window 1 none x ⟨fun _ ↦ x, fun _ ↦ (0, 0)⟩ 60 := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i _
      change (O.problem 1 (O.τ.tick i, x)).IsOptimal (0, 0)
      refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
      · intro _
        change 0 ≤ totalDerivative plant.timeDrift Prod.snd (O.τ.tick i, x) +
          powerGain 1 1 x + plant.timeLieG Prod.snd (O.τ.tick i, x) 0
        rw [totalDerivative, fderiv_snd, map_zero, powerGain_of_nonneg hx, Real.rpow_one]
        change 0 ≤ (0 : ℝ) + 1 * x + 0
        simpa using hx
      · simp [O, ControlAffineSystem.clfValue, ControlAffineSystem.lieF,
          ControlAffineSystem.lieG]
      · intro z _
        change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
        simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)
    · intro _ _ t _
      change HasDerivWithinAt (fun _ ↦ x) ((0 : ℝ) + 0) _ t
      rw [zero_add]
      exact (hasDerivAt_const t _).hasDerivWithinAt
  exact lift_record (hw.label (by decide))

/-- Use the downstream boundary record as an actual full-depth witness. -/
theorem reliable : full.OneStepReliable 1 () (Ici 0) := by
  have h : full.IsRegularObstacle 1 () (Ici 0) :=
    ⟨⟨0, le_rfl⟩, show 0 < 60 by decide, fun _ hx _ hy ↦ iff_of_true (passed hx) (passed hy)⟩
  obtain ⟨⟨ℓ, q⟩, ha, _⟩ := (ReplayChoice.sixty_unique 1).1
  change O.feedbackLabel 1 60 none 0 ℓ q at ha
  obtain ⟨rfl, rfl⟩ := ReplayChoice.sixty_result (.inl ha)
  apply h.oneStepReliable_of_witness (x := 0) (mem_Ici.mpr le_rfl)
  exact lift_record ha

def drift : Online ℝ ℝ ℝ Unit :=
  { full with
    S := { plant with
      f := fun _ ↦ -2
      drift_lip := (LipschitzWith.const _).locallyLipschitz }
    τ := SampledData.Schedule.periodic 0 (1 / 120) (by norm_num) }

def D : Set ℝ := Icc (1 / 2) (3 / 4)

theorem horizon : drift.τ.tick drift.steps = 1 / 2 := by
  norm_num [drift, full, SampledData.Schedule.periodic]

/-- The same input 1 keeps the physical output nonnegative over all sixty holds. -/
theorem viable {x : ℝ} (hx : x ∈ D) :
    IsSolutionOn (drift.S.closedLoop fun _ ↦ 1) (fun t ↦ x - t) (Icc 0 (1 / 2)) ∧
    (1 : ℝ) ∈ drift.S.inputs ∧ ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ x - t := by
  refine ⟨?_, ⟨zero_le_one, le_rfl⟩, fun _ ht ↦ sub_nonneg.mpr (ht.2.trans hx.1)⟩
  intro t _
  change HasDerivWithinAt (fun s ↦ x - s) ((-2 : ℝ) + 1) _ t
  rw [show (-2 : ℝ) + 1 = -1 by norm_num]
  exact ((hasDerivAt_id' t).const_sub x).hasDerivWithinAt

theorem fails (x : ℝ) (hx : x ∈ D) : ¬ (drift.isolated ()).HasQPPath 1 1 x := by
  intro hp
  obtain ⟨u, hu, h⟩ := Online.isolated_feasible_iff.mp (Online.hasQPPath_one_iff.mp hp)
  change 0 ≤ fderiv ℝ Prod.snd (drift.τ.tick 0, x) (1, -2) + powerGain 1 1 x +
    fderiv ℝ (fun z : ℝ ↦ z) x u at h
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1
  rw [powerGain_of_nonneg hx0, Real.rpow_one, one_mul, hasFDerivAt_snd.fderiv,
    fderiv_fun_id] at h
  change 0 ≤ -2 + x + u at h
  linarith [show u ≤ 1 from hu.2, show x ≤ 3 / 4 from hx.2]

/-- The all-failure branch certifies the reduction without any positive witness. -/
theorem reliable_failure :
    drift.OneStepReliable 1 () D ∧
    ¬ ∃ x ∈ D, (drift.isolated ()).HasQPPath 1 drift.steps x := by
  have hn : 0 < drift.steps := by decide
  have hf (x : ℝ) (hx : x ∈ D) : ¬ (drift.isolated ()).HasQPPath 1 drift.steps x :=
    fun h ↦ fails x hx (h.one hn)
  have h : drift.IsRegularObstacle 1 () D :=
    ⟨⟨1 / 2, by norm_num [D]⟩, hn, fun x hx y hy ↦ iff_of_false (hf x hx) (hf y hy)⟩
  refine ⟨h.oneStepReliable_iff.mpr (.inr fails), ?_⟩
  rintro ⟨x, hx, hp⟩
  exact hf x hx hp

/-- The first infeasible decision is a recorded failure, not a missing replay. -/
theorem rejected {x : ℝ} (hx : x ∈ D) :
    ∃ r, (drift.isolated ()).QPLabel 1 drift.steps x r (-1) := by
  have blocked (i : ℕ) (r : Trial ℝ ℝ)
      (hr : (drift.isolated ()).Follows 1 none x Online.anyInput r i) :
      ¬ ((drift.isolated ()).feedbackProblem 1 none
        (drift.τ.tick i, r.x (drift.τ.tick i))).IsFeasible := by
    intro hf
    apply fails x hx
    apply Online.hasQPPath_one_iff.mpr
    rw [← hr.start]
    cases i with
    | zero => exact hf
    | succ i => exact ⟨r.z 0, (hr.optimal 0 (Nat.succ_pos i)).1⟩
  have ha : (drift.isolated ()).CanAdvance 1 drift.steps none x Online.anyInput := by
    intro i _ r hr y Q hf
    exact (blocked i r hr hf).elim
  have hu : (drift.isolated ()).UniqueReplayInputs 1 drift.steps none x Online.anyInput := by
    intro i _ r hr y z _ hz _ _ _
    exact (blocked i r hr ⟨z, hz.1⟩).elim
  exact (reliable_failure.1.negative_iff hx (by decide) ha hu).mpr fun hf ↦
    fails x hx (Online.hasQPPath_one_iff.mpr hf)

end
end IntegralDemo.RegularDepth
