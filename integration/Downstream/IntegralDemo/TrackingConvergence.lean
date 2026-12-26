module

import ILeanSafeAutonomyCBF
import all IntegralDemo.PACBFProcess
import all IntegralDemo.RACBF
import all IntegralDemo.RelaxationQP
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Tracking rows on two feasible adaptive processes

The PACBF example has a genuine auxiliary channel with constant nonzero
error. The RACBF process leaves its target with a positive slack for t > 0.
Its error has a kink at the initial state, but its square is smooth.
-/

open Set SafeAutonomyCBF

namespace IntegralDemo.TrackingConvergence

noncomputable section

namespace Parameter

open PACBF PACBFProcess

def channel : Fin (D.m - 1) := ⟨0, by decide⟩

/-- At channel zero of the order-two process the unit slack pays for
the entire residual. The error remains −1 throughout the interval. -/
theorem tracking {t : ℝ} (ht : t ∈ Icc 0 2) :
    IsLeast {δ : ℝ | ∃ v, P.AugmentedFeasible y v ∧ (v t).2.2 channel = δ} 1 := by
  refine ⟨⟨w, augmented, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have he : DifferentiableAt ℝ (fun p : ℝ ↦ p - 2) 1 := differentiableAt_id.sub_const 2
  have h : ∃ d, HasDerivWithinAt (fun _ ↦ (1 : ℝ)) d (Icc 0 2) t ∧ d + 1 ≤ (v t).2.2 channel := by
    have hr := B.tracking_of_augmented hv channel ht (he.pow 2)
    norm_num [B, y] at hr
    exact hr
  obtain ⟨d, hd, hle⟩ := h
  have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) t ht
  rw [← hd.derivWithin hu, (hasDerivWithinAt_const _ _ _).derivWithin hu, zero_add] at hle
  exact hle

end Parameter

namespace Relaxation

open RACBF RelaxationAdaptive

def B : Design ℝ ℝ ℝ Unit D := { RelaxationQP.B with error := fun r ↦ |r - 1| }

def w (t : ℝ) : (ℝ × ℝ) × ℝ := ((1, 1), 2 * t + t ^ 2)

theorem kink : ¬ DifferentiableAt ℝ B.error 1 := by
  intro h
  have hg : DifferentiableAt ℝ (fun r : ℝ ↦ r + 1) 0 := differentiableAt_id.add_const 1
  have he : DifferentiableAt ℝ B.error ((fun r : ℝ ↦ r + 1) 0) := by simpa using h
  apply not_differentiableAt_abs_zero
  simpa [Function.comp_def, B] using he.comp 0 hg

theorem square : (fun r ↦ B.error r ^ 2) = fun r ↦ (r - 1) ^ 2 :=
  funext fun _ ↦ sq_abs _

theorem smooth (r : ℝ) : DifferentiableAt ℝ (fun z ↦ B.error z ^ 2) r := by
  rw [square]
  exact (differentiableAt_id.sub_const 1).pow 2

/-- The same decision that executes both barriers attains the tracking row. -/
theorem tight (t : ℝ) : (B.point t (path t)).residual (w t).1 = (w t).2 := by
  change S.clfValue (fun r ↦ B.error r ^ 2) 1 (t + 1) 1 = 2 * t + t ^ 2
  have hn : NormalAt S (n := 0) (fun _ ↦ id) (t + 1) :=
    ⟨fun _ ↦ differentiableAt_id, fun j ↦ Fin.elim0 j, fun ν ↦ by simp [S, fderiv_id]⟩
  rw [square]
  simpa [error_one] using hn.residual (fun _ ↦ 0) 1 1 1

theorem feasible (T : ℝ) : B.FeasibleOn (2, 1) T path w := by
  refine ⟨by simp [path], ?_, ?_⟩
  · intro t ht
    have h := IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self t ht
    unfold ControlAffineSystem.closedLoop at h
    rw [applied] at h
    exact h
  · intro t ht
    have h := executes t ht.1 (path t)
    rw [applied] at h
    exact ⟨⟨h, fun _ ↦ ⟨le_rfl, one_le_two⟩⟩, (tight t).le⟩

/-- No feasible process following this same path can pay a smaller slack,
including at t = 0 where the error is not differentiable in state space. -/
theorem tracking {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    IsLeast {δ : ℝ | ∃ v, B.FeasibleOn (2, 1) T path v ∧ (v t).2 = δ} (2 * t + t ^ 2) := by
  refine ⟨⟨w, feasible T, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have h : ∃ d, HasDerivWithinAt (fun s ↦ s ^ 2) d (Icc 0 T) t ∧ d + t ^ 2 ≤ (v t).2 := by
    simpa [B, RelaxationQP.B, path, sq_abs] using hv.tracking ht (smooth _)
  obtain ⟨d, hd, hle⟩ := h
  have hs : HasDerivWithinAt (fun s ↦ s ^ 2) (2 * t) (Icc 0 T) t := by
    simpa [Pi.pow_def] using ((hasDerivAt_id' t).pow 2).hasDerivWithinAt (s := Icc 0 T)
  have hu := uniqueDiffOn_Icc hT t ht
  rw [← hd.derivWithin hu, hs.derivWithin hu] at hle
  exact hle

end Relaxation

end

end IntegralDemo.TrackingConvergence
