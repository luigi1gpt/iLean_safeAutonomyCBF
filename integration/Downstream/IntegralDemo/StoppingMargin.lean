module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Stopping distance on a held double integrator

The state is closing speed and remaining gap. With unit braking authority,
the margin is b − w²/2. The short and long holds both use acceleration +1.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData

namespace IntegralDemo.StoppingMargin

noncomputable section

abbrev State := ℝ × ℝ

def plant : ControlAffineSystem State ℝ where
  f z := (0, -z.1)
  g _ := ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := ((LipschitzWith.const _).prodMk LipschitzWith.prod_fst.neg).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def margin (z : State) := z.2 - 2⁻¹ * z.1 ^ 2
def gain (r : ℝ) := 2 * r
def path (v t : ℝ) : State := (v + t, 1 / 2 - v * t - t ^ 2 / 2)

theorem row (z : State) (u : ℝ) :
    plant.cbfValue margin gain z u = -z.1 * (1 + u) + 2 * margin z := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub
    ((hasFDerivAt_fst.pow 2).const_mul 2⁻¹)
  rw [cbfValue, lieF, lieG]
  erw [hd.fderiv]
  simp [plant, gain, two_smul]
  ring

private theorem gap_deriv (v t : ℝ) :
    HasDerivAt (fun s ↦ (path v s).2) (-(path v t).1) t := by
  have h := (((hasDerivAt_id' t).const_mul v).const_sub (1 / 2)).sub
    (((hasDerivAt_id' t).pow 2).div_const 2)
  convert h using 1
  · rfl
  · dsimp [path]
    ring

theorem run (v : ℝ) : IsSolutionOn (plant.closedLoop (fun _ ↦ 1)) (path v) (Icc 0 1) := by
  intro t _
  have h := ((hasDerivAt_id' t).const_add v).prodMk (gap_deriv v t)
  unfold path
  simpa [plant, closedLoop, path] using h.hasDerivWithinAt (s := Icc 0 1)

theorem initial : (1 : ℝ) ∈ plant.safeInputs margin gain (path 0 0) := by
  exact ⟨by norm_num [plant], by norm_num [row, path, margin]⟩

/-- The short hold preserves the margin and leaves a feasible braking command. -/
theorem short_hold {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ margin (path 0 t) ∧ (-1 : ℝ) ∈ plant.safeInputs margin gain (path 0 t) := by
  have h := stopping_safe_of_accel_bound (D := 1) (C := 1) (acc := fun _ ↦ 1)
    (w := fun s ↦ (path 0 s).1) (b := fun s ↦ (path 0 s).2)
    zero_lt_one zero_le_one
    (fun s _ ↦ ((hasDerivAt_id' s).const_add 0).hasDerivWithinAt)
    (fun s _ ↦ (gap_deriv 0 s).hasDerivWithinAt)
    (by norm_num) (by norm_num [path]) ht
  have hs : 0 ≤ margin (path 0 t) := by simpa [margin, div_eq_mul_inv, mul_comm] using h
  refine ⟨hs, by norm_num [plant], ?_⟩
  simpa [row] using mul_nonneg (two_pos.le : (0 : ℝ) ≤ 2) hs

/-- The old command itself fails the row at the short resampling time. -/
theorem switch : plant.cbfValue margin gain (path 0 (1 / 2)) 1 = -1 / 2 := by
  norm_num [row, path, margin]

/-- After a full second even maximum braking fails, and no legal input works. -/
theorem long_hold :
    margin (path 0 1) = -1 / 2 ∧
    plant.cbfValue margin gain (path 0 1) (-1) = -1 ∧
    ¬ (plant.safeInputs margin gain (path 0 1)).Nonempty := by
  refine ⟨by norm_num [path, margin], by norm_num [row, path, margin], ?_⟩
  rintro ⟨u, hu, hr⟩
  norm_num [row, path, margin] at hr
  linarith only [hu.1, hr]

/-- Sharp hold length for safety against every bounded acceleration. -/
theorem robust_window {d : ℝ} (hd : 0 ≤ d) :
    (∀ w b acc : ℝ → ℝ, w 0 = 0 → b 0 = 1 / 2 →
      (∀ s ∈ Icc 0 d, HasDerivWithinAt w (acc s) (Icc 0 d) s) →
      (∀ s ∈ Icc 0 d, HasDerivWithinAt b (-w s) (Icc 0 d) s) →
      (∀ s ∈ Icc 0 d, |acc s| ≤ 1) →
      ∀ t ∈ Icc 0 d, 0 ≤ b t - w t ^ 2 / (2 * 1)) ↔ d ^ 2 ≤ 1 / 2 := by
  rw [stopping_robust_iff hd zero_lt_one zero_le_one le_rfl]
  ring_nf

/-- Starting at opening speed one, every bounded acceleration keeps
the margin nonnegative despite failure of the absolute-value budget. -/
theorem opening :
    ¬ (|(-1 : ℝ)| + 1 / 2 + (|(-1 : ℝ)| + 1) ^ 2 / 2 ≤ 1 / 2) ∧
    ∀ w b acc : ℝ → ℝ, w 0 = -1 → b 0 = 1 / 2 →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (acc s) (Icc 0 1) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt b (-w s) (Icc 0 1) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, |acc s| ≤ 1) →
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t - w t ^ 2 / 2 := by
  refine ⟨by norm_num, fun w b acc hw₀ hb₀ hw hb ha ↦ ?_⟩
  refine nonneg_of_deriv_nonneg_of_neg (y := fun s ↦ b s - w s ^ 2 / 2)
    (dy := fun s ↦ -w s * (1 + acc s)) (by norm_num [hw₀, hb₀]) ?_ ?_
  · intro s hs
    convert (hb s hs).sub (((hw s hs).pow 2).div_const 2) using 1
    norm_num
    ring
  · intro s hs _
    have h := closing_speed_bound (w := fun r ↦ w r + 1)
      (fun r hr ↦ (hw r hr).add_const 1) ha hs
    rw [hw₀, neg_add_cancel, abs_zero] at h
    exact mul_nonneg (by linarith [(le_abs_self _).trans h, hs.2])
      (by linarith [(abs_le.mp (ha s hs)).1])

end
end IntegralDemo.StoppingMargin
