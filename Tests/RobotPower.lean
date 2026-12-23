module

import ILeanSafeAutonomyCBF.Learning.PowerSmooth
import ILeanSafeAutonomyCBF.Learning.Replay
import all Tests.RobotLearning
import all Examples.RobotLearning
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The learned sublinear second gain on a real optimal hold

The actual arguments stay positive on the chosen closed hold. At the
boundary with zero first level the last row still has a numerical value.
Its dependence on speed, however, loses differentiability there.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.Learning
open Examples Examples.RobotLearning RobotLearningTests
open SafeAutonomyCBF.ControlAffineSystem
open scoped Topology ENat

namespace RobotPowerTests

noncomputable section

variable {n : WithTop ℕ∞} {z : State}

/-- The second gain is differentiable exactly off its singular level. -/
theorem second_iff (s : ℝ) : DifferentiableAt ℝ (gains 1) s ↔ s ≠ 0 := by
  constructor
  · rintro h rfl
    exact sample_domain.2.2.not_ge ((differentiableAt_powerGain_zero_iff
      (p := trained.2.1) (q := trained.2.2.2) (by norm_num [trained])
      (by norm_num [trained])).mp h)
  · intro hs
    exact (contDiffAt_powerGain_of_ne (p := trained.2.1) (q := trained.2.2.2)
      (n := 1) hs).differentiableAt one_ne_zero

/-- Non-smoothness even as a function of just the speed at the chosen boundary. -/
theorem row_singular (t : ℝ) (u : Input) :
    ¬ DifferentiableAt ℝ (fun v ↦ robot.hocbfValue barrier gains 2 (t, approach v) u)
      trained.1 := by
  intro h
  have hd := (differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).const_sub trained.1
  have hs := h
  rw [← sub_zero trained.1] at hs
  have hc := hs.comp 0 hd
  have ha : DifferentiableAt ℝ (fun x : ℝ ↦ -u.2 - trained.1 * trained.2.2.1 *
      (trained.1 - x)) 0 := by fun_prop
  refine (second_iff 0).mp ?_ rfl
  have he : gains 1 = fun x ↦ robot.hocbfValue barrier gains 2 (t, approach (trained.1 - x)) u -
      (-u.2 - trained.1 * trained.2.2.1 * (trained.1 - x)) := by
    ext x
    rw [approach_row, show -(trained.1 - x) + trained.1 = x by ring, add_sub_cancel_left]
  rw [he]
  exact hc.sub ha

private theorem radius_ne (hc : 0 < clearance z) : Unicycle.radius (geo 0 z) ≠ 0 :=
  ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 7) (sub_pos.mp hc))

private theorem radius_smooth (hc : 0 < clearance z) :
    ContDiffAt ℝ n (fun y ↦ Unicycle.radius (geo 0 y)) z := by
  have h := radius_ne hc
  unfold Unicycle.radius at *
  apply ContDiffAt.sqrt
  · unfold Unicycle.X Unicycle.Y geo
    fun_prop
  · intro e
    exact h (by rw [e, Real.sqrt_zero])

private theorem normal_smooth (hc : 0 < clearance z) :
    ContDiffAt ℝ n (fun y ↦ Unicycle.N (geo 0 y)) z := by
  refine ContDiffAt.div ?_ (radius_smooth hc) (radius_ne hc)
  unfold Unicycle.P Unicycle.X Unicycle.Y Unicycle.angle geo heading
  fun_prop

private theorem rate_smooth (hc : 0 < clearance z) : ContDiffAt ℝ n rate z := by
  refine ContDiffAt.mul ?_ (normal_smooth hc)
  unfold Unicycle.V geo speed
  fun_prop

private theorem drift_smooth (hc : 0 < clearance z) (w : ℝ) :
    ContDiffAt ℝ n (fun y ↦ Unicycle.driftTwo (geo w y)) z := by
  have hs : ContDiffAt ℝ n speed z := by unfold speed; fun_prop
  have hn := normal_smooth (n := n) hc
  have hh := (contDiffAt_const (c := (1 : ℝ)) |>.sub (hn.mul hn)).div
    (radius_smooth hc) (radius_ne hc)
  have hk : ContDiffAt ℝ n (fun y ↦ Unicycle.K (geo w y)) z := by
    refine ContDiffAt.div ?_ (radius_smooth hc) (radius_ne hc)
    unfold Unicycle.Q Unicycle.X Unicycle.Y Unicycle.angle geo heading
    fun_prop
  exact hs.mul ((hs.mul hh).add (contDiffAt_const.mul hk))

/-- All state derivatives of the first level exist at positive clearance. -/
theorem level_smooth (hc : 0 < clearance z) (t : ℝ) :
    ContDiffAt ℝ n (fun y ↦ robot.hocbfPsi barrier gains 1 (t, y)) z := by
  have hb : ContDiffAt ℝ n clearance z := (radius_smooth hc).sub contDiffAt_const
  have hg : ContDiffAt ℝ n (gains 0) (clearance z) := contDiffAt_powerGain_of_ne hc.ne'
  refine ((rate_smooth hc).add (hg.comp z hb)).congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.eventually (lt_mem_nhds hc)] with y hy
  exact first_level (radius_ne hy) t

/-- The full algebraic row is smooth in the state when both power arguments
avoid their singular levels, for every fixed time and input. -/
theorem row_smooth (hc : 0 < clearance z) {t : ℝ}
    (hp : robot.hocbfPsi barrier gains 1 (t, z) ≠ 0) (u : Input) :
    ContDiffAt ℝ n (fun y ↦ robot.hocbfValue barrier gains 2 (t, y) u) z := by
  have hb : ContDiffAt ℝ n clearance z := (radius_smooth hc).sub contDiffAt_const
  have hg : ContDiffAt ℝ n (gains 1) (robot.hocbfPsi barrier gains 1 (t, z)) :=
    contDiffAt_powerGain_of_ne hp
  have hs := (drift_smooth (n := n) hc u.1).add
    ((contDiffAt_const (c := u.2)).mul (normal_smooth hc))
  have hw := (contDiffAt_const (c := trained.1)).mul
    (((contDiffAt_const (c := trained.2.2.1)).mul
      (hb.rpow_const_of_ne (p := trained.2.2.1 - 1) hc.ne')).mul (rate_smooth hc))
  refine ((hs.add hw).add (hg.comp z (level_smooth hc t))).congr_of_eventuallyEq ?_
  filter_upwards [hb.continuousAt.eventually (lt_mem_nhds hc)] with y hy
  exact full_row hy t u

/-- Both arguments are uniformly positive throughout the actual closed hold,
including the right endpoint. -/
theorem hold_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 0.1) :
    19 ≤ clearance (straight t) ∧ clearance (straight t) ≤ 20 ∧
    145 ≤ robot.hocbfPsi barrier gains 1 (t, straight t) ∧
    0 < robot.hocbfValue barrier gains 2 (t, straight t) 0 := by
  have hx : 0 < 27 - 2 * t := by linarith [ht.2]
  have hr : Unicycle.radius (geo 0 (straight t)) = 27 - 2 * t := by
    rw [Unicycle.radius, Real.sqrt_eq_iff_eq_sq (add_nonneg (mul_self_nonneg _)
      (mul_self_nonneg _)) hx.le]
    norm_num [geo, straight, Unicycle.X, Unicycle.Y]
    ring
  have hn : Unicycle.N (geo 0 (straight t)) = -1 := by
    rw [Unicycle.N, hr, div_eq_iff hx.ne']
    norm_num [geo, straight, Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle, heading]
    ring
  have hc : 19 ≤ clearance (straight t) := by
    change 19 ≤ Unicycle.radius (geo 0 (straight t)) - 7
    rw [hr]
    linarith [ht.2]
  have hrate : rate (straight t) = -2 := by
    change 2 * Unicycle.N (geo 0 (straight t)) = -2
    rw [hn, mul_neg_one]
  have hu : clearance (straight t) ≤ 20 := by
    change Unicycle.radius (geo 0 (straight t)) - 7 ≤ 20
    rw [hr]
    linarith [ht.1]
  have hl : 1 ≤ clearance (straight t) := by linarith
  have hpow : 200 ≤ clearance (straight t) ^ trained.2.2.1 :=
    le_trans (rpow_lower (x := 19) (n := 5) (m := 9) (q := trained.2.2.1)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num [trained]))
      (Real.rpow_le_rpow (by norm_num) hc (by norm_num [trained]))
  have hψ : 145 ≤ robot.hocbfPsi barrier gains 1 (t, straight t) := by
    rw [first_level (by rw [hr]; exact hx.ne'), hrate]
    change 145 ≤ -2 + powerGain trained.1 trained.2.2.1 (clearance (straight t))
    rw [powerGain_of_nonneg (zero_le_one.trans hl), show trained.1 = 0.7426 by rfl]
    linarith
  have h₂ : 30 ≤ (robot.hocbfPsi barrier gains 1 (t, straight t)) ^ trained.2.2.2 :=
    le_trans (rpow_lower (x := 145) (n := 10) (m := 7) (q := trained.2.2.2)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num [trained]))
      (Real.rpow_le_rpow (by norm_num) hψ (by norm_num [trained]))
  have h₃ : clearance (straight t) ^ (trained.2.2.1 - 1) ≤ 20 :=
    (Real.rpow_le_rpow_of_exponent_le hl (by norm_num [trained] :
      trained.2.2.1 - 1 ≤ 1)).trans ((Real.rpow_one _).le.trans hu)
  have hd : Unicycle.driftTwo (geo 0 (straight t)) = 0 := by
    have hy : Unicycle.yaw (geo 0 (straight t)) = 0 := rfl
    norm_num [Unicycle.driftTwo, Unicycle.driftN, Unicycle.H, hn, hy]
  refine ⟨hc, hu, hψ, ?_⟩
  rw [full_row (by linarith : 0 < clearance (straight t)), hrate, hn]
  change 0 < Unicycle.driftTwo (geo 0 (straight t)) + (0 : ℝ) * (-1) +
    0.7426 * (1.9148 * clearance (straight t) ^ (trained.2.2.1 - 1) * (-2)) +
    powerGain trained.2.1 trained.2.2.2 (robot.hocbfPsi barrier gains 1 (t, straight t))
  rw [hd, powerGain_of_nonneg (by linarith : 0 ≤ robot.hocbfPsi barrier gains 1 (t, straight t)),
    show trained.2.1 = 1.9745 by rfl]
  linarith

theorem hold_smooth {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 0.1) (u : Input) :
    ContDiffAt ℝ n (fun y ↦ robot.hocbfValue barrier gains 2 (t, y) u) (straight t) := by
  obtain ⟨hc, _, hp, _⟩ := hold_bounds ht
  exact row_smooth (by linarith) (ne_of_gt (by linarith)) u

private theorem lower (hc : 0 < clearance z) (t : ℝ) :
    robot.timeLieG barrier (t, z) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℝ clearance z (robot.g z u) = 0
  have h := (clearance_along (radius_ne hc) u).eq
  have h₀ := (clearance_along (radius_ne hc) 0).eq
  rw [← dynamics, map_add] at h
  rw [← dynamics, map_zero, add_zero] at h₀
  rw [h₀] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The actual regularity hypotheses hold over the entire optimal experiment,
even though the learned exponents are outside the uniform parameter screen. -/
theorem hold_regular (C : ℝ → ℝ) : (online initial tracking C).Regular trained trial := by
  have pos (t : ℝ) (ht : t ∈ Icc ((online initial tracking C).τ.tick 0)
      ((online initial tracking C).τ.tick (online initial tracking C).steps)) :
      0 < clearance (straight t) := by
    replace ht : t ∈ Icc (0 : ℝ) 0.1 := by simpa [online, SampledData.Schedule.periodic] using ht
    exact (by norm_num : (0 : ℝ) < 19).trans_le (hold_bounds ht).1
  constructor
  · intro _ i _
    change 0 ≤ if i = 0 then trained.1 else trained.2.1
    by_cases hi : i = 0 <;> norm_num [hi, trained]
  · intro _ i hi t ht
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact ((clearance_along (radius_ne (pos t ht)) 0).snd t 1).diff
    · exact (first_along (pos t ht) t 0).diff
  · intro _ i hi t ht
    change i + 1 < 2 at hi
    obtain rfl : i = 0 := by omega
    exact lower (pos t ht) t

/-- A successful optimal hold cannot enter the screened search graph,
regardless of the declared target, scoring mode or reported distance. -/
theorem hold_outside {C : ℝ → ℝ} (hC : ∀ d : ℝ, 0 ≤ d → C 0 ≤ C d)
    (target : Set State) (mode : Bool) :
    let O := online initial tracking C
    let A := O.offline () (fun _ ↦ trial) (fun _ ↦ 1) target mode
    O.Solves trained trial ∧ O.Safe trial ∧ ¬ O.Valid trained ∧
      trained ∉ A.domain ∧ ∀ d, ¬ A.Verified (trained, d) := by
  intro O A
  have hv := trained_outside_formula initial tracking C
  have hs := (one_hold hC).1
  refine ⟨hs, hs.safe_of_rows (hold_regular C) ?_, hv, fun h ↦ hv h.1, fun _ h ↦ hv h.1.1⟩
  intro n hn j t ht
  change n < 1 at hn
  obtain rfl : n = 0 := by omega
  replace ht : t ∈ Icc (0 : ℝ) 0.1 := by simpa [online, SampledData.Schedule.periodic] using ht
  exact (hold_bounds ht).2.2.2.le

end
end RobotPowerTests
