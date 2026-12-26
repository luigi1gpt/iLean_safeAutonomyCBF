module

public import Examples.RACBFProjection
public import Examples.PACBFTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Maximum braking and the worst speed for the matched ACC gains

The frozen comparison only reads the lower force endpoint at a single
time. The open lower end of the speed range fixes the sign of the
Coulomb term. Strict decrease follows by factoring a two-speed difference.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.ACCResistance (table Model)
open Examples.PACBFACC (noisyRoad)

namespace Examples.RACBFBraking

@[expose] public noncomputable section

def HasBrake (B : ForceBounds) (t cd : ℝ) : Prop :=
  B.lower t = -(cd * table.mass * (981 / 100))

/-- The force model requires strictly positive braking coefficients. -/
theorem hasBrake_pos {B : ForceBounds} {t cd : ℝ} (h : HasBrake B t cd) : 0 < cd := by
  have hn : B.lower t < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (B.brake_pos t))
      B.mass_pos) B.gravity_pos
  rw [h] at hn
  norm_num [table] at hn
  linarith

def constant (cd : ℝ) (hcd : 0 < cd) : ForceBounds :=
  { PACBFForce.limits with
    brake := fun _ ↦ cd
    brake_pos := fun _ ↦ hcd
    brake_lip := ⟨_, LipschitzWith.const _⟩ }

theorem constant_brake (cd : ℝ) (hcd : 0 < cd) (t : ℝ) :
    HasBrake (constant cd hcd) t cd := by
  simp [HasBrake, ForceBounds.lower, constant, PACBFForce.limits, table]

theorem noisy_brake (t : ℝ) : HasBrake noisyRoad t (23 / 100) :=
  constant_brake _ (by norm_num) t

theorem acceleration {B : ForceBounds} {t cd v : ℝ} (h : HasBrake B t cd) (hv : 0 < v) :
    table.acceleration v (B.lower t) =
      -(981 / 100) * cd - (1 / 10 + 5 * v + v ^ 2 / 4) / 1650 := by
  rw [h]
  simp only [Model.acceleration, Model.resistance, table, Real.sign_of_pos hv]
  ring

def score (B : ForceBounds) (t ρ σ v : ℝ) :=
  1 / 10 * (table.vp - v - ρ) - σ - table.acceleration v (B.lower t)

theorem score_strictAntiOn (B : ForceBounds) (t ρ σ : ℝ) :
    StrictAntiOn (score B t ρ σ) (Ioc 0 30) := by
  intro v hv w hw hvw
  have diff : score B t ρ σ v - score B t ρ σ w = (w - v) * (640 - v - w) / 6600 := by
    simp only [score, Model.acceleration, Model.resistance, table, Real.sign_of_pos hv.1,
      Real.sign_of_pos hw.1]
    ring
  rw [← sub_pos, diff]
  exact div_pos (mul_pos (sub_pos.mpr hvw) (by linarith [hv.2, hw.2])) (by norm_num)

theorem score_top {B : ForceBounds} {t cd : ℝ} (h : HasBrake B t cd) (ρ σ : ℝ) :
    score B t ρ σ 30 =
      981 / 100 * cd + (3751 / 10) / 1650 - (1611 / 1000 + ρ / 10 + σ) := by
  rw [score, acceleration h (by norm_num : (0 : ℝ) < 30)]
  simp only [table]
  ring

end
end Examples.RACBFBraking
