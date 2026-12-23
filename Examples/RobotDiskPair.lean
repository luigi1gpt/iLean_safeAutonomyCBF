module

public import Examples.RobotDiskRows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.2.6. A symmetric approach to the two safety disks

The two radial rates coincide while the angular coefficients have opposite
signs. The following calculations use the original disks and unit gains.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace Examples.RobotDisks.Pair

@[expose] public noncomputable section

def start : State := (23.5, 20.5, Real.pi / 4, 1)

def R : ℝ := 3 * Real.sqrt 2 * Real.sqrt 13 / 2

def κ : ℝ := 3 / Real.sqrt 13

/-- Residual at zero turn and maximum braking. -/
def M : ℝ := 9 / (13 * R) - κ + R - 7

theorem R_pos : 0 < R := by
  unfold R
  positivity

theorem R_sq : R ^ 2 = 117 / 2 := by
  rw [R, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  norm_num

theorem κ_pos : 0 < κ := by
  unfold κ
  positivity

theorem κ_sq : κ ^ 2 = 9 / 13 := by
  rw [κ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  norm_num

theorem radius (j : Bool) : Unicycle.radius (geo j 0 start) = R := by
  unfold Unicycle.radius
  rw [Real.sqrt_eq_iff_eq_sq (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) R_pos.le,
    R_sq]
  cases j <;> norm_num [Unicycle.X, Unicycle.Y, geo, start, center]

theorem radius_ne (j : Bool) : Unicycle.radius (geo j 0 start) ≠ 0 :=
  (radius j).symm ▸ R_pos.ne'

theorem normal (j : Bool) : Unicycle.N (geo j 0 start) = -2 / Real.sqrt 13 := by
  rw [Unicycle.N, radius, div_eq_iff R_pos.ne']
  have h : Real.sqrt 13 ≠ 0 := by positivity
  cases j <;>
    norm_num [Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle, geo, start, center,
      Real.cos_pi_div_four, Real.sin_pi_div_four, R] <;>
    field_simp <;> ring

theorem turn (j : Bool) : Unicycle.K (geo j 0 start) = if j then κ else -κ := by
  rw [Unicycle.K, radius, div_eq_iff R_pos.ne']
  have h : Real.sqrt 13 ≠ 0 := by positivity
  cases j <;>
    norm_num [Unicycle.Q, Unicycle.X, Unicycle.Y, Unicycle.angle, geo, start, center,
      Real.cos_pi_div_four, Real.sin_pi_div_four, R, κ] <;>
    field_simp <;> ring

theorem curvature (j : Bool) : Unicycle.H (geo j 0 start) = 9 / (13 * R) := by
  rw [Unicycle.H, radius, normal, ← sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  ring

theorem clearance (j : Bool) : b j start = R - 7 := by
  rw [b, Unicycle.margin, radius]

theorem residual (j : Bool) (t : ℝ) (u : Input) :
    O.value () j (t, start) u = M + (-2 / Real.sqrt 13) * (u 1 + 1 / 2) +
      (if j then κ else -κ) * u 0 := by
  rw [full_row (radius_ne j), curvature, turn, normal, clearance, M]
  simp only [start, κ]
  ring

/-- Rational enclosures keep the sign checks independent of floating point. -/
theorem R_bounds : R ∈ Ioo 7.64852927 7.64852928 := by
  constructor <;> nlinarith only [R_sq, R_pos]

theorem κ_bounds : κ ∈ Ioo 0.83205029 0.83205030 := by
  constructor <;> nlinarith only [κ_sq, κ_pos]

theorem M_eq : M = 171 * R / 169 - κ - 7 := by
  have he : 9 / (13 * R) = 2 * R / 169 := by
    rw [div_eq_iff (mul_pos (by norm_num : (0 : ℝ) < 13) R_pos).ne']
    linarith [R_sq]
  rw [M, he]
  ring

theorem M_bounds : M ∈ Ioo (-0.0930059) (-0.0930058) := by
  rw [M_eq]
  constructor <;> linarith [R_bounds.1, R_bounds.2, κ_bounds.1, κ_bounds.2]

theorem single_bounds : M + κ * 0.2 ∈ Ioo 0.0734041 0.0734042 := by
  rw [M_eq]
  constructor <;> linarith [R_bounds.1, R_bounds.2, κ_bounds.1, κ_bounds.2]

theorem M_neg : M < 0 := by linarith [M_bounds.2]

theorem single_pos : 0 < M + κ * 0.2 := by linarith [single_bounds.1]

theorem first (j : Bool) (t : ℝ) :
    S.hocbfPsi (O.b j) (O.gain () j) 1 (t, start) = R - 7 - 2 * κ / 3 := by
  rw [first_level (radius_ne j), normal, clearance, κ]
  simp only [start]
  ring

theorem first_bounds (j : Bool) (t : ℝ) :
    S.hocbfPsi (O.b j) (O.gain () j) 1 (t, start) ∈ Ioo 0.0938290 0.0938291 := by
  rw [first]
  constructor <;> linarith [R_bounds.1, R_bounds.2, κ_bounds.1, κ_bounds.2]

theorem strict_levels (j : Bool) (t : ℝ) {i : ℕ} (hi : i < 2) :
    0 < S.hocbfPsi (O.b j) (O.gain () j) i (t, start) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 < b j start
    rw [clearance]
    linarith [R_bounds.1]
  · linarith [(first_bounds j t).1]

theorem safe : Safe start :=
  ⟨fun j ↦ (strict_levels j 0 (i := 0) (by decide)).le, by norm_num [start]⟩

theorem initial : ({ O with initial := start } : Online Unit State Input Bool).InitialOK () := by
  intro j
  refine ⟨show 0 < 2 by decide, ?_⟩
  change start ∈ S.hocbfRegion (O.b j) (O.gain () j) 2 (O.τ.tick 0)
  exact mem_hocbfRegion_iff.mpr fun _ hi ↦ (strict_levels _ _ hi).le

/-- Degree at the tested start, without a claim on the full safety region. -/
theorem degree (j : Bool) : S.HasRelativeDegreeOn (b j) {start} 2 := by
  refine (degree_two_iff (singleton_nonempty _) ?_).mpr ?_
  · rintro _ rfl
    exact radius_ne j
  · rintro _ rfl
    exact Or.inl one_ne_zero

end
end Examples.RobotDisks.Pair
