module

public import Examples.ACCMargin
public import ILeanSafeAutonomyCBF.Feasibility.Comparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Example 4.4: normalized auxiliary row and speed cap, (4.31)–(4.35)

The physical input is a force. Differentiation uses the positive-speed
extension. The normalized lower bound and the exact maximum are separate.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance

@[expose] public noncomputable section

/-- The positive proportionality factor of (4.34). -/
def ratio (p q : ℝ) := p * q / (p + q)

theorem ratio_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < ratio p q :=
  div_pos (mul_pos hp hq) (add_pos hp hq)

/-- Coefficient matching in (4.32) fixes k uniquely for positive gains. -/
theorem matching_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (k : ℝ) :
    k * (p * q) / (p + q) = p * q ↔ k = p + q := by
  rw [div_eq_iff (add_pos hp hq).ne', mul_comm (p * q), mul_left_inj' (mul_pos hp hq).ne']

namespace Model

variable (A : Model) (p q : ℝ) {x : ℝ × ℝ}

/-- The normalized level used in the row (4.31). -/
def normalized (x : ℝ × ℝ) :=
  rel A.vp x + ratio p q * gap A.l₀ x + A.cd * A.gravity / (p + q)

/-- The state residual (4.34) after coefficient matching. -/
def candidate (x : ℝ × ℝ) := ratio p q * rel A.vp x + A.cd * A.gravity

/-- Upper bound on the ego speed from (4.35). -/
def speedLimit := A.vp + A.cd * A.gravity * (p + q) / (p * q)

theorem normalized_smooth : ContDiff ℝ 1 (A.normalized p q) := by
  unfold normalized gap rel
  exact ((contDiff_const.sub contDiff_fst).add
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))).add contDiff_const

theorem candidate_smooth : ContDiff ℝ 1 (A.candidate p q) := by
  unfold candidate rel
  exact (contDiff_const.mul (contDiff_const.sub contDiff_fst)).add contDiff_const

theorem normalized_scaled (hp : 0 < p) (hq : 0 < q) (x : ℝ × ℝ) :
    (p + q) * A.normalized p q x = A.reduced p q x := by
  have h := (add_pos hp hq).ne'
  unfold normalized ratio reduced
  field_simp

theorem normalized_nonneg_iff (hp : 0 < p) (hq : 0 < q) :
    0 ≤ A.normalized p q x ↔ 0 ≤ A.reduced p q x := by
  rw [← A.normalized_scaled p q hp hq, mul_nonneg_iff_of_pos_left (add_pos hp hq)]

private theorem normalized_deriv (x : ℝ × ℝ) :
    fderiv ℝ (A.normalized p q) x =
      -ContinuousLinearMap.fst ℝ ℝ ℝ + ratio p q • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hr := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub A.vp
  exact ((hr.add ((hasFDerivAt_snd.sub_const A.l₀).const_mul
    (ratio p q))).add_const (A.cd * A.gravity / (p + q))).fderiv

theorem normalized_input (x : ℝ × ℝ) (u : ℝ) :
    A.system.lieG (A.normalized p q) x u = -(u / A.mass) := by
  simp [lieG, A.normalized_deriv, system, div_eq_mul_inv, mul_comm]

theorem normalized_degree :
    A.system.HasRelativeDegreeOn (A.normalized p q) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (A.normalized_smooth p q).differentiable_one z, ?_⟩
  intro z _ he
  exact neg_ne_zero.mpr (div_ne_zero one_ne_zero A.mass_pos.ne')
    ((A.normalized_input p q z 1).symm.trans (DFunLike.congr_fun he 1))

/-- Raw (4.30) has the coefficient −(p+q)/M, before division. -/
theorem reduced_input (x : ℝ × ℝ) (u : ℝ) :
    A.system.lieG (A.reduced p q) x u = -(p + q) * (u / A.mass) := by
  have hr := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub A.vp).const_mul (p + q)
  rw [lieG]
  unfold reduced rel gap
  erw [((hr.add ((hasFDerivAt_snd.sub_const A.l₀).const_mul (p * q))).add_const
    (A.cd * A.gravity)).fderiv]
  simp [system, div_eq_mul_inv, mul_comm]
  ring

theorem reduced_degree (hp : 0 < p) (hq : 0 < q) :
    A.system.HasRelativeDegreeOn (A.reduced p q) univ 1 := by
  have hd : Differentiable ℝ (A.reduced p q) := by
    rw [show A.reduced p q = fun z ↦ (p + q) * A.normalized p q z from
      funext fun z ↦ (A.normalized_scaled p q hp hq z).symm]
    exact ((A.normalized_smooth p q).differentiable_one).const_mul _
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun z _ ↦ hd z, ?_⟩
  intro z _ he
  exact mul_ne_zero (neg_ne_zero.mpr (add_pos hp hq).ne') (div_ne_zero one_ne_zero A.mass_pos.ne')
    ((A.reduced_input p q z 1).symm.trans (DFunLike.congr_fun he 1))

/-- Full auxiliary value before rearranging the inequality. -/
theorem normalized_value (hv : 0 < x.1) (k u : ℝ) :
    A.system.cbfValue (A.normalized p q) (fun s ↦ k * s) x u =
      A.resistance x.1 / A.mass + ratio p q * rel A.vp x - u / A.mass +
        k * A.normalized p q x := by
  rw [cbfValue, A.normalized_input, lieF, A.normalized_deriv]
  simp [system, A.moving_eq hv, sub_eq_add_neg, neg_div]

/-- Scaling a CBF row by a positive constant preserves its input inequality. -/
theorem reduced_value (hp : 0 < p) (hq : 0 < q) (x : ℝ × ℝ) (k u : ℝ) :
    A.system.cbfValue (A.reduced p q) (fun s ↦ k * s) x u =
      (p + q) * A.system.cbfValue (A.normalized p q) (fun s ↦ k * s) x u := by
  have he : A.reduced p q = fun z ↦ (p + q) * A.normalized p q z :=
    funext fun z ↦ (A.normalized_scaled p q hp hq z).symm
  have hd := ((A.normalized_smooth p q).differentiable_one x).hasFDerivAt.const_mul (p + q)
  rw [cbfValue, cbfValue, A.reduced_input, A.normalized_input, lieF, lieF, he, hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- (4.31) with the gain k still free. -/
theorem auxiliary_iff (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) (k u : ℝ) :
    0 ≤ A.system.cbfValue (A.reduced p q) (fun s ↦ k * s) x u ↔
      u / A.mass ≤ A.resistance x.1 / A.mass + (ratio p q + k) * rel A.vp x +
        k * p * q / (p + q) * gap A.l₀ x + k * A.cd * A.gravity / (p + q) := by
  rw [A.reduced_value p q hp hq, mul_nonneg_iff_of_pos_left (add_pos hp hq),
    A.normalized_value p q hv]
  unfold normalized ratio
  simp only [div_eq_mul_inv]
  constructor <;> intro hh <;> linarith only [hh]

/-- (4.33) holds as an identity of row values after normalization. -/
theorem normalized_row (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) (t u : ℝ) :
    A.system.cbfValue (A.normalized p q) (fun s ↦ (p + q) * s) x u =
      A.system.hocbfValue (output A.l₀) (gains p q) 2 (t, x) u + A.candidate p q x := by
  rw [A.normalized_value p q hv, (A.values p q t hv u).1]
  rw [A.normalized_scaled p q hp hq]
  unfold reduced candidate cap
  ring

private theorem candidate_deriv (x : ℝ × ℝ) :
    fderiv ℝ (A.candidate p q) x = ratio p q • (-ContinuousLinearMap.fst ℝ ℝ ℝ) :=
  ((((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub A.vp).const_mul
    (ratio p q)).add_const (A.cd * A.gravity)).fderiv

theorem candidate_drift (hv : 0 < x.1) :
    A.system.lieF (A.candidate p q) x = ratio p q * (A.resistance x.1 / A.mass) := by
  simp [lieF, candidate_deriv, system, A.moving_eq hv, neg_div]

theorem candidate_parallel (x : ℝ × ℝ) :
    A.system.lieG (A.candidate p q) x =
      ratio p q • A.system.lieG (A.system.lieF (gap A.l₀)) x := by
  apply ContinuousLinearMap.ext
  intro u
  rw [A.lieF_gap, smul_apply, A.lieG_rel, lieG, candidate_deriv]
  simp [system, div_eq_mul_inv, mul_comm]
  ring

theorem candidate_degree (hp : 0 < p) (hq : 0 < q) :
    A.system.HasRelativeDegreeOn (A.candidate p q) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (A.candidate_smooth p q).differentiable_one z, ?_⟩
  intro z _ he
  rw [A.candidate_parallel] at he
  exact (smul_ne_zero (ratio_pos hp hq).ne' (A.degree.leading z (mem_univ _))) he

/-- (4.35), including equality. -/
theorem speed_iff (hp : 0 < p) (hq : 0 < q) :
    0 ≤ A.candidate p q x ↔ x.1 ≤ A.speedLimit p q := by
  have h : A.candidate p q x = ratio p q * (A.speedLimit p q - x.1) := by
    have h₁ := (add_pos hp hq).ne'
    have h₂ := hp.ne'
    have h₃ := hq.ne'
    unfold candidate ratio rel speedLimit
    field_simp
    ring
  rw [h, mul_nonneg_iff_of_pos_left (ratio_pos hp hq), sub_nonneg]

theorem unit_speed_limit : A.speedLimit 1 1 = A.vp + 2 * A.cd * A.gravity := by
  unfold speedLimit
  ring

end Model
end
end Examples.ACCResistance
