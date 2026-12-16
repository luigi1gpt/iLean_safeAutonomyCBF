module

public import ILeanSafeAutonomyCBF.HOCBF.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Examples 3.3 and 3.4. The unicycle and the missing term

The first two coordinates are displacements from the fixed obstacle centre.
Only points off the centre are used for differentiation. We distinguish the
force u₂ from its derivative ν, and keep both printed third-order expressions.
-/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Real

namespace Examples.Unicycle

@[expose] public noncomputable section

abbrev State := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Input := ℝ × ℝ
def X (z : State) := z.1
def Y (z : State) := z.2.1
def V (z : State) := z.2.2.1
def angle (z : State) := z.2.2.2.1
def yaw (z : State) := z.2.2.2.2

/-- Velocity vector for given longitudinal and angular accelerations. -/
def flow (z : State) (a w : ℝ) : State :=
  (V z * cos (angle z), V z * sin (angle z), a, yaw z, w)

/-- Equation (3.11). The physical mass is positive. -/
def sys (M : ℝ) : ControlAffineSystem State Input where
  f := fun z ↦ flow z 0 0
  g := fun _ ↦ ContinuousLinearMap.prod 0 <| ContinuousLinearMap.prod 0 <|
    ContinuousLinearMap.prod (M⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) <|
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  inputs := Set.univ
  closed_inputs := isClosed_univ
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    unfold flow V angle yaw
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem dynamics (M : ℝ) (z : State) (u : Input) :
    (sys M).f z + (sys M).g z u = flow z (u.2 / M) u.1 := by
  simp [sys, flow, div_eq_mul_inv, mul_comm]

def radius (z : State) := √(X z * X z + Y z * Y z)
/-- Signed clearance in (3.12). -/
def margin (r : ℝ) (z : State) := radius z - r
def P (z : State) := X z * cos (angle z) + Y z * sin (angle z)
def Q (z : State) := Y z * cos (angle z) - X z * sin (angle z)
def N (z : State) := P z / radius z
def K (z : State) := Q z / radius z
def H (z : State) := (1 - N z * N z) / radius z
def rate (z : State) := V z * N z
def driftN (z : State) := V z * H z + yaw z * K z
def driftTwo (z : State) := V z * driftN z
def driftK (z : State) :=
  (-yaw z * P z * radius z - Q z * rate z) / radius z ^ 2
def driftH (z : State) :=
  (-2 * N z * driftN z * radius z - (1 - N z * N z) * rate z) / radius z ^ 2
def driftThree (z : State) := V z * (V z * driftH z + yaw z * driftK z)

/-- A differentiability certificate with its derivative evaluated in one direction. -/
structure Along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z h : E) (d : ℝ) : Prop where
  diff : DifferentiableAt ℝ f z
  eq : fderiv ℝ f z h = d

namespace Along

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {z h : E} {a b : ℝ}

theorem changeRate (hf : Along f z h a) (he : a = b) : Along f z h b := he ▸ hf

theorem const (z h : E) (c : ℝ) : Along (fun _ ↦ c) z h 0 :=
  ⟨differentiableAt_const _, by simp⟩

theorem add (hf : Along f z h a) (hg : Along g z h b) :
    Along (fun x ↦ f x + g x) z h (a + b) :=
  ⟨hf.diff.add hg.diff, by simp [fderiv_fun_add hf.diff hg.diff, hf.eq, hg.eq]⟩

theorem sub (hf : Along f z h a) (hg : Along g z h b) :
    Along (fun x ↦ f x - g x) z h (a - b) :=
  ⟨hf.diff.sub hg.diff, by simp [fderiv_fun_sub hf.diff hg.diff, hf.eq, hg.eq]⟩

theorem mul (hf : Along f z h a) (hg : Along g z h b) :
    Along (fun x ↦ f x * g x) z h (a * g z + f z * b) :=
  ⟨hf.diff.mul hg.diff, by
    simp [fderiv_fun_mul hf.diff hg.diff, hf.eq, hg.eq]
    ring⟩

theorem div (hf : Along f z h a) (hg : Along g z h b) (hn : g z ≠ 0) :
    Along (fun x ↦ f x / g x) z h ((a * g z - f z * b) / g z ^ 2) := by
  have hi : Along (fun x ↦ (g x)⁻¹) z h (-(g z ^ 2)⁻¹ * b) := by
    have hd := (hasDerivAt_inv hn).comp_hasFDerivAt z hg.diff.hasFDerivAt
    exact ⟨hd.differentiableAt, by erw [hd.fderiv]; simp [hg.eq]⟩
  simp only [div_eq_mul_inv]
  exact (hf.mul hi).changeRate (by field_simp; ring)

theorem cosine (hf : Along f z h a) :
    Along (fun x ↦ cos (f x)) z h (-sin (f z) * a) :=
  ⟨hf.diff.cos, by simp [fderiv_cos hf.diff, hf.eq]⟩

theorem sine (hf : Along f z h a) :
    Along (fun x ↦ sin (f x)) z h (cos (f z) * a) :=
  ⟨hf.diff.sin, by simp [fderiv_sin hf.diff, hf.eq]⟩

theorem root (hf : Along f z h a) (hn : f z ≠ 0) :
    Along (fun x ↦ √(f x)) z h (1 / (2 * √(f z)) * a) :=
  ⟨hf.diff.sqrt hn, by simp [fderiv_sqrt hf.diff hn, hf.eq]⟩

theorem snd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Along f z h a) (y k : F) : Along (fun x : F × E ↦ f x.2) (y,z) (k,h) a := by
  have hd := hf.diff.hasFDerivAt.comp (y,z) (hasFDerivAt_snd (𝕜 := ℝ))
  exact ⟨hd.differentiableAt, by erw [hd.fderiv]; exact hf.eq⟩

theorem fst {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hf : Along f z h a) (y k : F) : Along (fun x : E × F ↦ f x.1) (z,y) (h,k) a := by
  have hd := hf.diff.hasFDerivAt.comp (z,y) (hasFDerivAt_fst (𝕜 := ℝ))
  exact ⟨hd.differentiableAt, by erw [hd.fderiv]; exact hf.eq⟩

end Along

variable {z : State}

theorem radius_continuous : Continuous radius := by
  unfold radius X Y
  fun_prop

private theorem along_id (x h : ℝ) : Along id x h h :=
  ⟨differentiableAt_id, by simp⟩

private theorem x_along (a w : ℝ) : Along X z (flow z a w) (V z * cos (angle z)) :=
  (along_id _ _).fst _ _

private theorem y_along (a w : ℝ) : Along Y z (flow z a w) (V z * sin (angle z)) :=
  ((along_id _ _).fst _ _).snd _ _

private theorem v_along (a w : ℝ) : Along V z (flow z a w) a :=
  (((along_id _ _).fst _ _).snd _ _).snd _ _

private theorem angle_along (a w : ℝ) : Along angle z (flow z a w) (yaw z) :=
  ((((along_id _ _).fst _ _).snd _ _).snd _ _).snd _ _

private theorem yaw_along (a w : ℝ) : Along yaw z (flow z a w) w :=
  ((((along_id _ _).snd _ _).snd _ _).snd _ _).snd _ _

theorem radius_along (hr : radius z ≠ 0) (a w : ℝ) :
    Along radius z (flow z a w) (rate z) := by
  have hn : X z * X z + Y z * Y z ≠ 0 := by
    intro h
    exact hr (by rw [radius, h, Real.sqrt_zero])
  have x := x_along (z := z) a w
  have y := y_along (z := z) a w
  apply (((x.mul x).add (y.mul y)).root hn).changeRate
  unfold rate N P radius
  ring

theorem margin_along (r : ℝ) (hr : radius z ≠ 0) (a w : ℝ) :
    Along (margin r) z (flow z a w) (rate z) :=
  ((radius_along hr a w).sub (Along.const _ _ r)).changeRate (sub_zero _)

theorem p_along (a w : ℝ) :
    Along P z (flow z a w) (V z + yaw z * Q z) := by
  have d := angle_along (z := z) a w
  apply (((x_along a w).mul d.cosine).add ((y_along a w).mul d.sine)).changeRate
  unfold Q
  linear_combination V z * Real.sin_sq_add_cos_sq (angle z)

theorem q_along (a w : ℝ) :
    Along Q z (flow z a w) (-yaw z * P z) := by
  have d := angle_along (z := z) a w
  apply (((y_along a w).mul d.cosine).sub ((x_along a w).mul d.sine)).changeRate
  unfold P
  ring

theorem n_along (hr : radius z ≠ 0) (a w : ℝ) :
    Along N z (flow z a w) (driftN z) := by
  apply ((p_along a w).div (radius_along hr a w) hr).changeRate
  unfold driftN H K rate N
  field_simp
  ring

theorem k_along (hr : radius z ≠ 0) (a w : ℝ) :
    Along K z (flow z a w) (driftK z) :=
  (q_along a w).div (radius_along hr a w) hr

theorem h_along (hr : radius z ≠ 0) (a w : ℝ) :
    Along H z (flow z a w) (driftH z) := by
  have d := n_along hr a w
  apply (((Along.const _ _ 1).sub (d.mul d)).div (radius_along hr a w) hr).changeRate
  unfold driftH
  ring

theorem rate_along (hr : radius z ≠ 0) (a w : ℝ) :
    Along rate z (flow z a w) (driftTwo z + a * N z) := by
  apply ((v_along a w).mul (n_along hr a w)).changeRate
  exact add_comm _ _

theorem two_along (hr : radius z ≠ 0) (a w : ℝ) :
    Along driftTwo z (flow z a w)
      (driftThree z + w * (V z * K z) + a * (driftN z + V z * H z)) := by
  have v := v_along (z := z) a w
  have d := (v.mul (h_along hr a w)).add ((yaw_along a w).mul (k_along hr a w))
  apply (v.mul d).changeRate
  unfold driftThree driftN
  ring

end
end Examples.Unicycle
