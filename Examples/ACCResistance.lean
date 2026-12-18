module

public import Examples.AdaptiveCruiseControl
public import ILeanSafeAutonomyCBF.Feasibility.SecondOrder
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Example 4.3: ACC with resistance and a force input, equations (4.2)–(4.6)

The literal sign law jumps at rest. We use a smooth extension of the
positive-speed branch as the control-affine system and identify its equations
and row with the printed model only at positive speeds. This is a pointwise
calculation. No trajectory is assumed to remain on that branch.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance

@[expose] public noncomputable section

/-- Physical data of Example 4.3. The scalar input has units of force. -/
structure Model where
  mass : ℝ
  vp : ℝ
  l₀ : ℝ
  gravity : ℝ
  cd : ℝ
  ca : ℝ
  f₀ : ℝ
  f₁ : ℝ
  f₂ : ℝ
  mass_pos : 0 < mass
  lead_nonneg : 0 ≤ vp
  distance_pos : 0 < l₀
  gravity_pos : 0 < gravity
  cd_pos : 0 < cd
  ca_pos : 0 < ca
  coulomb_pos : 0 < f₀
  viscous_pos : 0 < f₁
  drag_pos : 0 < f₂

/-- Identity gains weighted independently at the two steps. -/
def gains (p₁ p₂ : ℝ) :=
  penaltyGain (fun i ↦ if i = 0 then p₁ else p₂) (fun _ ↦ id)

namespace Model

variable (A : Model)

/-- The literal resistance in (4.2), with sign zero at rest. -/
def resistance (v : ℝ) := A.f₀ * Real.sign v + A.f₁ * v + A.f₂ * v ^ 2

/-- Smooth extension of the resistance law from v > 0. -/
def movingResistance (v : ℝ) := A.f₀ + A.f₁ * v + A.f₂ * v ^ 2

theorem moving_eq {v : ℝ} (hv : 0 < v) : A.movingResistance v = A.resistance v := by
  simp [movingResistance, resistance, Real.sign_of_pos hv]

/-- Neither the sign convention at zero nor the positive-speed limit is implicit. -/
theorem resistance_at_rest :
    A.resistance 0 = 0 ∧ Tendsto A.resistance (𝓝[>] 0) (𝓝 A.f₀) := by
  have hc : Continuous A.movingResistance := by unfold movingResistance; fun_prop
  have h : Tendsto A.movingResistance (𝓝[>] 0) (𝓝 A.f₀) := by
    simpa [movingResistance] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine ⟨by simp [resistance], h.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact A.moving_eq hv

/-- The literal drift cannot satisfy the library's ambient Lipschitz assumption.
Already the speed component along the line z = 0 fails continuity from the right. -/
theorem literal_drift_not_locallyLipschitz :
    ¬ LocallyLipschitz (fun x : ℝ × ℝ ↦ (-A.resistance x.1 / A.mass, rel A.vp x)) := by
  intro h
  have hc : Continuous (fun v ↦ -A.resistance v / A.mass) :=
    (h.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))).fst
  have he := tendsto_nhds_unique (A.resistance_at_rest.2.neg.div_const A.mass)
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact (div_ne_zero (neg_ne_zero.mpr A.coulomb_pos.ne') A.mass_pos.ne')
    (by simpa [A.resistance_at_rest.1] using he)

/-- Lower and upper forces of (4.3). -/
def lower := -A.cd * A.mass * A.gravity
def upper := A.ca * A.mass * A.gravity

theorem ordered : A.lower ≤ A.upper := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((neg_nonpos.mpr A.cd_pos.le).trans A.ca_pos.le) A.mass_pos.le) A.gravity_pos.le

/-- Equation (4.2) on the moving branch, with the exact force limits (4.3). -/
def system : ControlAffineSystem (ℝ × ℝ) ℝ where
  f x := (-A.movingResistance x.1 / A.mass, rel A.vp x)
  g _ := A.mass⁻¹ • ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc A.lower A.upper
  closed_inputs := isClosed_Icc
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    unfold movingResistance rel
    simp only [div_eq_mul_inv]
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- Acceleration in the printed dynamics and the integrand after (4.5). -/
def acceleration (v u : ℝ) := (u - A.resistance v) / A.mass
def effort (v u : ℝ) := (A.acceleration v u) ^ 2

variable {x : ℝ × ℝ}

theorem dynamics (hv : 0 < x.1) (u : ℝ) :
    A.system.f x + A.system.g x u = (A.acceleration x.1 u, rel A.vp x) := by
  simp [system, A.moving_eq hv, acceleration, div_eq_mul_inv]
  ring

theorem effort_eq (hv : 0 < x.1) (u : ℝ) :
    A.effort x.1 u = ((A.system.f x + A.system.g x u).1) ^ 2 := by
  rw [A.dynamics hv]
  rfl

/-- Equation (4.4) uses the same gap as the acceleration model. -/
theorem distance : x ∈ safeSet (gap A.l₀) ↔ A.l₀ ≤ x.2 := sub_nonneg

theorem lieF_gap : A.system.lieF (gap A.l₀) = rel A.vp := by
  funext y
  unfold gap
  rw [lieF, fderiv_sub_const, fderiv_snd]
  rfl

theorem lieG_gap (x : ℝ × ℝ) : A.system.lieG (gap A.l₀) x = 0 := by
  unfold gap
  apply ContinuousLinearMap.ext
  intro u
  simp [lieG, fderiv_sub_const, fderiv_snd, system]

theorem lieF_rel (hv : 0 < x.1) :
    A.system.lieF (rel A.vp) x = A.resistance x.1 / A.mass := by
  unfold rel
  simp [lieF, fderiv_const_sub, fderiv_fst, system, A.moving_eq hv, neg_div]

theorem lieG_rel (x : ℝ × ℝ) (u : ℝ) :
    A.system.lieG (rel A.vp) x u = -(u / A.mass) := by
  unfold rel
  simp [lieG, fderiv_const_sub, fderiv_fst, system, div_eq_mul_inv, mul_comm]

/-- Relative degree for the smooth extension. -/
theorem degree : A.system.HasRelativeDegreeOn (gap A.l₀) univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi y _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.sub_const _
    · change DifferentiableAt ℝ (A.system.lieF (gap A.l₀)) y
      rw [A.lieF_gap]
      exact differentiableAt_fst.const_sub _
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact fun y _ ↦ A.lieG_gap y
  · intro y _
    change A.system.lieG (A.system.lieF (gap A.l₀)) y ≠ 0
    rw [A.lieF_gap]
    intro he
    exact neg_ne_zero.mpr (div_ne_zero one_ne_zero A.mass_pos.ne')
      ((A.lieG_rel y 1).symm.trans (DFunLike.congr_fun he 1))

variable (p₁ p₂ t : ℝ)

theorem region_iff :
    x ∈ A.system.hocbfRegion (output A.l₀) (gains p₁ p₂) 2 t ↔
      0 ≤ gap A.l₀ x ∧ 0 ≤ rel A.vp x + p₁ * gap A.l₀ x := by
  rw [output, gains, mem_linear_penalty_region_iff, A.lieF_gap]
  rfl

/-- Right-hand side in acceleration units in (4.6). -/
def cap (x : ℝ × ℝ) :=
  A.resistance x.1 / A.mass + (p₁ + p₂) * rel A.vp x + p₁ * p₂ * gap A.l₀ x

/-- Equation (4.5), including both the recursive and printed rows. -/
theorem values (hv : 0 < x.1) (u : ℝ) :
    A.system.hocbfValue (output A.l₀) (gains p₁ p₂) 2 (t, x) u =
      A.cap p₁ p₂ x - u / A.mass ∧
    A.system.bookValue (output A.l₀) (gains p₁ p₂) 2 (t, x) u =
      A.cap p₁ p₂ x - u / A.mass := by
  let p : ℕ → ℝ := fun i ↦ if i = 0 then p₁ else p₂
  obtain ⟨hr, hb⟩ := linear_penalty_values A.degree (mem_univ x) p t u
  unfold output gains
  rw [bookValue_autonomous _ _ _ (by decide), hr, hb]
  simp only [iteratedLieF_succ, iteratedLieF_zero, A.lieF_gap, A.lieF_rel hv,
    A.lieG_rel, p, cap, ite_true, ite_false, Nat.one_ne_zero]
  constructor <;> ring

/-- Equation (4.6) compares two accelerations. -/
theorem acceleration_iff (hv : 0 < x.1) (u : ℝ) :
    0 ≤ A.system.hocbfValue (output A.l₀) (gains p₁ p₂) 2 (t, x) u ↔
      u / A.mass ≤ A.cap p₁ p₂ x := by
  rw [(A.values p₁ p₂ t hv u).1, sub_nonneg]

/-- Equation (4.6) cuts the admissible force interval at mass times the cap. -/
theorem inputs (hv : 0 < x.1) :
    A.system.hocbfInputs (output A.l₀) (gains p₁ p₂) 2 (t, x) =
      Icc A.lower (min A.upper (A.mass * A.cap p₁ p₂ x)) := by
  ext u
  rw [mem_hocbfInputs_iff, A.acceleration_iff p₁ p₂ t hv u, div_le_iff₀ A.mass_pos,
    mul_comm _ A.mass, mem_Icc, le_min_iff]
  change ((_ ∧ _) ∧ _) ↔ _
  exact and_assoc

/-- The acceleration threshold is −cd g. Equality still allows maximal braking. -/
theorem feasible_iff (hv : 0 < x.1) :
    (A.system.hocbfInputs (output A.l₀) (gains p₁ p₂) 2 (t, x)).Nonempty ↔
      -A.cd * A.gravity ≤ A.cap p₁ p₂ x := by
  rw [A.inputs p₁ p₂ t hv, nonempty_Icc, le_min_iff, and_iff_right A.ordered]
  unfold lower
  rw [mul_right_comm, mul_comm A.mass, mul_le_mul_iff_left₀ A.mass_pos]

/-- The force interval and threshold also apply to the original printed row. -/
theorem inputs_eq (hv : 0 < x.1) :
    A.system.bookInputs (output A.l₀) (gains p₁ p₂) 2 (t, x) =
      A.system.hocbfInputs (output A.l₀) (gains p₁ p₂) 2 (t, x) := by
  refine bookInputs_eq_hocbfInputs_of_eq fun u _ ↦ ?_
  obtain ⟨hr, hb⟩ := A.values p₁ p₂ t hv u
  exact hb.trans hr.symm

end Model

end

end Examples.ACCResistance
