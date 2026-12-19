module

public import Examples.ACCCandidate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # Example 4.4: relative degree of the exact feasibility margin

The literal resistance law is signed. On the open positive-speed domain
the exact margin (4.29) agrees locally with a smooth extension. The term
dropped in (4.30) changes the input coefficient of the auxiliary row.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p q : ℝ) {x : ℝ × ℝ}

private theorem margin_moving (hv : 0 < x.1) :
    A.margin p q =ᶠ[𝓝 x] fun y ↦ A.mass⁻¹ * A.movingResistance y.1 + A.reduced p q y := by
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hv)] with y hy
  rw [A.moving_eq hy, inv_mul_eq_div, ← A.margin_sub_reduced p q, sub_add_cancel]

/-- Differentiability of the literal margin only requires a local speed condition. -/
theorem margin_smooth (hv : 0 < x.1) : ContDiffAt ℝ 1 (A.margin p q) x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (A.margin_moving p q hv)
  unfold movingResistance reduced gap rel
  fun_prop

/-- The derivative of the drag and viscous terms can cancel the gain sum. -/
theorem margin_input (hv : 0 < x.1) (u : ℝ) :
    A.system.lieG (A.margin p q) x u =
      ((A.f₁ + 2 * A.f₂ * x.1) / A.mass - (p + q)) * (u / A.mass) := by
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := x)
  have hr := (((hd.const_mul A.f₁).const_add A.f₀).add
    ((hd.pow 2).const_mul A.f₂)).const_mul A.mass⁻¹
  have hb := ((((hd.const_sub A.vp).const_mul (p + q)).add
    ((hasFDerivAt_snd.sub_const A.l₀).const_mul (p * q))).add_const (A.cd * A.gravity))
  rw [lieG, ((hr.add hb).congr_of_eventuallyEq (A.margin_moving p q hv)).fderiv]
  simp [system, two_smul]
  ring

theorem margin_degenerate (hv : 0 < x.1) :
    A.system.lieG (A.margin p q) x = 0 ↔ (A.f₁ + 2 * A.f₂ * x.1) / A.mass = p + q := by
  constructor
  · intro he
    have h := DFunLike.congr_fun he 1
    simpa [A.margin_input p q hv, A.mass_pos.ne', sub_eq_zero] using h
  · intro he
    apply ContinuousLinearMap.ext
    intro u
    simp [A.margin_input p q hv, he]

/-- The domain must be nonempty and avoid every cancellation speed. -/
theorem margin_degree_iff {X : Set (ℝ × ℝ)} (hv : ∀ y ∈ X, 0 < y.1) :
    A.system.HasRelativeDegreeOn (A.margin p q) X 1 ↔
      X.Nonempty ∧ ∀ y ∈ X, (A.f₁ + 2 * A.f₂ * y.1) / A.mass ≠ p + q := by
  rw [hasRelativeDegreeOn_one_iff,
    and_iff_right (show ∀ y ∈ X, DifferentiableAt ℝ (A.margin p q) y from
      fun y hy ↦ (A.margin_smooth p q (hv y hy)).differentiableAt_one)]
  exact and_congr_right fun _ ↦ forall_congr' fun y ↦ forall_congr' fun hy ↦
    not_congr (A.margin_degenerate p q (hv y hy))

/-- Transfer the input derivative to the exact high-order library interface
using equality throughout a neighbourhood, not just at the evaluation point. -/
theorem high_margin_input (hv : 0 < x.1) :
    A.system.lieG (A.system.highFeasibilityBarrier (gap A.l₀) (gains p q) 1 A.lower) x =
      A.system.lieG (A.margin p q) x := by
  have he : A.margin p q =ᶠ[𝓝 x]
      A.system.highFeasibilityBarrier (gap A.l₀) (gains p q) 1 A.lower :=
    (continuousAt_fst.eventually (lt_mem_nhds hv)).mono fun _ hy ↦ A.margin_eq p q hy
  rw [lieG, lieG, he.fderiv_eq]

/-- Force dependence of the exact residual (4.26), before any rescaling. -/
theorem high_residual_diff (hv : 0 < x.1) (α : ℝ → ℝ) (u v : ℝ) :
    A.system.highFeasibilityResidual (gap A.l₀) (gains p q) 1 A.lower α x u -
      A.system.highFeasibilityResidual (gap A.l₀) (gains p q) 1 A.lower α x v =
      ((A.f₁ + 2 * A.f₂ * x.1) / A.mass - (p + q) + 1) * ((u - v) / A.mass) := by
  have hg := A.high_margin_input p q hv
  unfold highFeasibilityBarrier at hg
  simp only [highFeasibilityResidual, feasibilityResidual, cbfValue, hg, A.margin_input p q hv,
    A.lieG_first]
  ring

/-- Even when only legal forces are compared, (4.26) is state-only at a
positive-speed point exactly when the two control coefficients coincide. -/
theorem high_residual_independent_iff (hv : 0 < x.1) (α : ℝ → ℝ) :
    (∀ u ∈ A.system.inputs, ∀ v ∈ A.system.inputs,
      A.system.highFeasibilityResidual (gap A.l₀) (gains p q) 1 A.lower α x u =
        A.system.highFeasibilityResidual (gap A.l₀) (gains p q) 1 A.lower α x v) ↔
      (A.f₁ + 2 * A.f₂ * x.1) / A.mass - (p + q) = -1 := by
  constructor
  · intro h
    have hu : 0 < A.upper := mul_pos (mul_pos A.ca_pos A.mass_pos) A.gravity_pos
    have hl : A.lower < 0 := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos A.cd_pos) A.mass_pos) A.gravity_pos
    have he := sub_eq_zero.mpr (h A.upper ⟨A.ordered, le_rfl⟩ 0 ⟨hl.le, hu.le⟩)
    rw [A.high_residual_diff p q hv, sub_zero] at he
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp he).resolve_right (div_pos hu A.mass_pos).ne')
  · intro h u _ v _
    rw [← sub_eq_zero, A.high_residual_diff p q hv, h, neg_add_cancel, zero_mul]

end

end Examples.ACCResistance.Model
