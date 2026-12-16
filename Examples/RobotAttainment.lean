module

public import Examples.RobotQP
public import Examples.RobotCost
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry
import ILeanSafeAutonomyCBF.Optimization.QuadraticCost
import Mathlib.Tactic.Ring
/-! # Section 3.5. Existence at a fixed state of the robot

The fixed domains are unbounded, but hard rows bound the steering and
force or force rate. The scalar slack need not be bounded. The finite
horizon cost is not used as an instantaneous objective.
-/

open Set SafeAutonomyCBF Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

abbrev OrdinaryRows := Option (Option ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)))
abbrev IntegralRows := Option (Option ((Unit × Bool) ⊕ ((Bool ⊕ Bool) ⊕ Bool)))

variable (t : ℝ) (soft : AffineConstraint Input) (effort : Input → ℝ)

theorem ordinary_finite (z : State) (he : IsQuadraticObjective effort) :
    (ordinaryQP t z soft effort).IsQuadraticProgram OrdinaryRows := by
  unfold ordinaryQP ControlAffineSystem.hocbfQP
  exact BarrierQP.isQP_univ rfl he

theorem integral_finite (y : Aug) (he : IsQuadraticObjective effort) :
    (integralQP t y soft effort).IsQuadraticProgram IntegralRows := by
  unfold integralQP IntegralExtension.ihocbfQP ControlAffineSystem.hocbfQP
  exact BarrierQP.isQP_univ univ_prod_univ he

variable {z : State}

theorem ordinary_compact (hr : radius z ≠ 0) :
    IsCompact (ordinaryQP t z soft effort).hard := by
  have h : IsCompact (Icc (-angularMax) angularMax ×ˢ Icc (-forceMax) forceMax) :=
    isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · unfold ordinaryQP ControlAffineSystem.hocbfQP
    exact BarrierQP.isClosed_hard (sys mass).closed_inputs
  · rintro ⟨w, s⟩ hu
    obtain ⟨δ, hδ⟩ := ((ordinaryQP t z soft effort).exists_slack_iff _).mpr hu
    rw [ordinary_iff t soft effort hr] at hδ
    exact hδ.2.1

theorem integral_compact (s : ℝ) (hr : radius z ≠ 0) :
    IsCompact (integralQP t (z, s) soft effort).hard := by
  have h : IsCompact (Icc (-angularMax) angularMax ×ˢ Icc (-forceMax - s) (forceMax - s)) :=
    isCompact_Icc.prod isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · unfold integralQP IntegralExtension.ihocbfQP ControlAffineSystem.hocbfQP
    exact BarrierQP.isClosed_hard (extension mass (-forceMax) forceMax).system.closed_inputs
  · rintro ⟨w, ν⟩ hu
    obtain ⟨δ, hδ⟩ := ((integralQP t (z, s) soft effort).exists_slack_iff _).mpr hu
    rw [integral_iff t soft effort hr] at hδ
    exact ⟨hδ.2.2.1, hδ.1⟩

theorem ordinary_hasOptimum (hr : radius z ≠ 0) (hf : (ordinaryQP t z soft effort).IsFeasible)
    (he : Continuous effort) : (ordinaryQP t z soft effort).HasOptimum := by
  unfold ordinaryQP ControlAffineSystem.hocbfQP
  exact BarrierQP.hasOptimum_of_compact_hard (ordinary_compact t soft effort hr) hf he

theorem integral_hasOptimum (s : ℝ) (hr : radius z ≠ 0)
    (hf : (integralQP t (z, s) soft effort).IsFeasible) (he : Continuous effort) :
    (integralQP t (z, s) soft effort).HasOptimum := by
  unfold integralQP IntegralExtension.ihocbfQP ControlAffineSystem.hocbfQP
  exact BarrierQP.hasOptimum_of_compact_hard (integral_compact t soft effort s hr) hf he

/-- The squared Euclidean decision cost acts on two scalar components. -/
theorem rateEffort_strict : StrictConvexOn ℝ univ rateEffort := by
  have h : rateEffort = fun w : Input ↦ ‖w.1‖ ^ 2 + 1 * w.2 ^ 2 := by
    funext w
    simp [rateEffort, Real.norm_eq_abs, sq_abs]
  rw [h]
  exact strictConvexOn_quadraticCost zero_lt_one

/-- Initially, either physical force or force-rate regularization gives a
unique decision in its respective formulation, for any affine soft row. -/
theorem initial_unique :
    (ordinaryQP t initial soft rateEffort).HasUniqueOptimum ∧
    (integralQP t initialAug soft rateEffort).HasUniqueOptimum := by
  have hc : Continuous rateEffort := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  obtain ⟨ho, hi⟩ := initial_turn t soft rateEffort
  constructor
  · unfold ordinaryQP ControlAffineSystem.hocbfQP
    exact BarrierQP.hasUniqueOptimum_of_compact_hard
      (ordinary_compact t soft rateEffort noncentral) ⟨_, ho⟩ hc rateEffort_strict zero_lt_one
  · have hs : StrictConvexOn ℝ (extension mass (-forceMax) forceMax).system.inputs rateEffort := by
      rw [system_eq]
      exact rateEffort_strict
    unfold integralQP IntegralExtension.ihocbfQP ControlAffineSystem.hocbfQP
    exact BarrierQP.hasUniqueOptimum_of_compact_hard
      (integral_compact t soft rateEffort 0 noncentral) ⟨_, hi⟩ hc hs zero_lt_one

/-- A positive hold length makes the exact physical effort strictly convex
in both decision components, even without an extra penalty on force rate. -/
theorem holdEffort_strict {h : ℝ} (hh : 0 < h) (s : ℝ) :
    StrictConvexOn ℝ univ (holdEffort h s) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hne a b ha hb hab
  have gap : a • holdEffort h s x + b • holdEffort h s y =
      holdEffort h s (a • x + b • y) + a * b *
        (h * (x.1 - y.1) ^ 2 + (h ^ 3 / 3) * (x.2 - y.2) ^ 2) := by
    have h₁ : (a • x + b • y).1 = a * x.1 + b * y.1 := rfl
    have h₂ : (a • x + b • y).2 = a * x.2 + b * y.2 := rfl
    simp only [holdEffort, h₁, h₂, smul_eq_mul]
    obtain rfl := eq_sub_of_add_eq hab
    ring
  rw [gap]
  have hp : 0 < h ^ 3 / 3 := div_pos (pow_pos hh _) zero_lt_three
  refine lt_add_of_pos_right _ (mul_pos (mul_pos ha hb) ?_)
  by_cases h₁ : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := fun hxy ↦ hne (Prod.ext h₁ hxy)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hh.le (sq_nonneg _))
      (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h₂)))
  · exact add_pos_of_pos_of_nonneg (mul_pos hh (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)))
      (mul_nonneg hp.le (sq_nonneg _))

/-- This uniqueness statement concerns one hold and its soft-row penalty.
It does not include the terminal distance of the finite-horizon problem. -/
theorem integral_hold_unique {h : ℝ} (hh : 0 < h) (s : ℝ) (hr : radius z ≠ 0)
    (hf : (integralQP t (z, s) soft (holdEffort h s)).IsFeasible) :
    (integralQP t (z, s) soft (holdEffort h s)).HasUniqueOptimum := by
  have hc : Continuous (holdEffort h s) := by
    unfold holdEffort
    fun_prop
  have hs : StrictConvexOn ℝ (extension mass (-forceMax) forceMax).system.inputs
      (holdEffort h s) := by
    rw [system_eq]
    exact holdEffort_strict hh s
  unfold integralQP IntegralExtension.ihocbfQP ControlAffineSystem.hocbfQP
  exact BarrierQP.hasUniqueOptimum_of_compact_hard
    (integral_compact t soft (holdEffort h s) s hr) hf hc hs zero_lt_one

end
end Examples.Robot
