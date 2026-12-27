module

import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
import ILeanSafeAutonomyCBF.OptimalControl.CBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Objective and model-side relaxed CLF in (7.7) and (7.8)

Only the cost and the model's CLF row come from Chapter 2 here. The plant is
allowed to be non-affine and its barrier constraint is a separate requirement.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.ControlAffineSystem

namespace EventObjectiveTests

noncomputable section

variable {E U ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι}

/-- For squared effort, (7.7) has exactly the cost and integrability domain
of (2.20). The algebraic specialization also holds at zero weight. -/
theorem objective (D : P.CBFData) (hsq : ∀ v : U, P.running ‖v‖ = ‖v‖ ^ 2)
    (u : ℝ → U) (δ : ℝ → ℝ) :
    D.cost u δ = (∫ t in (0 : ℝ)..P.T, ‖u t‖ ^ 2 + P.weight * δ t ^ 2) ∧
      (D.CostIntegrable u δ ↔
        IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2 + P.weight * δ t ^ 2) volume 0 P.T) := by
  simp only [OCP.CBFData.cost, OCP.CBFData.CostIntegrable, hsq, iff_self, and_self]

/-- The book's strictly positive weight makes a nonzero slack costly. -/
theorem penalty (hp : 0 < P.weight) (v : U) {d : ℝ} (hd : d ≠ 0) :
    ‖v‖ ^ 2 < ‖v‖ ^ 2 + P.weight * d ^ 2 :=
  lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_ne_zero hd))

def V (K z : E) : ℝ := ‖z - K‖ ^ 2

/-- The target-centered choice in (7.8) corresponds to the identity form. -/
theorem candidate (D : P.CBFData) (h : D.form = innerSL ℝ) :
    D.V = V P.target := by
  funext z
  rw [OCP.CBFData.V, h, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rfl

/-- The squared norm remains differentiable at the target itself. -/
theorem smooth (K : E) : ContDiff ℝ 1 (V K) := by
  have he : ContDiff ℝ 1 (fun z : E ↦ z - K) := contDiff_id.sub contDiff_const
  rw [show V K = fun z ↦ innerSL ℝ (z - K) (z - K) from
    funext fun z ↦ (real_inner_self_eq_norm_sq (z - K)).symm]
  exact ((innerSL ℝ (E := E)).contDiff.comp he).clm_apply he

/-- The derivative in (7.8) is taken along the model trajectory on the
current segment. This equivalence imposes no condition on the plant's CLF. -/
theorem relaxed_iff {F : E → U → E} {A : ControlAffineSystem E U}
    {u : ℝ → U} {x y : ℝ → E} {T : Set ℝ} {t : ℝ}
    (run : IsJointRunOn F A u x y T) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T)
    (K : E) (ε : ℝ) (δ : ℝ → ℝ) :
    A.clfValue (V K) ε (y t) (u t) ≤ δ t ↔
      derivWithin (V K ∘ y) T t + ε * V K (y t) ≤ δ t := by
  have hd := ((smooth K).differentiable one_ne_zero (y t)).hasFDerivAt
  rw [(hd.comp_hasDerivWithinAt t (run.model t ht)).derivWithin (hT t ht),
    closedLoop, map_add]
  rfl

end

end EventObjectiveTests
