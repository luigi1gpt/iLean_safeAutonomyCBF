module

public import ILeanSafeAutonomyCBF.EventDriven.Program
public import ILeanSafeAutonomyCBF.CLF.Relaxed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# The model derivative in (7.8)

The algebraic row of an event program is defined for any norm. Interpreting
it along the model requires differentiability at the visited states. The
state and physical input norms play independent roles in the CLF and cost.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

namespace EventDriven

/-- Squared distance from the fixed model target in (7.8). -/
def trackingSq {E : Type*} [NormedAddCommGroup E] (K z : E) : ℝ := ‖z - K‖ ^ 2

/-- The inner product gives smoothness even when the model reaches the target. -/
theorem trackingSq_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E) : ContDiff ℝ 1 (trackingSq K) := by
  have he : ContDiff ℝ 1 (fun z : E ↦ z - K) := contDiff_id.sub contDiff_const
  rw [show trackingSq K = fun z ↦ innerSL ℝ (z - K) (z - K) from
    funext fun z ↦ (real_inner_self_eq_norm_sq (z - K)).symm]
  exact ((innerSL ℝ (E := E)).contDiff.comp he).clm_apply he

end EventDriven

open EventDriven ModelMatching

namespace ModelMatching.IsJointRunOn

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : E → U → E} {u : ℝ → U} {x y : ℝ → E} {I : Set ℝ} {t : ℝ}

section Normed

variable [NormedSpace ℝ E] {A : ControlAffineSystem E U} {V : E → ℝ}

/-- Chain rule at one visited model state. No descent inequality is assumed. -/
theorem hasDerivWithinAt_model (run : IsJointRunOn F A u x y I) (ht : t ∈ I)
    (hV : DifferentiableAt ℝ V (y t)) :
    HasDerivWithinAt (V ∘ y) (A.lieF V (y t) + A.lieG V (y t) (u t)) I t := by
  have h := hV.hasFDerivAt.comp_hasDerivWithinAt t (run.model t ht)
  rw [ControlAffineSystem.closedLoop, map_add] at h
  exact h

/-- The model's algebraic CLF value at a time where the derivative is unique. -/
theorem clfValue_eq_derivWithin (run : IsJointRunOn F A u x y I) (ht : t ∈ I)
    (hd : UniqueDiffWithinAt ℝ I t) (hV : DifferentiableAt ℝ V (y t)) (ε : ℝ) :
    A.clfValue V ε (y t) (u t) = derivWithin (V ∘ y) I t + ε * V (y t) := by
  rw [(run.hasDerivWithinAt_model ht hV).derivWithin hd]
  rfl

/-- Pointwise (7.8) for a candidate differentiable at the current model state. -/
theorem relaxed_iff_of_differentiableAt (run : IsJointRunOn F A u x y I) (ht : t ∈ I)
    (hd : UniqueDiffWithinAt ℝ I t) (hV : DifferentiableAt ℝ V (y t)) (ε d : ℝ) :
    A.clfValue V ε (y t) (u t) ≤ d ↔ derivWithin (V ∘ y) I t + ε * V (y t) ≤ d := by
  rw [run.clfValue_eq_derivWithin ht hd hV]

end Normed

/-- For a real inner product state space the squared tracking error qualifies
at every model state, independently of the norm chosen for the controls. -/
theorem relaxed_iff_inner [InnerProductSpace ℝ E] {A : ControlAffineSystem E U}
    (run : IsJointRunOn F A u x y I) (ht : t ∈ I) (hd : UniqueDiffWithinAt ℝ I t)
    (K : E) (ε d : ℝ) :
    A.clfValue (trackingSq K) ε (y t) (u t) ≤ d ↔
      derivWithin (trackingSq K ∘ y) I t + ε * trackingSq K (y t) ≤ d :=
  run.relaxed_iff_of_differentiableAt ht hd
    ((trackingSq_contDiff K).differentiable one_ne_zero _) ε d

end ModelMatching.IsJointRunOn

namespace EventDriven.Program

variable {E U κ : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U] [Fintype κ]
  {F : E → U → E} {T : ℝ} {x₀ : E} {x y : ℝ → E} {u : κ → ℝ} {δ : ℝ → ℝ}

section State

variable [NormedSpace ℝ U]

section Normed

variable [NormedSpace ℝ E] (Q : Program E U κ)

/-- At the decision time the input is already admissible by the joint run.
Only the starting state needs a differentiability certificate. -/
theorem feasible_iff_deriv_of_differentiableAt (hT : 0 < T) (hy : y 0 = Q.y)
    (run : IsJointRunOn F Q.model (fun _ ↦ command Q.dir u) x y (Icc 0 T))
    (hV : DifferentiableAt ℝ (trackingSq Q.target) (y 0)) (d : ℝ) :
    Q.point.Feasible (u, d) ↔ 0 ≤ Q.R.row u ∧
      derivWithin (trackingSq Q.target ∘ y) (Icc 0 T) 0 + Q.ε * trackingSq Q.target (y 0) ≤ d := by
  have ht : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  rw [Q.feasible_iff, ← hy, and_iff_right (run.admissible 0 ht),
    ← run.relaxed_iff_of_differentiableAt ht (uniqueDiffOn_Icc hT 0 ht) hV]
  rfl

/-- For a fixed run, feasibility on the closed hold uses both one-sided
endpoints. The tracking function need only be differentiable along this run. -/
theorem feasibleOn_iff_deriv_of_differentiableAt (hT : 0 < T) (hx : x 0 = x₀) (hy : y 0 = Q.y)
    (run : IsJointRunOn F Q.model (fun _ ↦ command Q.dir u) x y (Icc 0 T))
    (hV : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (trackingSq Q.target) (y t)) :
    Q.FeasibleOn T F x₀ x y u δ ↔ 0 ≤ Q.R.row u ∧
      ∀ t ∈ Icc 0 T, derivWithin (trackingSq Q.target ∘ y) (Icc 0 T) t +
        Q.ε * trackingSq Q.target (y t) ≤ δ t := by
  have eqn := fun t ht ↦ run.relaxed_iff_of_differentiableAt ht
    (uniqueDiffOn_Icc hT t ht) (hV t ht) Q.ε (δ t)
  exact ⟨fun h ↦ ⟨h.robust, fun t ht ↦ (eqn t ht).mp (h.relaxed t ht)⟩,
    fun h ↦ ⟨hT, hx, hy, run, h.1, fun t ht ↦ (eqn t ht).mpr (h.2 t ht)⟩⟩

end Normed

variable [InnerProductSpace ℝ E] (Q : Program E U κ)

/-- Decision-time version for an inner product state space. -/
theorem feasible_iff_deriv_inner (hT : 0 < T) (hy : y 0 = Q.y)
    (run : IsJointRunOn F Q.model (fun _ ↦ command Q.dir u) x y (Icc 0 T)) (d : ℝ) :
    Q.point.Feasible (u, d) ↔ 0 ≤ Q.R.row u ∧
      derivWithin (trackingSq Q.target ∘ y) (Icc 0 T) 0 + Q.ε * trackingSq Q.target (y 0) ≤ d :=
  Q.feasible_iff_deriv_of_differentiableAt hT hy run
    ((trackingSq_contDiff Q.target).differentiable one_ne_zero _) d

/-- Closed-hold version for an inner product state space. -/
theorem feasibleOn_iff_deriv_inner (hT : 0 < T) (hx : x 0 = x₀) (hy : y 0 = Q.y)
    (run : IsJointRunOn F Q.model (fun _ ↦ command Q.dir u) x y (Icc 0 T)) :
    Q.FeasibleOn T F x₀ x y u δ ↔ 0 ≤ Q.R.row u ∧
      ∀ t ∈ Icc 0 T, derivWithin (trackingSq Q.target ∘ y) (Icc 0 T) t +
        Q.ε * trackingSq Q.target (y t) ≤ δ t :=
  Q.feasibleOn_iff_deriv_of_differentiableAt hT hx hy run
    (fun _ _ ↦ (trackingSq_contDiff Q.target).differentiable one_ne_zero _)

/-- Reuse the Chapter 2 relaxed descent estimates on the model trajectory. -/
theorem FeasibleOn.model_relaxedAlong {Q : Program E U κ} (h : Q.FeasibleOn T F x₀ x y u δ) :
    Q.model.RelaxedAlong (trackingSq Q.target) Q.ε (fun _ ↦ command Q.dir u) y δ (Icc 0 T) :=
  ⟨trackingSq_contDiff Q.target, Q.ε_pos, h.run.model, h.run.admissible, h.relaxed⟩

end State

/-- Quadraticity of the cost only uses an inner product on the physical
input space. The coordinate map may be redundant or rank deficient. -/
theorem quadratic_cost_inner [NormedSpace ℝ E] [InnerProductSpace ℝ U] (Q : Program E U κ) :
    IsQuadraticObjective Q.point.cost := by
  apply Q.point.quadratic_cost
  let L : (κ → ℝ) →L[ℝ] U :=
    ∑ i, (ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ).smulRight (Q.dir i)
  have hL (v : κ → ℝ) : L v = command Q.dir v := by
    simp [L, sum_apply, command]
  obtain ⟨B, a, c, h⟩ := isQuadraticObjective_norm_sq (X := U)
  refine ⟨B.bilinearComp L L, a.comp L, c, fun v ↦ ?_⟩
  change ‖command Q.dir v‖ ^ 2 = B (L v) (L v) + a (L v) + c
  rw [hL]
  exact h _

/-- Adding sign auxiliaries preserves the quadratic objective. It need not
be strictly convex in these unused coordinates. -/
theorem lifted_quadratic_cost_inner [NormedSpace ℝ E] [InnerProductSpace ℝ U]
    (Q : Program E U κ) : IsQuadraticObjective Q.lifted.cost := by
  let X := κ → ℝ
  let L := ((ContinuousLinearMap.fst ℝ X X).comp (ContinuousLinearMap.fst ℝ (X × X) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (X × X) ℝ)
  obtain ⟨B, a, c, h⟩ := Q.quadratic_cost_inner
  exact ⟨B.bilinearComp L L, a.comp L, c, fun w ↦ h (L w)⟩

end EventDriven.Program

end SafeAutonomyCBF
