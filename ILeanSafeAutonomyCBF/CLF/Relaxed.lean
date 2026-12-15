module

public import ILeanSafeAutonomyCBF.CLF.Basic
public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
public import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-! # Actual relaxed descent along a given trajectory

The time domain can be a finite horizon or an infinite ray. The candidate
needs no global CLF certificate once the actual descent inequality is known.
-/

@[expose] public section

open Set Filter Topology

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A solution, its chosen input and its scalar slack on the same time set. -/
structure RelaxedAlong (S : ControlAffineSystem E U) (V : E → ℝ) (c : ℝ)
    (k : ℝ × E → U) (x : ℝ → E) (δ : ℝ → ℝ) (I : Set ℝ) : Prop where
  smooth : ContDiff ℝ 1 V
  rate_pos : 0 < c
  solution : IsSolutionOn (S.closedLoop k) x I
  inputs : ∀ t ∈ I, k (t, x t) ∈ S.inputs
  descent : ∀ t ∈ I, S.clfValue V c (x t) (k (t, x t)) ≤ δ t

variable {S : ControlAffineSystem E U} {V : E → ℝ} {c c₁ c₂ : ℝ} {k : ℝ × E → U}
  {x : ℝ → E} {δ : ℝ → ℝ} {I : Set ℝ} {a t D : ℝ}

/-- Actual inputs satisfying the hard CLF row give the zero-slack instance. -/
theorem IsCLFWith.relaxedAlong_zero (h : S.IsCLFWith V c₁ c₂ c)
    (hx : IsSolutionOn (S.closedLoop k) x I)
    (hu : ∀ s ∈ I, k (s, x s) ∈ S.clfInputs V c (x s)) :
    S.RelaxedAlong V c k x 0 I :=
  ⟨h.smooth, h.c₃_pos, hx, fun s hs ↦ (hu s hs).1, fun s hs ↦ (hu s hs).2⟩

namespace RelaxedAlong

/-- Chain rule in the time domain, also valid with one-sided endpoint derivatives. -/
theorem hasDerivWithinAt (h : S.RelaxedAlong V c k x δ I) (ht : t ∈ I) :
    HasDerivWithinAt (V ∘ x) (S.lieF V (x t) + S.lieG V (x t) (k (t, x t))) I t := by
  have hd := (h.smooth.differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivWithinAt t
    (h.solution t ht)
  rw [closedLoop, map_add] at hd
  exact hd

/-- Restart the value estimate at any a. Only the slack on [a,t] is used. -/
theorem value_le (h : S.RelaxedAlong V c k x δ I)
    (ht : a ≤ t) (hI : Icc a t ⊆ I) (hδ : ∀ s ∈ Icc a t, δ s ≤ D) :
    V (x t) ≤ Real.exp (-c * (t - a)) * V (x a) + D / c * (1 - Real.exp (-c * (t - a))) :=
  relaxed_bound_of_deriv (v := V ∘ x)
    (v' := fun s ↦ S.lieF V (x s) + S.lieG V (x s) (k (s, x s))) h.rate_pos
    (fun _ hs ↦ (h.hasDerivWithinAt (hI hs)).mono hI)
    (fun s hs ↦ (h.descent s (hI hs)).trans (hδ s hs)) ht

/-- The zero-slack estimate of Theorem 2.2, also on finite intervals. -/
theorem value_le_exp (h : S.RelaxedAlong V c k x 0 I) (ht : a ≤ t) (hI : Icc a t ⊆ I) :
    V (x t) ≤ Real.exp (-c * (t - a)) * V (x a) := by
  simpa using h.value_le (D := 0) ht hI (fun _ _ ↦ le_rfl)

/-- Vanishing slack implies vanishing nonnegative value on a full time ray. -/
theorem tendsto_value_zero (h : S.RelaxedAlong V c k x δ (Ici a))
    (hn : ∀ s ≥ a, 0 ≤ V (x s)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun s ↦ V (x s)) atTop (𝓝 0) :=
  tendsto_zero_of_relaxed_deriv (a := a) (v := V ∘ x)
    (v' := fun s ↦ S.lieF V (x s) + S.lieG V (x s) (k (s, x s))) h.rate_pos
    (fun _ hs ↦ h.hasDerivWithinAt hs) h.descent hn hδ

end RelaxedAlong

end SafeAutonomyCBF.ControlAffineSystem
