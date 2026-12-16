module

public import Examples.RobotQP
public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

/-! # Section 3.5. Trajectory meaning of the additional hard rows

The two programs have different speed chains. The lifted program must start
inside the first speed levels as well as the physical speed and force limits.
The results require feasibility along the interval of an actual solution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

variable {a b : ℝ}

private theorem preserve {f d : ℝ → ℝ} {l h : ℝ} (h₀ : f a ∈ Icc l h)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hr : ∀ t ∈ Icc a b, d t + f t ∈ Icc l h) :
    ∀ t ∈ Icc a b, f t ∈ Icc l h := by
  intro t ht
  constructor
  · apply sub_nonneg.mp
    refine nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ f s - l) (dy := d)
      (sub_nonneg.mpr h₀.1) (fun s hs ↦ (hd s hs).sub_const l) ?_ t ht
    intro s hs hn
    linarith [(hr s hs).1]
  · apply sub_nonneg.mp
    refine nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ h - f s) (dy := fun s ↦ -d s)
      (sub_nonneg.mpr h₀.2) (fun s hs ↦ (hd s hs).const_sub h) ?_ t ht
    intro s hs hn
    linarith [(hr s hs).2]

private theorem coordinates {x : ℝ → State} {t c w : ℝ}
    (hx : HasDerivWithinAt x (flow (x t) c w) (Icc a b) t) :
    HasDerivWithinAt (fun s ↦ V (x s)) c (Icc a b) t ∧
    HasDerivWithinAt (fun s ↦ yaw (x s)) w (Icc a b) t := by
  have h₁ := (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hx
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivWithinAt t h₁
  have h₃ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2.2)).comp_hasDerivWithinAt t h₂
  have hv := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x t).2.2)).comp_hasDerivWithinAt t h₂
  have hw := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2.2.2)).comp_hasDerivWithinAt t h₃
  exact ⟨hv, hw⟩

variable {soft : ℝ → AffineConstraint Input} {effort : ℝ → Input → ℝ}
  {δ : ℝ → ℝ} {u : ℝ → Input}

/-- Any ordinary feasible execution preserves the speed and yaw-rate bounds. -/
theorem ordinary_limits {x : ℝ → State}
    (hx : IsSolutionOn ((sys mass).closedLoop (fun p ↦ u p.1)) x (Icc a b))
    (h₀ : stateLimits (x a))
    (hf : ∀ t ∈ Icc a b, (ordinaryQP t (x t) (soft t) (effort t)).Feasible (u t, δ t)) :
    ∀ t ∈ Icc a b, stateLimits (x t) ∧ inputLimits (u t) := by
  have der (t : ℝ) (ht : t ∈ Icc a b) := hx t ht
  simp only [closedLoop, dynamics] at der
  have rows (t : ℝ) (ht : t ∈ Icc a b) := (hocbfQP_feasible_iff.mp (hf t ht)).2.1
  have turn (t : ℝ) (ht : t ∈ Icc a b) :=
    (steering_iff (x t) (u t)).mp fun i ↦ rows t ht (.inl i)
  have hv := preserve (f := fun t ↦ V (x t)) (d := fun t ↦ (u t).2 / mass) h₀.1
    (fun t ht ↦ (coordinates (der t ht)).1) (fun t ht ↦
      (speedRows_iff (V (x t)) (u t)).mp fun i ↦ rows t ht (.inr (.inr i)))
  have hw := preserve (f := fun t ↦ yaw (x t)) (d := fun t ↦ (u t).1) h₀.2
    (fun t ht ↦ (coordinates (der t ht)).2) (fun t ht ↦ (turn t ht).2)
  intro t ht
  refine ⟨⟨hv t ht, hw t ht⟩, (turn t ht).1, ?_⟩
  have hs := (strip_iff (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 (-forceMax) forceMax (u t)).mp
    fun i ↦ rows t ht (.inr (.inl i))
  rw [add_zero] at hs
  exact hs

/-- The auxiliary rows constrain the force indirectly. The returned input
pair is the physical angular acceleration and force, not the force rate. -/
theorem integral_limits {y : ℝ → Aug}
    (hy : IsSolutionOn ((augmented mass).closedLoop (fun p ↦ u p.1)) y (Icc a b))
    (h₀ : stateLimits (y a).1) (hs : (y a).2 ∈ Icc (-forceMax) forceMax)
    (h₁ : (y a).2 / mass + V (y a).1 ∈ Icc 0 speedMax)
    (hf : ∀ t ∈ Icc a b, (integralQP t (y t) (soft t) (effort t)).Feasible (u t, δ t)) :
    ∀ t ∈ Icc a b, stateLimits (y t).1 ∧ inputLimits ((u t).1, (y t).2) ∧
      (y t).2 / mass + V (y t).1 ∈ Icc 0 speedMax := by
  have der (t : ℝ) (ht : t ∈ Icc a b) := hy t ht
  simp only [closedLoop, augmented_dynamics] at der
  have dx (t : ℝ) (ht : t ∈ Icc a b) :=
    coordinates (x := fun r ↦ (y r).1) (c := (y t).2 / mass) (w := (u t).1)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (der t ht))
  have ds (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r ↦ (y r).2) (u t).2 (Icc a b) t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (der t ht)
  have test (t : ℝ) (ht : t ∈ Icc a b) := IntegralExtension.ihocbfQP_feasible_iff.mp (hf t ht)
  have turn (t : ℝ) (ht : t ∈ Icc a b) :=
    (steering_iff (y t).1 (u t)).mp fun i ↦ (test t ht).2.1 (.inl i)
  have hw := preserve (f := fun t ↦ yaw (y t).1) (d := fun t ↦ (u t).1) h₀.2
    (fun t ht ↦ (dx t ht).2) (fun t ht ↦ (turn t ht).2)
  have hforce := preserve (f := fun t ↦ (y t).2) (d := fun t ↦ (u t).2) hs ds (by
    intro t ht
    have h : (u t).2 ∈ (Examples.IntegralBounds.bounds (-forceMax) forceMax).inputs
        Examples.IntegralBounds.integrator (t, (y t).2) := (test t ht).1.1.2
    rw [Examples.IntegralBounds.inputs, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le] at h
    exact h)
  have hlevel := preserve (f := fun t ↦ (y t).2 / mass + V (y t).1)
    (d := fun t ↦ (u t).2 / mass + (y t).2 / mass) h₁
    (fun t ht ↦ ((ds t ht).div_const mass).add (dx t ht).1) (by
      intro t ht
      have h := (speedRows_iff (2 * ((y t).2 / mass) + V (y t).1) (u t)).mp
        fun i ↦ (test t ht).2.1 (.inr i)
      simpa only [two_mul, add_assoc] using h)
  have hv := preserve (f := fun t ↦ V (y t).1) (d := fun t ↦ (y t).2 / mass) h₀.1
    (fun t ht ↦ (dx t ht).1) hlevel
  exact fun t ht ↦ ⟨⟨hv t ht, hw t ht⟩, ⟨(turn t ht).1, hforce t ht⟩, hlevel t ht⟩

end
end Examples.Robot
