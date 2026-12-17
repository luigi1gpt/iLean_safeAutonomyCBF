module

public import Examples.RobotSteering
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! # Section 3.5. Symmetry of a straight robot trajectory

The pointwise optimization enforces zero angular acceleration on the
symmetry set under explicit soft-row and cost hypotheses. A separate
dynamics argument preserves the set on the whole closed hold, even when
the physical force changes during the hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

/-- Lateral displacement from the obstacle centre, heading and yaw rate vanish. -/
def Symmetric (z : State) : Prop := Y z = 0 ∧ angle z = 0 ∧ yaw z = 0

theorem initial_symmetric : Symmetric initial := ⟨rfl, rfl, rfl⟩

variable {z : State} {soft : AffineConstraint Input} {effort : Input → ℝ}
  {t w s ν δ : ℝ}

theorem Symmetric.ordinary_zero (hz : Symmetric z) (hr : radius z ≠ 0)
    (hs : soft.linear (1, 0) = 0) (he : PenalizesSteering effort)
    (ho : (ordinaryQP t z soft effort).IsOptimal ((w, s), δ)) : w = 0 :=
  ordinary_zero_steering hr (by norm_num [hz.2.2, yawMax]) hs he ho

/-- The steering coefficient also vanishes while moving along the symmetry axis. -/
theorem Symmetric.integral_zero (hz : Symmetric z) (hr : radius z ≠ 0)
    (hs : soft.linear (1, 0) = 0) (he : PenalizesSteering effort)
    (ho : (integralQP t (z, s) soft effort).IsOptimal ((w, ν), δ)) : w = 0 := by
  have hk : K z = 0 := by simp [K, Q, hz.1, hz.2.1]
  exact integral_zero_steering hr (by norm_num [hz.2.2, yawMax]) (by rw [hk, mul_zero]) hs he ho

variable {a b : ℝ} {x : ℝ → State} {u : Input}

private theorem stays_zero {f : ℝ → ℝ} (h₀ : f a = 0)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun _ ↦ 0) (C := 0)
    hd (fun _ _ ↦ norm_zero.le) t ht
  simpa only [h₀, sub_zero, zero_mul, norm_le_zero_iff] using h

private theorem transverse_derivatives {c : ℝ}
    (hd : HasDerivWithinAt x (flow (x t) c 0) (Icc a b) t) :
    HasDerivWithinAt (fun r ↦ yaw (x r)) 0 (Icc a b) t ∧
    HasDerivWithinAt (fun r ↦ angle (x r)) (yaw (x t)) (Icc a b) t ∧
    HasDerivWithinAt (fun r ↦ Y (x r)) (V (x t) * Real.sin (angle (x t))) (Icc a b) t := by
  have h₁ := (hasFDerivAt_snd (𝕜 := ℝ) (p := x t)).comp_hasDerivWithinAt t hd
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivWithinAt t h₁
  have h₃ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2.2)).comp_hasDerivWithinAt t h₂
  have hφ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x t).2.2.2)).comp_hasDerivWithinAt t h₃
  have hθ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x t).2.2.2)).comp_hasDerivWithinAt t h₃
  have hy := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x t).2)).comp_hasDerivWithinAt t h₁
  exact ⟨hφ, hθ, hy⟩

private theorem symmetric_flow {c : ℝ → ℝ} (h₀ : Symmetric (x a))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt x (flow (x t) (c t) 0) (Icc a b) t) :
    ∀ t ∈ Icc a b, Symmetric (x t) := by
  have h (t : ℝ) (ht : t ∈ Icc a b) := transverse_derivatives (hd t ht)
  have hφ := stays_zero (f := fun r ↦ yaw (x r)) (b := b) h₀.2.2 fun t ht ↦ (h t ht).1
  have hθ := stays_zero (f := fun r ↦ angle (x r)) (b := b) h₀.2.1 fun t ht ↦ by
    simpa only [hφ t ht] using (h t ht).2.1
  have hy := stays_zero (f := fun r ↦ Y (x r)) (b := b) h₀.1 fun t ht ↦ by
    simpa only [hθ t ht, Real.sin_zero, mul_zero] using (h t ht).2.2
  exact fun t ht ↦ ⟨hy t ht, hθ t ht, hφ t ht⟩

/-- One hold of the physical input. -/
theorem ordinary_segment
    (hx : IsSolutionOn ((sys mass).closedLoop (fun _ ↦ u)) x (Icc a b))
    (h₀ : Symmetric (x a)) (hu : u.1 = 0) : ∀ t ∈ Icc a b, Symmetric (x t) := by
  apply symmetric_flow (c := fun _ ↦ u.2 / mass) h₀
  intro t ht
  simpa only [closedLoop, dynamics, hu] using hx t ht

/-- One hold of the augmented input. The acceleration uses the evolving force. -/
theorem integral_segment {y : ℝ → Aug}
    (hy : IsSolutionOn ((augmented mass).closedLoop (fun _ ↦ u)) y (Icc a b))
    (h₀ : Symmetric (y a).1) (hu : u.1 = 0) : ∀ t ∈ Icc a b, Symmetric (y t).1 := by
  apply symmetric_flow (x := fun t ↦ (y t).1) (c := fun t ↦ (y t).2 / mass) h₀
  intro t ht
  have hd := hy t ht
  rw [closedLoop, augmented_dynamics, hu] at hd
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t hd

end
end Examples.Robot
