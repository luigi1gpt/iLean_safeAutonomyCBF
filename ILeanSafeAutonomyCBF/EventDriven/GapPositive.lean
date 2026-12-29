module

public import ILeanSafeAutonomyCBF.EventDriven.GapHold
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # The strictly positive speed regime in §7.3

The independent box constrains the model speed. Its lower face controls
the sign in the robust minimization. For the physical speed one must
add information about tracking or about the actual acceleration.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

variable {A : Model} {B : Box} {x : ℝ → Reading} {T : Set ℝ} {t a b u : ℝ}

theorem Box.positive_iff (B : Box) : (∀ v ∈ B.speeds, 0 < v) ↔ 0 < B.v - B.sv := by
  constructor
  · exact fun h ↦ h _ (left_mem_Icc.mpr (by linarith [B.radii.1]))
  · exact fun hp _ hv ↦ hp.trans_le hv.1

/-- With nonzero static friction, touching zero already invalidates
the positive-speed polynomial on the whole closed interval. -/
theorem signed_quadratic_iff {c₀ c₁ c₂ : ℝ} (hc : c₀ ≠ 0) (B : Box) :
    (∀ y ∈ B.speeds, c₀ * Real.sign y + c₁ * y + c₂ * y ^ 2 =
      c₀ + c₁ * y + c₂ * y ^ 2) ↔ 0 < B.v - B.sv := by
  rw [← B.positive_iff]
  constructor
  · intro h y hy
    have e := add_right_cancel (add_right_cancel (h y hy))
    rcases lt_trichotomy 0 y with hp | hz | hn
    · exact hp
    · rw [← hz, Real.sign_zero, mul_zero] at e
      exact (hc e.symm).elim
    · rw [Real.sign_of_neg hn] at e
      exact (hc (by linarith)).elim
  · intro hp y hy
    rw [Real.sign_of_pos (hp y hy), mul_one]

/-- The existing clipped-vertex certificate applies to the signed law
without requiring any polynomial identity outside this speed box. -/
theorem signed_quadratic_minimum {c₀ c₁ c₂ : ℝ} (hp : 0 < B.v - B.sv) (hc : 0 < c₂)
    (hf : ∀ y ∈ B.speeds, A.drag y = c₀ * Real.sign y + c₁ * y + c₂ * y ^ 2) :
    Minimum A B (min (B.v + B.sv) (max (B.v - B.sv) ((2 * A.mass - c₁) / (2 * c₂)))) := by
  refine quadratic_minimum (c₀ := c₀) hc (fun y hy ↦ ?_)
  rw [hf y hy, Real.sign_of_pos (B.positive_iff.mpr hp y hy), mul_one]

theorem Guard.model_speed_mem (g : Guard B x T) (ht : t ∈ T) : (x t).v ∈ B.speeds := by
  obtain ⟨hl, hr⟩ := abs_le.mp (g.contains ht).1
  exact ⟨by linarith, by linarith⟩

/-- A model trajectory computed using a smooth extension solves the
literal model too if the drags agree on the monitored interval. -/
theorem Follows.replace_drag (run : Follows A u x T) (g : Guard B x T)
    (drag : ℝ → ℝ) (he : ∀ y ∈ B.speeds, A.drag y = drag y) :
    Follows {A with drag := drag} u x T := by
  refine ⟨fun t ht ↦ ?_, run.distance, run.error, run.rate⟩
  simpa only [Model.speedDrift, he _ (g.model_speed_mem ht)] using run.speed t ht

/-- The distance error jet alone is not a bound on speed error. -/
theorem Guard.positive_speeds (g : Guard B x T) {v : ℝ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (margin : ε < B.v - B.sv) (err : ∀ s ∈ T, |v s - (x s).v| ≤ ε)
    (ht : t ∈ T) : 0 < (x t).v ∧ 0 < v t := by
  have hm := margin.trans_le (g.model_speed_mem ht).1
  exact ⟨hε.trans_lt hm, by linarith [(abs_le.mp (err t ht)).1]⟩

/-- Alternative certificate for an actual velocity trace. Derivatives
on the two sides of a switch need not agree. -/
theorem speed_floor {v dv : ℝ → ℝ} {D : ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt v (dv s) (Icc a b) s)
    (bound : ∀ s ∈ Icc a b, -D ≤ dv s) (ht : t ∈ Icc a b) :
    v a - D * (t - a) ≤ v t := by
  have h (s : ℝ) (hs : s ∈ Icc a b) :=
    (hd s hs).add ((hasDerivAt_id' s).const_mul D).hasDerivWithinAt
  have hm : MonotoneOn (fun s ↦ v s + D * s) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ dv s + D * 1) (convex_Icc a b)
      (fun s hs ↦ (h s hs).continuousWithinAt)
      (fun s hs ↦ (h s (interior_subset hs)).mono interior_subset) ?_
    exact fun s hs ↦ by linarith [bound s (interior_subset hs)]
  have hi := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  dsimp only at hi
  linarith

theorem speed_pos_of_deceleration {v dv : ℝ → ℝ} {D : ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt v (dv s) (Icc a b) s)
    (bound : ∀ s ∈ Icc a b, -D ≤ dv s) (hD : 0 ≤ D)
    (margin : D * (b - a) < v a) (ht : t ∈ Icc a b) : 0 < v t := by
  exact lt_of_lt_of_le (sub_pos.mpr ((mul_le_mul_of_nonneg_left
    (sub_le_sub_right ht.2 a) hD).trans_lt margin)) (speed_floor hd bound ht)

end SafeAutonomyCBF.EventDriven.Gap
