module

public import Examples.RobotCost
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 3.5. A safe trajectory on the symmetry axis cannot reach the goal

The obstacle removes an open interval from the axis. A continuous trajectory
starting to its left stays on that side. This geometric argument requires
safety at all times, independently of the controller and its update rate.
-/

open Set Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

/-- Bounds in physical coordinates, including the Euclidean terminal distance. -/
def Separated (z : State) : Prop :=
  (position z).1 ≤ 35 ∧ 30 ≤ terminalDistance z ∧ position z ≠ target

variable {a b : ℝ} {x : ℝ → State}

/-- The two safe components of the axis meet neither each other nor the centre. -/
theorem left_of_obstacle (hc : ContinuousOn (fun t ↦ X (x t)) (Icc a b))
    (hstart : X (x a) ≤ -5) (haxis : ∀ t ∈ Icc a b, Y (x t) = 0)
    (hsafe : ∀ t ∈ Icc a b, 0 ≤ margin radiusBound (x t)) :
    ∀ t ∈ Icc a b, X (x t) ≤ -5 := by
  have hgap (s : ℝ) (hs : s ∈ Icc a b) : 5 ≤ |X (x s)| := by
    have h := sub_nonneg.mp (hsafe s hs)
    rw [radius, haxis s hs, zero_mul, add_zero, ← sq, Real.sqrt_sq_eq_abs] at h
    exact h
  intro t ht
  have hleft : X (x t) < 0 := by
    by_contra! h
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc le_rfl ht.2))
      (show (0 : ℝ) ∈ Icc (X (x a)) (X (x t)) from ⟨by linarith, h⟩)
    have hbad := hgap s ⟨hs.1, hs.2.trans ht.2⟩
    change X (x s) = 0 at he
    norm_num [he] at hbad
  have h := hgap t ht
  rw [abs_of_neg hleft] at h
  linarith

/-- Safety and axis preservation give a distance bound, without a claim
that the speed ever reaches zero or that a particular optimizer exists. -/
theorem target_separation (hc : ContinuousOn (fun t ↦ X (x t)) (Icc a b))
    (hstart : X (x a) ≤ -5) (haxis : ∀ t ∈ Icc a b, Y (x t) = 0)
    (hsafe : ∀ t ∈ Icc a b, 0 ≤ margin radiusBound (x t)) :
    ∀ t ∈ Icc a b, Separated (x t) := by
  intro t ht
  have hx : (position (x t)).1 ≤ 35 := by
    change X (x t) + 40 ≤ 35
    linarith [left_of_obstacle hc hstart haxis hsafe t ht]
  refine ⟨hx, ?_, ?_⟩
  · have hy : (position (x t)).2 = target.2 := by simp [position, centre, target, haxis t ht]
    rw [terminalDistance, hy, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.sqrt_sq_eq_abs, show target.1 = 65 by rfl, abs_of_nonpos (by linarith)]
    linarith
  · intro he
    rw [he] at hx
    norm_num [target] at hx

/-- Geometric sharpness at the left boundary. This only specifies a state. -/
theorem left_boundary :
    ∃ z : State, position z = (35, 15) ∧ margin radiusBound z = 0 ∧
      terminalDistance z = 30 := by
  refine ⟨(-5, 0, 0, 0, 0), ?_⟩
  norm_num [position, centre, terminalDistance, target, margin, radiusBound, radius, X, Y,
    sub_eq_zero, Real.sqrt_eq_iff_eq_sq]

end
end Examples.Robot
