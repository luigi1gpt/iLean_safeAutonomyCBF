module

public import Examples.ACCSpeedFeasibility
public import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
public import ILeanSafeAutonomyCBF.Invariance.Interval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Preserving the positive ego speed in Example 2.1

The ACC equations extend to the plane. A separate lower bound on acceleration
keeps an initially positive speed strictly positive at every finite time.
All estimates concern supplied solutions and use the actual control on them.
-/

open Set SafeAutonomyCBF

namespace Examples.ACC

@[expose] public noncomputable section

/-- The ego speed domain. The lead speed is a fixed external parameter. -/
def positiveSpeed : Set (ℝ × ℝ) := {x | 0 < x.1}

variable {vp lo hi κ a d t : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : Set ℝ}

/-- Project the actual closed-loop equation onto its first coordinate. -/
theorem speed_deriv (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x T) (ht : t ∈ T) :
    HasDerivWithinAt (fun s ↦ (x s).1) (k (t, x t)) T t := by
  have h := hx t ht
  rw [dynamics] at h
  exact hasFDerivAt_fst.comp_hasDerivWithinAt t h

/-- Apply the finite-interval comparison theorem to the negative speed.
The estimate can restart at any time and does not require a global solution. -/
theorem speed_lower (hκ : 0 < κ)
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x T)
    (hu : ∀ s ∈ T, SpeedRow κ (x s) (k (s, x s)))
    (ht : a ≤ t) (hT : Icc a t ⊆ T) :
    Real.exp (-κ * (t - a)) * (x a).1 ≤ (x t).1 := by
  have h := relaxed_bound_of_deriv (v := fun s ↦ -(x s).1)
    (v' := fun s ↦ -k (s, x s)) (D := 0) hκ
    (fun s hs ↦ (speed_deriv (hx.mono hT) hs).neg) (by
      intro s hs
      rw [mul_neg, ← neg_add, neg_nonpos, ← neg_le_iff_add_nonneg, ← neg_mul]
      exact hu s (hT hs)) ht
  simpa only [zero_div, zero_mul, add_zero, mul_neg, neg_le_neg_iff] using h

/-- Strict positivity on a supplied finite segment, including its right endpoint. -/
theorem positiveSpeed_on (hκ : 0 < κ)
    (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (ha : x a ∈ positiveSpeed)
    (hu : ∀ s ∈ Icc a d, SpeedRow κ (x s) (k (s, x s))) :
    ∀ t ∈ Icc a d, x t ∈ positiveSpeed := by
  intro t ht
  exact (mul_pos (Real.exp_pos _) ha).trans_le
    (speed_lower hκ hx hu ht.1 (Icc_subset_Icc_right ht.2))

/-- The ray version only needs the inequality at points of this solution. -/
theorem positiveSpeed_from (hκ : 0 < κ)
    (hx : IsSolutionFrom ((sys vp lo hi).closedLoop k) x a)
    (ha : x a ∈ positiveSpeed)
    (hu : ∀ s ≥ a, SpeedRow κ (x s) (k (s, x s))) :
    ∀ t ≥ a, x t ∈ positiveSpeed := by
  intro t ht
  exact positiveSpeed_on hκ (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun s hs ↦ hu s hs.1) t (right_mem_Icc.mpr ht)

/-- A feedback enforcing the row everywhere preserves the open speed domain.
This conclusion does not assert existence of solutions or input feasibility. -/
theorem positiveSpeed_invariant (vp lo hi : ℝ) (hκ : 0 < κ)
    (hu : ∀ t ≥ a, ∀ z, SpeedRow κ z (k (t, z))) :
    IsForwardInvariantFrom ((sys vp lo hi).closedLoop k) positiveSpeed a :=
  fun _ hx ha ↦ positiveSpeed_from hκ hx ha fun s hs ↦ hu s hs _

end

end Examples.ACC
