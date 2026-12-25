module

public import ILeanSafeAutonomyCBF.Adaptive.Tracking
public import ILeanSafeAutonomyCBF.CLF.Relaxed
public import ILeanSafeAutonomyCBF.Foundations.TrackingBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Tracking a positive relaxation target in (6.31)–(6.32)

Use one block of order m = n + 1. The coordinate maps may implement a
change of variables. Statements in normal form concern the transformed
input. A vanishing last-coordinate error implies position tracking under
an additional stability condition on the lower coordinates.
-/

@[expose] public noncomputable section

open Set Filter Topology SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

variable {Z : Type*} {n : ℕ}

/-- (6.31) uses the same moving target as a single tracking block in (6.19).
The first coordinate is r. The error is r − r* when m = 1. -/
def error (π : Fin (n + 1) → Z → ℝ) (k : Fin n → ℝ) (rStar : ℝ) : Z → ℝ :=
  PACBF.trackingError π k rStar

/-- For m = 1 track the output itself. -/
theorem error_one (π : Fin 1 → Z → ℝ) (k : Fin 0 → ℝ) (rStar : ℝ) :
    error π k rStar = fun z ↦ π 0 z - rStar := rfl

/-- Formula for all m ≥ 2, including the singleton sum for m = 2. -/
theorem error_eq {π : Fin (n + 1) → Z → ℝ} (hn : 0 < n)
    (k : Fin n → ℝ) (rStar : ℝ) (z : Z) :
    error π k rStar z = π (Fin.last n) z +
      ∑ j : Fin n, k j * (π j.castSucc z - if j.val = 0 then rStar else 0) := by
  simp only [error, PACBF.trackingError, PACBF.trackingTarget, ite_eq_right hn.ne', sub_neg_eq_add]

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Input-output linearization of (6.25), expressed at the point of evaluation.
Each scalar ν is the actual command in these coordinates. -/
structure NormalAt (A : ControlAffineSystem Z ℝ) (π : Fin (n + 1) → Z → ℝ)
    (z : Z) : Prop where
  smooth : ∀ j, DifferentiableAt ℝ (π j) z
  lower : ∀ (j : Fin n) (ν : ℝ), fderiv ℝ (π j.castSucc) z (A.f z + A.g z ν) = π j.succ z
  last : ∀ ν : ℝ, fderiv ℝ (π (Fin.last n)) z (A.f z + A.g z ν) = ν

variable {A : ControlAffineSystem Z ℝ} {π : Fin (n + 1) → Z → ℝ} {z : Z}

/-- Differentiating the desired state contributes every gain times its
successor coordinate. The sum is empty for the direct first-order target. -/
theorem NormalAt.derivative (h : NormalAt A π z) (k : Fin n → ℝ) (rStar ν : ℝ) :
    A.lieF (error π k rStar) z + A.lieG (error π k rStar) z ν =
      ν + ∑ j : Fin n, k j * π j.succ z := by
  rw [lieF, lieG, ContinuousLinearMap.comp_apply, ← map_add]
  by_cases hn : n = 0
  · subst n
    simp only [error_one, fderiv_sub_const,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact h.last ν
  have he : error π k rStar = fun p ↦ π (Fin.last n) p +
      ∑ j : Fin n, k j * (π j.castSucc p - if j.val = 0 then rStar else 0) :=
    funext (error_eq (Nat.pos_of_ne_zero hn) k rStar)
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun (j : Fin n) _ ↦
    (((h.smooth j.castSucc).hasFDerivAt.sub_const
      (if j.val = 0 then rStar else 0)).const_mul (k j))
  rw [he, ((h.smooth _).hasFDerivAt.fun_add hs).fderiv]
  simp only [add_apply, sum_apply,
    smul_apply, smul_eq_mul, h.lower, h.last]

/-- The residual in (6.32) for the whole moving error, in normal form. -/
theorem NormalAt.residual (h : NormalAt A π z) (k : Fin n → ℝ) (rStar ε ν : ℝ) :
    A.clfValue (fun p ↦ error π k rStar p ^ 2) ε z ν =
      2 * error π k rStar z * (ν + ∑ j : Fin n, k j * π j.succ z) +
        ε * error π k rStar z ^ 2 := by
  rw [← h.derivative k rStar ν]
  exact PACBF.trackingCLF_value A (PACBF.differentiableAt_trackingError h.smooth k rStar) ε ν

/-- The squared tracking error loses its input row exactly on the target
surface, despite the unit input coefficient of the unsquared error. -/
theorem NormalAt.degenerate_iff (h : NormalAt A π z) (k : Fin n → ℝ) (rStar : ℝ) :
    A.lieG (fun p ↦ error π k rStar p ^ 2) z = 0 ↔ error π k rStar z = 0 := by
  have hg : A.lieG (error π k rStar) z ≠ 0 := by
    intro hz
    have h₀ := h.derivative k rStar 0
    have h₁ := h.derivative k rStar 1
    rw [hz, zero_apply] at h₀ h₁
    linarith
  exact (PACBF.trackingCLF_lieG_eq_zero_iff A
    (PACBF.differentiableAt_trackingError h.smooth k rStar)).trans (or_iff_left hg)

variable {a : ℝ}

/-- For (6.32), vanishing slack on an actual solution yields vanishing
tracking error, with no positive-definiteness hypothesis on the full state. -/
theorem error_tendsto {e : Z → ℝ} {ε : ℝ} {v : ℝ × Z → ℝ} {x : ℝ → Z} {δ : ℝ → ℝ}
    (h : A.RelaxedAlong (fun p ↦ e p ^ 2) ε v x δ (Ici a))
    (hs : Tendsto δ atTop (𝓝 0)) : Tendsto (fun t ↦ e (x t)) atTop (𝓝 0) := by
  refine tracking_tendsto_of_value (a := a) (v := fun t ↦ e (x t) ^ 2)
    zero_lt_one (fun t _ ↦ ?_) (h.tendsto_value_zero (fun _ _ ↦ sq_nonneg _) hs)
  simp only [one_mul, sub_zero, Real.norm_eq_abs, sq_abs, le_refl]

/-- A positive first-order filter rejects a vanishing forcing term. In
order two the forcing term is precisely the error in (6.31). -/
theorem filter_tendsto {r w : ℝ → ℝ} {k rStar : ℝ} (hk : 0 < k)
    (hd : ∀ t ≥ a, HasDerivWithinAt r (w t - k * (r t - rStar)) (Ici a) t)
    (hw : Tendsto w atTop (𝓝 0)) : Tendsto r atTop (𝓝 rStar) := by
  refine tracking_tendsto_of_value (a := a) (v := fun t ↦ (r t - rStar) ^ 2)
    zero_lt_one (fun _ _ ↦ by simp) ?_
  refine tendsto_zero_of_relaxed_deriv (a := a) (δ := fun t ↦ w t ^ 2 / k)
    (v' := fun t ↦ 2 * (r t - rStar) * (w t - k * (r t - rStar))) hk ?_ ?_
    (fun _ _ ↦ sq_nonneg _) ?_
  · intro t ht
    simpa using HasDerivWithinAt.fun_pow (HasDerivWithinAt.sub_const rStar (hd t ht)) 2
  · intro t _
    apply (le_div_iff₀ hk).mpr
    nlinarith only [sq_nonneg (w t - k * (r t - rStar))]
  · simpa using (hw.pow 2).div_const k

/-- A sufficient stability hypothesis for any order: the lower error
dynamics factor into first-order filters with positive rates. The final
signal is the error controlled by (6.32). -/
theorem cascade_tendsto (w : ℕ → ℝ → ℝ) (c : ℕ → ℝ) (hc : ∀ i < n, 0 < c i)
    (hd : ∀ i < n, ∀ t ≥ a, HasDerivWithinAt (w i) (w (i + 1) t - c i * w i t) (Ici a) t)
    (hw : Tendsto (w n) atTop (𝓝 0)) : Tendsto (w 0) atTop (𝓝 0) := by
  suffices ∀ i ≤ n, Tendsto (w i) atTop (𝓝 0) from this 0 (Nat.zero_le n)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact hw
  | of_succ i hi ih =>
    exact filter_tendsto (a := a) (hc i hi) (fun t ht ↦ by
      simpa only [sub_zero] using hd i hi t ht) ih

end SafeAutonomyCBF.RACBF
