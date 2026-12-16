module

import ILeanSafeAutonomyCBF.Dynamics.TimeVaryingRelativeDegree
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Space-time relative degree on the double integrator -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator

namespace TimeVaryingRelativeDegreeTests

noncomputable section

/-- Lift the autonomous position certificate even on a non-product space-time region. -/
theorem position_lift {D : Set (ℝ × ℝ × ℝ)} (hne : D.Nonempty) :
    integrator.HasTimeRelativeDegreeOn (Prod.fst ∘ Prod.snd) D 2 :=
  hasTimeRelativeDegreeOn_autonomous_iff.mpr
    (position_degree.mono (subset_univ _) (hne.image _))

/-- Displacement from a reference moving at unit speed. -/
def gap (p : ℝ × ℝ × ℝ) : ℝ := p.2.1 - p.1

theorem gap_rate : integrator.iteratedTotalF gap 1 = fun p ↦ p.2.2 - 1 := by
  funext p
  change fderiv ℝ ((Prod.fst ∘ Prod.snd) - Prod.fst : ℝ × ℝ × ℝ → ℝ)
    p (1, integrator.timeDrift p) = _
  rw [((hasFDerivAt_fst.comp p hasFDerivAt_snd).sub hasFDerivAt_fst).fderiv]
  rfl

theorem gap_acceleration : integrator.iteratedTotalF gap 2 = 0 := by
  funext p
  change totalDerivative integrator.timeDrift (integrator.iteratedTotalF gap 1) p = _
  rw [gap_rate, totalDerivative, fderiv_sub_const]
  change fderiv ℝ (Prod.snd ∘ Prod.snd : ℝ × ℝ × ℝ → ℝ) p (1, integrator.timeDrift p) = _
  rw [(hasFDerivAt_snd.comp p hasFDerivAt_snd).fderiv]
  rfl

theorem gap_row (p : ℝ × ℝ × ℝ) :
    integrator.timeLieG (integrator.iteratedTotalF gap 1) p = ContinuousLinearMap.id ℝ ℝ := by
  rw [gap_rate, timeLieG, lieG, fderiv_sub_const, fderiv_snd]
  rfl

theorem gap_degree : integrator.HasTimeRelativeDegreeOn gap univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi p _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (differentiableAt_fst.comp p differentiableAt_snd).sub differentiableAt_fst
    · rw [gap_rate]
      exact (differentiableAt_snd.comp p differentiableAt_snd).sub_const 1
  · intro i hi p _
    obtain rfl : i = 0 := by omega
    rw [iteratedTotalF_zero, timeLieG, lieG]
    unfold gap
    rw [fderiv_sub_const, fderiv_fst]
    rfl
  · intro p _
    change integrator.timeLieG (integrator.iteratedTotalF gap 1) p ≠ 0
    rw [gap_row]
    intro he
    exact one_ne_zero (DFunLike.congr_fun he 1)

/-- Restriction and uniqueness also work for a genuinely time-dependent output. -/
theorem gap_degree_iff {D : Set (ℝ × ℝ × ℝ)} (hne : D.Nonempty) {m : ℕ} :
    integrator.HasTimeRelativeDegreeOn gap D m ↔ m = 2 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hne
    exact h.unique_of_mem gap_degree hp (mem_univ p)
  · rintro rfl
    exact gap_degree.mono (subset_univ _) hne

/-- Along every solution the relative velocity is v - 1 and the acceleration is u. -/
theorem gap_derivatives {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : Set ℝ} {t : ℝ}
    (hx : IsSolutionOn (integrator.closedLoop k) x T) (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin 1 (fun s ↦ (x s).1 - s) T t = (x t).2 - 1 ∧
    iteratedDerivWithin 2 (fun s ↦ (x s).1 - s) T t = k (t, x t) := by
  have hD : ∀ s ∈ T, (s, x s) ∈ (univ : Set (ℝ × ℝ × ℝ)) := fun _ _ ↦ mem_univ _
  constructor
  · have h := gap_degree.iteratedDerivWithin_eq hx hD hT (show 1 < 2 by decide)
    exact (h ht).trans (congrFun gap_rate (t, x t))
  · have h := gap_degree.iteratedDerivWithin_leading hx hD hT ht
    rw [gap_acceleration, show 2 - 1 = (1 : ℕ) by decide, gap_row, Pi.zero_apply, zero_add] at h
    exact h

end

end TimeVaryingRelativeDegreeTests
