module

import Examples.IntegralBarrier
import all Tests.HeldSafety
import all Tests.HeldProjection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.NormNum

/-! # HSD-008 on the mixed-order execution

The physical input is (n,z), while the command held by the sampler is
(n,ν). Compute the two projected derivatives on each active piece, then
check the two different one-sided derivatives of z at the first switch.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.IntegralBarrier HeldSafetyChecks HeldProjection

namespace HeldEquations

noncomputable section

def x (t : ℝ) := (clock.stitch state t).1
def z (t : ℝ) := (clock.stitch state t).2

/-- Direct use of HSD-008. In the plant equation p + z cancels identically. -/
theorem piece (i : ℕ) (t : ℝ) (ht : t ∈ Ico (clock.tick i) (clock.tick (i + 1))) :
    clock.hold cmd t = cmd i ∧ physical t = (-rate i, ramp i t) ∧
    HasDerivWithinAt x (0, -rate i) (Ico (clock.tick i) (clock.tick (i + 1))) t ∧
    HasDerivWithinAt z (rate i) (Ico (clock.tick i) (clock.tick (i + 1))) t := by
  obtain ⟨hp, ha⟩ := run.solution_hold_project i
  have hc := clock.hold_eq cmd ht
  have hs := run.execution.stitch_eq (Ico_subset_Icc_self ht)
  have hu : physical t = (-rate i, ramp i t) := by
    rw [physical, hc, hs]
    simp [W, state, cmd]
  refine ⟨hc, hu, ?_, ?_⟩
  · have hd := hp t ht
    change HasDerivWithinAt x (plant.f (x t) + plant.g (x t) (physical t)) _ _ at hd
    have hx : x t = (1, -ramp i t) := by rw [x, hs]; rfl
    simpa [hu, hx, plant] using hd
  · simpa [closedLoop, hc, W, cmd, Examples.IntegralBounds.integrator,
      Examples.SingleIntegrator.integrator] using! ha t ht

/-- In the first second the physical second channel increases at rate 1/2. -/
theorem moving (t : ℝ) (ht : t ∈ Ico 0 1) :
    clock.hold cmd t = (-(1 / 2), 1 / 2) ∧ physical t = (-(1 / 2), t / 2) ∧
    HasDerivWithinAt x (0, -(1 / 2)) (Ico 0 1) t ∧
    HasDerivWithinAt z (1 / 2) (Ico 0 1) t := by
  simpa [tick, cmd, rate, ramp, div_eq_mul_inv] using piece 0 t (by simpa [tick])

/-- At t = 1 the new zero command takes effect, with physical input (0,1/2). -/
theorem following (t : ℝ) (ht : t ∈ Ico 1 2) :
    clock.hold cmd t = (0, 0) ∧ physical t = (0, 1 / 2) ∧
    HasDerivWithinAt x (0, 0) (Ico 1 2) t ∧
    HasDerivWithinAt z 0 (Ico 1 2) t := by
  simpa [tick, cmd, rate, ramp] using piece 1 t (by norm_num [tick]; exact ht)

/-- The left derivative still sees the first ramp, not the new command. -/
theorem one_sided :
    HasDerivWithinAt z (1 / 2) (Iic 1) 1 ∧ HasDerivWithinAt z 0 (Ici 1) 1 := by
  constructor
  · apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsLE zero_lt_one)
    have hd : HasDerivAt (ramp 0) (1 / 2) 1 := by
      simpa [ramp] using (hasDerivAt_id' (1 : ℝ)).mul_const (1 / 2)
    apply hd.hasDerivWithinAt.congr_of_mem _ (by norm_num)
    intro t ht
    rw [z, run.execution.stitch_eq (n := 0) (by simpa [tick])]
    rfl
  · exact (following 1 (by norm_num)).2.2.2.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE one_lt_two)

/-- The stitched state is single-valued at the switch, but its auxiliary
coordinate cannot have a two-sided derivative there. -/
theorem switch_corner :
    clock.stitch state 1 = state 0 1 ∧ clock.stitch state 1 = state 1 1 ∧
    clock.hold cmd 1 = (0, 0) ∧ physical 1 = (0, 1 / 2) ∧ ¬ DifferentiableAt ℝ z 1 := by
  obtain ⟨hl, hr, hc, hu⟩ := HeldProjection.switch
  refine ⟨hl, hr, hc, hu, ?_⟩
  intro hd
  have l := uniqueDiffWithinAt_Iic 1
  have r := uniqueDiffWithinAt_Ici 1
  have h₁ := (one_sided.1.derivWithin l).symm.trans (hd.hasDerivAt.hasDerivWithinAt.derivWithin l)
  have h₂ := (hd.hasDerivAt.hasDerivWithinAt.derivWithin r).symm.trans (one_sided.2.derivWithin r)
  exact (by norm_num : (1 : ℝ) / 2 ≠ 0) (h₁.trans h₂)

end

end HeldEquations
