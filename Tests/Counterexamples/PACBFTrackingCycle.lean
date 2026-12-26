module

import Examples.PACBFTrackingFourth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 136. Exact PACBF tracking error, oscillating penalty

For the fourth-order auxiliary block (m − i = 4), the positive gains
(1,1,1) give the internal polynomial (s+1)(s²+1). This example tests
(6.18)–(6.20) on a solution, without assuming any optimality of its input.
-/

open Set Filter Topology Real SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.PACBFTrackingFourth

namespace Counterexamples.PACBFTrackingCycle

noncomputable section

def cycle (t : ℝ) : State := ((5 + cos t, -sin t), (-cos t, sin t))
def feedback (p : ℝ × State) := cos p.1
def surface := PACBF.trackingError (n := 3) (fun j ↦ coord j) (fun _ ↦ 1) 5

theorem cycle_solution : IsSolution (block.closedLoop feedback) cycle := by
  intro t _
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  have hd := (((hc.const_add 5).prodMk hs.neg).prodMk (hc.neg.prodMk hs))
  convert! hd.hasDerivWithinAt (s := Ici 0) using 1
  change ((-sin t, -cos t), (sin t, 0)) + (((0, 0), (0, cos t)) : State) = _
  simp

theorem fourth (t : ℝ) (ht : 0 ≤ t) :
    iteratedDerivWithin 4 (position ∘ cycle) (Ici 0) t = cos t := by
  rw [degree.iteratedDerivWithin_leading (k := feedback) cycle_solution
    (fun _ _ ↦ mem_univ _) (uniqueDiffOn_Ici 0) ht]
  change block.lieF (block.iteratedLieF position 3) (cycle t) +
    block.lieG (block.iteratedLieF position 3) (cycle t) (cos t) = _
  rw [leading, drift 3 (by decide), lieF, (coord _).hasFDerivAt.fderiv]
  exact zero_add _

theorem surface_eq (z : State) : surface z = z.2.2 + (z.1.1 - 5 + z.1.2 + z.2.1) := by
  simp only [surface, PACBF.trackingError, PACBF.trackingTarget,
    ite_eq_right (by decide : (3 : ℕ) ≠ 0), sub_neg_eq_add, Fin.sum_univ_three]
  change z.2.2 + (1 * (z.1.1 - 5) + 1 * (z.1.2 - 0) + 1 * (z.2.1 - 0)) = _
  ring

theorem cycle_error (t : ℝ) : surface (cycle t) = 0 := by
  rw [surface_eq, cycle]
  dsimp
  ring

theorem residual (t : ℝ) :
    block.clfValue (PACBF.trackingCLF surface) 1 (cycle t) (feedback (t, cycle t)) = 0 := by
  have hd : DifferentiableAt ℝ surface (cycle t) :=
    PACBF.differentiableAt_trackingError (normal_block _).smooth _ _
  rw [PACBF.trackingCLF_value block hd, cycle_error]
  ring

theorem relaxed : block.RelaxedAlong (PACBF.trackingCLF surface) 1 feedback cycle 0 (Ici 0) := by
  refine ⟨?_, zero_lt_one, cycle_solution, fun _ _ ↦ mem_univ _, fun t _ ↦ (residual t).le⟩
  unfold PACBF.trackingCLF
  rw [funext surface_eq]
  fun_prop

/-- The lower levels equal 5+cos t, 5+cos t−sin t, 5−2 sin t and
5−2 cos t−2 sin t. Their uniform margins include t = 0. -/
theorem lower (t : ℝ) (i : ℕ) (hi : i < 4) :
    1 ≤ block.hocbfPsi (position ∘ Prod.snd) gains i (t, cycle t) := by
  rw [levels, Function.comp_apply]
  change 1 ≤ level i (cycle t)
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := level_values (cycle t)
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    simp only [h₀, h₁, h₂, h₃]
    simp only [cycle]
    linarith [cos_le_one t, neg_one_le_cos t, sin_le_one t]

theorem last (t : ℝ) :
    block.hocbfValue (position ∘ Prod.snd) gains 4 (t, cycle t) (feedback (t, cycle t)) =
      5 - 4 * cos t := by
  rw [value, cycle, feedback]
  dsimp
  ring

/-- The trajectory visits both 6 and 4 at arbitrarily late times. -/
theorem no_limit (L : ℝ) : ¬ Tendsto (position ∘ cycle) atTop (𝓝 L) := by
  intro h
  change Tendsto (fun t ↦ 5 + cos t) atTop (𝓝 L) at h
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos zero_lt_two pi_pos)
  rcases lt_or_ge L 6 with hl | hl
  · obtain ⟨n, hn⟩ := ((h.comp ht).eventually_lt_const hl).exists
    norm_num [Function.comp_def, cos_nat_mul_two_pi] at hn
  · obtain ⟨n, hn⟩ := ((h.comp (tendsto_atTop_add_const_right atTop π ht)).eventually_const_lt
      (by linarith : (4 : ℝ) < L)).exists
    norm_num [Function.comp_def, cos_add_pi, cos_nat_mul_two_pi] at hn

/-- Neither the exact moving target nor strict auxiliary feasibility forces
the internal position to converge. The applied slack is identically zero. -/
theorem counterexample :
    block.HasRelativeDegreeOn position univ 4 ∧
    block.IsHOCBFWith (position ∘ Prod.snd) gains 4 0 ∧
    IsSolution (block.closedLoop feedback) cycle ∧
    (∀ t ≥ (0 : ℝ), iteratedDerivWithin 4 (position ∘ cycle) (Ici 0) t = cos t ∧
      PACBF.auxBound (block.hocbfPsi (position ∘ Prod.snd) gains 4 (t, cycle t)) 1 (cos t)) ∧
    block.RelaxedAlong (PACBF.trackingCLF surface) 1 feedback cycle 0 (Ici 0) ∧
    (∀ t : ℝ, surface (cycle t) = 0 ∧ PACBF.trackingCLF surface (cycle t) = 0 ∧
      block.clfValue (PACBF.trackingCLF surface) 1 (cycle t) (feedback (t, cycle t)) = 0 ∧
      (∀ i < 4, 1 ≤ block.hocbfPsi (position ∘ Prod.snd) gains i (t, cycle t)) ∧
      1 ≤ block.hocbfValue (position ∘ Prod.snd) gains 4 (t, cycle t) (feedback (t, cycle t)) ∧
      feedback (t, cycle t) ∈ block.hocbfInputs (position ∘ Prod.snd) gains 4 (t, cycle t)) ∧
    ∀ L : ℝ, ¬ Tendsto (position ∘ cycle) atTop (𝓝 L) := by
  have h (t : ℝ) : 1 ≤ block.hocbfValue (position ∘ Prod.snd) gains 4 (t, cycle t)
      (feedback (t, cycle t)) := by
    rw [last]
    linarith [cos_le_one t]
  have hu (t : ℝ) : feedback (t, cycle t) ∈
      block.hocbfInputs (position ∘ Prod.snd) gains 4 (t, cycle t) :=
    ⟨mem_univ _, zero_le_one.trans (h t)⟩
  refine ⟨degree, certificate, cycle_solution, fun t ht ↦ ⟨fourth t ht, ?_⟩, relaxed, fun t ↦
    ⟨cycle_error t, by simp [PACBF.trackingCLF, cycle_error], residual t, lower t, h t, hu t⟩,
    no_limit⟩
  have hb := ((PACBF.mem_auxInputs_iff chain ht (cycle t) _).mp (hu t)).2
  rw [show (4 : ℕ) - 1 = 3 by rfl, leading] at hb
  exact hb

end

end Counterexamples.PACBFTrackingCycle
