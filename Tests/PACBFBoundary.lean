module

import all Tests.PACBFDouble
import Examples.SingleIntegrator
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The PACBF side of the second-order boundary comparison

At x = 1, v = −2 and p₁ = 2 the last multiplier disappears from the
main row, while the actual input ν = p₁' still has coefficient one.
The physical box is imposed only in the frozen program.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open PACBFDouble (S A D)

namespace Tests.PACBFBoundary

noncomputable section

def box : TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -4
  upper _ _ := 4
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

theorem physical_box (u : ℝ) : u ∈ (box.atTime 0).inputs ↔ u ∈ Icc (-4 : ℝ) 4 :=
  ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem certificate : IsPACBFWith S A D (value S A D) 0 :=
  PACBFDouble.certificate

theorem levels :
    psi S A D 0 ((1, -2), 2) = 1 ∧ psi S A D 1 ((1, -2), 2) = 0 ∧ D.p 0 2 = 2 := by
  refine ⟨rfl, ?_, rfl⟩
  rw [PACBFDouble.first]
  norm_num

theorem initial : ((1, -2), 2) ∈ safe S A D 0 := by
  rw [PACBFDouble.safe_iff]
  norm_num

/-- Use (6.22) with unit normalization scales for ν, δ and the terminal weight. -/
def obj : Objective 1 :=
  ⟨fun s ↦ s ^ 2, 1, 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1 / 4, 16, 1, 1, 1⟩

theorem valid : obj.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [obj, Fin.sum_univ_one]

theorem scale : obj.CorrectScale (box.atTime 0).inputs := by
  rw [show (box.atTime 0).inputs = Icc (-4 : ℝ) 4 from Set.ext physical_box]
  apply IsGreatest.isLUB
  refine ⟨⟨4, by norm_num, by norm_num [obj]⟩, ?_⟩
  rintro _ ⟨u, ⟨hl, hu⟩, rfl⟩
  simp only [obj, Real.norm_eq_abs, sq_abs]
  nlinarith

def error (p : ℝ) := p - 1

def P : Program (ℝ × ℝ) 1 :=
  atPoint S A D 0 ((1, -2), 2) (box.atTime 0).inputs
    (fun ν _ ↦ A.clfValue (trackingCLF error) 1 2 ν)
    (fun z ↦ obj.normalized z.1.1 (fun _ ↦ z.1.2) z.2.2 z.2.1)

theorem slope : P.slope = 0 := levels.2.1

theorem row (u ν r : ℝ) :
    value S A D ((1, -2), 2) r (u, ν) = u - 4 + ν := by
  rw [PACBFDouble.exact_value]
  dsimp
  ring

theorem offset (u ν : ℝ) : P.offset (u, ν) = u - 4 + ν := row u ν 0

theorem auxiliary (ν : ℝ) :
    ν ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (0, 2) ↔ -2 ≤ ν := by
  rw [ControlAffineSystem.hocbfInputs_one_autonomous]
  change ν ∈ A.inputs ∧ 0 ≤ A.cbfValue id id 2 ν ↔ _
  rw [Examples.SingleIntegrator.value]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨mem_univ _, by linarith⟩⟩

theorem domain (u ν : ℝ) :
    (u, ν) ∈ P.domain ↔ u ∈ Icc (-4 : ℝ) 4 ∧ -2 ≤ ν := by
  refine ⟨fun h ↦ ⟨(physical_box u).mp h.2, (auxiliary ν).mp (h.1.2.2 0 (by decide))⟩, ?_⟩
  rintro ⟨hu, hν⟩
  refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, (physical_box u).mpr hu⟩
  intro j hj
  change j + 1 < 2 at hj
  obtain rfl : j = 0 := by omega
  exact (auxiliary ν).mpr hν

theorem soft (u ν : ℝ) (i : Fin 1) : P.soft (u, ν) i = 2 * ν + 1 := by
  have hd : HasFDerivAt error (ContinuousLinearMap.id ℝ ℝ) 2 :=
    (hasFDerivAt_id (𝕜 := ℝ) 2).sub_const _
  change A.clfValue (trackingCLF error) 1 2 ν = _
  rw [trackingCLF_value A hd.differentiableAt]
  norm_num [ControlAffineSystem.lieF, ControlAffineSystem.lieG, hd.fderiv, A,
    Examples.SingleIntegrator.integrator, error]

theorem cost (z : Choice (ℝ × ℝ) 1) : P.cost z =
    z.1.1 ^ 2 / 64 + z.1.2 / 4 + z.2.2 0 ^ 2 / 4 + (z.2.1 - 1) ^ 2 / 4 := by
  change obj.normalized z.1.1 (fun _ ↦ z.1.2) z.2.2 z.2.1 = _
  simp [obj, Objective.normalized, Real.norm_eq_abs]
  ring

theorem quadratic : IsQuadraticObjective P.cost := by
  let pack : Choice (ℝ × ℝ) 1 →L[ℝ] Choice (ℝ × (Fin 1 → ℝ)) 1 :=
    let L := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × (Fin 1 → ℝ))
    let R := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × (Fin 1 → ℝ))
    let u := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L
    let ν := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L
    (u.prod (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ν)).prod R
  obtain ⟨B, b, c, h⟩ := obj.quadratic_normalized (U := ℝ) isQuadraticObjective_norm_sq
  exact ⟨B.bilinearComp pack pack, b.comp pack, c, fun z ↦ h (pack z)⟩

/-- A feasible witness exceeding all three unit scales at once. -/
theorem beyond_scales :
    P.Feasible ((-4, 8), 2, fun _ ↦ 17) ∧
      obj.νScale 0 < 8 ∧ obj.δScale 0 < 17 ∧ obj.rScale < 2 := by
  refine ⟨⟨(domain _ _).mpr (by norm_num), by norm_num, ?_, fun i ↦ ?_⟩, ?_⟩
  · change 0 ≤ P.offset (-4, 8) + 2 * P.slope
    rw [offset, slope]
    norm_num
  · change P.soft (-4, 8) i ≤ 17
    rw [soft]
    norm_num
  · norm_num [obj]

end

end Tests.PACBFBoundary
