module

import ILeanSafeAutonomyCBF.HOCBF.Strict
import all Tests.HOBF
import all Tests.HOBFChain
import all Tests.Counterexamples.HOBF
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Strict initial conditions for HOBFs on finite solution segments -/

open Set SafeAutonomyCBF

namespace HOBFStrictTests

noncomputable section

section MovingStrip

open HOBFTests HOBFTests.Strip

/-- Both levels are positive exactly between the two moving faces. -/
theorem strict_strip {t z : ℝ} :
    z ∈ hobfStrictIntersection field b gain 2 t ↔ z ∈ Ioo t (t + 1) := by
  constructor
  · intro h
    have hl : 0 < z - t := h 0 (by decide)
    have hr := h 1 (by decide)
    rw [psi_one] at hr
    change 0 < 1 - (z - t) at hr
    exact ⟨sub_pos.mp hl, by linarith⟩
  · intro h i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact sub_pos.mpr h.1
    · rw [psi_one]
      change 0 < 1 - (z - t)
      linarith [h.2]

/-- Every solution segment starting between the faces stays strictly between them. -/
theorem strip_on {x : ℝ → ℝ} {t u : ℝ} (hx : IsSolutionOn field x (Icc t u))
    (ht : x t ∈ Ioo t (t + 1)) : ∀ s ∈ Icc t u, x s ∈ Ioo s (s + 1) :=
  fun s hs ↦ strict_strip.mp ((hobf t).strict_on le_rfl hx (strict_strip.mpr ht) s hs)

/-- The moving center gives a concrete, nonstationary solution segment. -/
theorem center_segment (a u : ℝ) :
    IsSolutionOn field (fun t ↦ t + 1 / 2) (Icc a u) ∧
      a + 1 / 2 ∈ hobfStrictIntersection field b gain 2 a := by
  refine ⟨IsSolutionOn.mono (T := Ici a) (center_solution a).1 Icc_subset_Ici_self,
    strict_strip.mpr ?_⟩
  constructor <;> linarith

theorem center_level (a : ℝ) (i : ℕ) (hi : i < 2) :
    hobfPsi field b gain i (a, a + 1 / 2) = 1 / 2 := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change a + 1 / 2 - a = 1 / 2
    linarith
  · rw [psi_one]
    change 1 - (a + 1 / 2 - a) = 1 / 2
    linarith

/-- At the moving center the exponential estimate applies to both distances. -/
theorem center_margins (a u : ℝ) (i : ℕ) (hi : i < 2) :
    ∀ s ∈ Icc a u, Real.exp (-(s - a)) * (1 / 2) ≤
      hobfPsi field b gain i (s, s + 1 / 2) := by
  obtain ⟨hx, ht⟩ := center_segment a u
  have h := (hobf a).exp_lower_on le_rfl hx ht hi zero_lt_one
    (fun _ _ ↦ by simp [gain])
  simpa only [neg_one_mul, center_level a i hi] using h

end MovingStrip

section Interior

open HOBFCounterexample

/-- In counterexample 34 even a positive output in the topological interior
does not give strict initial data. The intermediate level is zero. -/
theorem interior_without_strict :
    path 0 ∈ interior (hobfIntersection field b gains 2 0) ∧ 0 < b (0, path 0) ∧
      hobfPsi field b gains 1 (0, path 0) = 0 ∧
      path 0 ∉ hobfStrictIntersection field b gains 2 0 ∧
      path 2 ∉ hobfIntersection field b gains 2 2 := by
  have he : hobfPsi field b gains 1 (0, path 0) = 0 := by simp [psi_one, first, path]
  exact ⟨initial_interior, initial_strict, he, fun h ↦ (h 1 (by decide)).ne he.symm, exits⟩

end Interior

section Scalar

open HOBFChainTests

/-- Counterexample 35 violates even weak initial membership at level one. -/
example : 0 < levels 0 0 ∧ (¬ ∀ i < 2, 0 ≤ levels i 0) ∧ levels 0 2 < 0 := by
  obtain ⟨_, h₀, h₁, _, h₂⟩ := missing_middle_initial
  exact ⟨h₀, fun h ↦ h₁.not_ge (h 1 (by decide)), h₂⟩

/-- Use the one-sided gain from counterexample 36 as the feedback law. -/
def decay (p : ℝ × ℝ) := -gain p.2

theorem decay_hobf : IsHOBFWith decay Prod.snd (fun _ ↦ gain) 1 0 := by
  refine ⟨zero_lt_one, fun _ _ _ ↦ contDiff_snd.contDiffAt,
    fun _ _ ↦ Or.inr ⟨gain_classK, gain_differentiableOn⟩, ?_, ?_⟩
  · intro i hi _ _ _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  · intro t _ z _
    change 0 ≤ totalDerivative decay Prod.snd (t, z) + gain z
    simp [totalDerivative, fderiv_snd, decay]

/-- No sign assumption on the negative side of the gain is needed. -/
theorem decay_positive {x : ℝ → ℝ} {u : ℝ} (hx : IsSolutionOn decay x (Icc 0 u))
    (h : 0 < x 0) : ∀ s ∈ Icc 0 u, 0 < x s := by
  have ht : x 0 ∈ hobfStrictIntersection decay Prod.snd (fun _ ↦ gain) 1 0 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  exact fun s hs ↦ decay_hobf.strict_on le_rfl hx ht s hs 0 zero_lt_one

/-- Positive initial data occur for this field, for instance at x(0) = 1. -/
example : IsSolutionFrom decay (fun t ↦ Real.exp (-t)) 0 := by
  intro t _
  simp only [decay, gain_nonneg_side (Real.exp_pos _).le]
  simpa using! (hasDerivAt_id' t).neg.exp.hasDerivWithinAt (s := Ici 0)

/-- For this same field the solution of counterexample 36 starts on the
boundary and is already negative at time one. -/
theorem decay_boundary :
    IsSolutionFrom decay falling 0 ∧ falling 0 = 0 ∧ falling 1 < 0 := by
  obtain ⟨_, _, h₀, hd, h₁, _⟩ := bad_extension
  refine ⟨?_, h₀, h₁⟩
  intro t ht
  simpa [decay] using (hd t ht).hasDerivWithinAt (s := Ici 0)

end Scalar

end

end HOBFStrictTests
