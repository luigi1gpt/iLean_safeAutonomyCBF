module

import all Tests.AuxiliaryInitial
import all Tests.Counterexamples.AuxiliaryBounds
import all Tests.HOCBFDoubleIntegrator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 118. Initializing an order-two PACBF weight

Use the auxiliary system (6.9) for m = 3, i = 1. The output p has
relative degree two. We reuse the flow of counterexample 42, now
with only the lower constraint p ≥ 0 and no upper bound. Under the
feedback attaining equality in (6.11), the full initial HOCBF region
is necessary and sufficient for nonnegativity on all forward solutions.
This tests the initialization rule, not a theorem assuming p ≥ 0 for all t.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator HOCBFDoubleIntegrator
open AuxiliaryBoundsCounterexample (path)
open AuxiliaryInitial (orbit initial solution original_path)

namespace Counterexamples.PACBFInitial

noncomputable section

/-- The input ν = −2q − p depends on both auxiliary coordinates. -/
abbrev law := AuxiliaryBoundsCounterexample.feedback

theorem law_eq : law = feedback 1 1 := by
  funext r
  unfold law AuxiliaryBoundsCounterexample.feedback feedback
  ring

theorem lipschitz : ∃ K, LipschitzWith K law := by
  let z := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let p := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp z
  let q := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp z
  exact ⟨_, ((-2 : ℝ) • q - p).lipschitzWith⟩

theorem complete : IsForwardComplete (integrator.closedLoop law) :=
  fun z ↦ ⟨orbit z, solution z, initial z⟩

/-- Identity gains yield the same zero residual in the expanded and recursive rows. -/
theorem terminal (r : Point) :
    integrator.bookValue b (gain 1 1) 2 r (law r) = 0 ∧
    integrator.hocbfValue b (gain 1 1) 2 r (law r) = 0 := by
  rw [book_value, value, law_eq, feedback]
  constructor <;> ring

theorem admissible (r : Point) :
    law r ∈ integrator.bookInputs b (gain 1 1) 2 r ∧
    law r ∈ integrator.hocbfInputs b (gain 1 1) 2 r :=
  ⟨⟨mem_univ _, (terminal r).1.ge⟩, ⟨mem_univ _, (terminal r).2.ge⟩⟩

/-- The sign of the first level persists, even when its initial value is negative. -/
theorem first_level (z : ℝ × ℝ) (t : ℝ) :
    integrator.hocbfPsi b (gain 1 1) 1 (t, orbit z t) =
      (z.1 + z.2) * Real.exp (-t) := by
  rw [first]
  dsimp [orbit]
  ring

/-- If the initial first level is negative, a finite time makes the
affine factor of the explicit trajectory exactly −1. -/
theorem leaves {z : ℝ × ℝ} (hp : 0 ≤ z.1) (hc : z.1 + z.2 < 0) :
    ∃ t ≥ (0 : ℝ), (orbit z t).1 < 0 := by
  refine ⟨(-1 - z.1) / (z.1 + z.2), div_nonneg_of_nonpos (by linarith) hc.le, ?_⟩
  dsimp [orbit]
  rw [mul_div_cancel₀ _ hc.ne]
  exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

/-- The equivalence is specific to this feedback. Different feasible inputs
need not saturate the HOCBF inequality. -/
theorem nonnegative_iff (z : ℝ × ℝ) :
    (∀ x, IsSolution (integrator.closedLoop law) x → x 0 = z →
      ∀ t ≥ (0 : ℝ), 0 ≤ (x t).1) ↔
    z ∈ integrator.hocbfRegion b (gain 1 1) 2 0 := by
  rw [region]
  simp only [one_mul, add_comm z.2 z.1]
  constructor
  · intro h
    have ho := h (orbit z) (solution z) (initial z)
    have hp := ho 0 le_rfl
    rw [initial] at hp
    refine ⟨hp, le_of_not_gt fun hc ↦ ?_⟩
    obtain ⟨t, ht, he⟩ := leaves hp hc
    exact he.not_ge (ho t ht)
  · rintro ⟨hp, hc⟩ x hx hi t ht
    rw [law_eq] at hx
    exact (safe zero_lt_one zero_lt_one (a := 0) hx (by rwa [hi])
      (by rw [hi, one_mul, add_comm]; exact hc) ht).1

/-- With the same p(0) = 1, choosing q(0) = −1 puts the first level on its
boundary and keeps p strictly positive at every finite time. -/
theorem boundary_example :
    IsSolution (integrator.closedLoop law) (orbit (1, -1)) ∧
    orbit (1, -1) 0 = (1, -1) ∧
    ∀ t ≥ (0 : ℝ), 0 < (orbit (1, -1) t).1 ∧
      integrator.hocbfPsi b (gain 1 1) 1 (t, orbit (1, -1) t) = 0 := by
  refine ⟨solution _, initial _, fun t _ ↦ ?_⟩
  rw [first_level]
  simp [orbit, Real.exp_pos]

theorem first_negative (t : ℝ) :
    integrator.hocbfPsi b (gain 1 1) 1 (t, path t) = -2 * Real.exp (-t) := by
  rw [← original_path, first_level]
  norm_num

theorem crossing (t : ℝ) : (path t).1 < 0 ↔ 1 / 2 < t := by
  change (1 - 2 * t) * Real.exp (-t) < 0 ↔ _
  constructor
  · intro h
    have hs := neg_of_mul_neg_left h (Real.exp_pos _).le
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

/-- Counterexample 118. A positive weight at time zero, an order-two HOCBF,
and a globally Lipschitz selection of (6.11) do not suffice to keep p ≥ 0. -/
theorem counterexample :
    integrator.HasRelativeDegreeOn Prod.fst univ 2 ∧
    integrator.IsBookHOCBFWith b (gain 1 1) 2 0 ∧
    integrator.IsHOCBFWith b (gain 1 1) 2 0 ∧
    (∃ K, LipschitzWith K law) ∧ IsForwardComplete (integrator.closedLoop law) ∧
    IsSolution (integrator.closedLoop law) path ∧ path 0 = (1, -3) ∧ 0 < (path 0).1 ∧
    integrator.hocbfPsi b (gain 1 1) 1 (0, path 0) = -2 ∧
    path 0 ∉ integrator.hocbfRegion b (gain 1 1) 2 0 ∧
    (∀ r, law r ∈ integrator.bookInputs b (gain 1 1) 2 r ∧
      law r ∈ integrator.hocbfInputs b (gain 1 1) 2 r) ∧
    (path (1 / 2)).1 = 0 ∧ (path 1).1 = -Real.exp (-1) ∧ (path 1).1 < 0 := by
  refine ⟨position_degree, book_certificate zero_lt_one zero_lt_one _,
    certificate zero_lt_one zero_lt_one _, lipschitz, complete,
    AuxiliaryBoundsCounterexample.solution, ?_, ?_, ?_, ?_, admissible, ?_, ?_,
    (crossing 1).mpr (by norm_num)⟩
  · rw [← original_path, initial]
  · exact AuxiliaryBoundsCounterexample.interior.1
  · rw [first_negative]
    norm_num
  · rw [region, ← original_path, initial]
    norm_num
  · norm_num [AuxiliaryBoundsCounterexample.path]
  · norm_num [AuxiliaryBoundsCounterexample.path]

end

end Counterexamples.PACBFInitial
