module

import ILeanSafeAutonomyCBF
import Examples.DoubleIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # An order-two HOCBF on the double integrator

For q' = v, v' = u and b = q the gains are k₁r, k₂r. Both expansions
give u + (k₁ + k₂)v + k₁k₂q. The feedback saturates this inequality
at equality and preserves the intersection q ≥ 0, v + k₁q ≥ 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator

namespace HOCBFDoubleIntegrator

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def b : Point → ℝ := Prod.fst ∘ Prod.snd

def gain (k₁ k₂ : ℝ) (i : ℕ) (r : ℝ) := (if i = 0 then k₁ else k₂) * r

def feedback (k₁ k₂ : ℝ) (p : Point) := -(k₁ + k₂) * p.2.2 - k₁ * k₂ * p.2.1

variable (k₁ k₂ : ℝ)

theorem first :
    integrator.hocbfPsi b (gain k₁ k₂) 1 = fun p ↦ p.2.2 + k₁ * p.2.1 := by
  funext p
  change integrator.iteratedTotalF (Prod.fst ∘ Prod.snd) 1 p + k₁ * p.2.1 = _
  rw [iteratedTotalF_autonomous, Function.comp_apply]
  change integrator.lieF Prod.fst p.2 + _ = _
  rw [lieF_position]

theorem region {z : ℝ × ℝ} {t : ℝ} :
    z ∈ integrator.hocbfRegion b (gain k₁ k₂) 2 t ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 + k₁ * z.1 := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · intro h i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    · rw [first]
      exact h.2

theorem input_row (p : Point) :
    integrator.timeLieG (integrator.hocbfPsi b (gain k₁ k₂) 1) p =
      ContinuousLinearMap.id ℝ ℝ := by
  rw [first, timeLieG, lieG]
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).add (hasFDerivAt_fst.const_mul k₁)
  erw [h.fderiv]
  ext
  simp [integrator]

theorem value (p : Point) (u : ℝ) :
    integrator.hocbfValue b (gain k₁ k₂) 2 p u =
      u + (k₁ + k₂) * p.2.2 + k₁ * k₂ * p.2.1 := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, input_row, hocbfPsi_succ, first]
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  dsimp only [totalDerivative]
  erw [(h.snd.add (h.fst.const_mul k₁)).fderiv]
  simp [timeDrift, integrator, gain]
  ring

theorem book_derivatives (a : ℝ) : integrator.HasBookDerivatives b (gain k₁ k₂) 2 a := by
  constructor
  · intro j hj t _ z
    refine ⟨position_degree.smooth j hj z (mem_univ _), ?_⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiableAt_const z.1
    · have ht : timePartial b = 0 := by
        funext p
        simp [timePartial, b]
      change DifferentiableAt ℝ (fun s ↦ timePartial b (s, z)) t
      rw [ht]
      exact differentiableAt_const _
  · intro i hi j hj t _ z
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact ⟨differentiableAt_fst.const_mul k₁, differentiableAt_const (k₁ * z.1)⟩

theorem book_value (p : Point) (u : ℝ) :
    integrator.bookValue b (gain k₁ k₂) 2 p u =
      u + (k₁ + k₂) * p.2.2 + k₁ * k₂ * p.2.1 := by
  rw [← value, b]
  symm
  refine hocbfValue_autonomous_eq_bookValue ?_ ?_ ?_ (by decide) u
  · intro j hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact differentiable_fst
    · change Differentiable ℝ (integrator.lieF Prod.fst)
      rw [lieF_position]
      exact differentiable_snd
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact differentiable_fst.const_mul k₁
  · change integrator.timeLieG (integrator.hocbfPsi b (gain k₁ k₂) 1) p =
      integrator.lieG (integrator.lieF Prod.fst) p.2
    rw [input_row, lieF_position, lieG_velocity]

theorem inputs_equal (p : Point) :
    integrator.bookInputs b (gain k₁ k₂) 2 p = integrator.hocbfInputs b (gain k₁ k₂) 2 p := by
  apply bookInputs_eq_hocbfInputs_of_eq
  intro u _
  rw [book_value, value]

theorem feedback_mem (p : Point) :
    feedback k₁ k₂ p ∈ integrator.hocbfInputs b (gain k₁ k₂) 2 p := by
  refine ⟨mem_univ _, ?_⟩
  rw [value, feedback]
  exact le_of_eq (by ring)

variable {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)

include hk₁ hk₂

private theorem coeff_pos (i : ℕ) : 0 < (if i = 0 then k₁ else k₂) := by
  split <;> assumption

theorem chain (a : ℝ) : integrator.HasHOCBFChain b (gain k₁ k₂) 2 a := by
  refine ⟨?_, fun _ _ _ ↦ contDiff_snd.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · exact hasTimeRelativeDegreeOn_autonomous_iff.mpr (position_degree.mono (subset_univ _)
      ((nonempty_Ici.prod univ_nonempty).image _))
  · intro i _
    let c := if i = 0 then k₁ else k₂
    refine Or.inr ⟨⟨⟨_, (c • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.lipschitzOnWith⟩,
      fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (coeff_pos hk₁ hk₂ i), mul_zero _⟩, ?_⟩
    exact (differentiable_id.const_mul c).differentiableOn
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [first]
      exact differentiableAt_snd.snd.add (differentiableAt_snd.fst.const_mul k₁)
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact lieG_position z
  · intro t _ z
    rw [show 2 - 1 = (1 : ℕ) by decide, input_row, b, iteratedTotalF_autonomous]
    change _ = integrator.lieG (integrator.lieF Prod.fst) z
    rw [lieF_position, lieG_velocity]

theorem certificate (a : ℝ) : integrator.IsHOCBFWith b (gain k₁ k₂) 2 a :=
  isHOCBFWith_of_inputs (chain hk₁ hk₂ a) (fun _ _ _ _ ↦ ⟨_, feedback_mem k₁ k₂ _⟩)

theorem book_certificate (a : ℝ) : integrator.IsBookHOCBFWith b (gain k₁ k₂) 2 a := by
  apply isBookHOCBFWith_of_inputs (chain hk₁ hk₂ a) (book_derivatives k₁ k₂ a)
  · intro t _ z _
    change integrator.lieG (integrator.lieF Prod.fst) z ≠ 0
    rw [lieF_position, lieG_velocity]
    intro he
    exact one_ne_zero (DFunLike.congr_fun he 1)
  · intro t _ z _
    rw [inputs_equal]
    exact ⟨_, feedback_mem k₁ k₂ _⟩

private theorem gain_nonpos : ∀ i < 2, ∀ r < (0 : ℝ), gain k₁ k₂ i r ≤ 0 :=
  fun i _ _ hr ↦ mul_nonpos_of_nonneg_of_nonpos (coeff_pos hk₁ hk₂ i).le hr.le

theorem invariant (a : ℝ) :
    IsTimeVaryingInvariantFrom (integrator.closedLoop (feedback k₁ k₂))
      (integrator.hocbfRegion b (gain k₁ k₂) 2) a :=
  (chain hk₁ hk₂ a).forwardInvariant_of_feedback (gain_nonpos hk₁ hk₂)
    (fun _ _ _ ↦ feedback_mem k₁ k₂ _)

theorem book_invariant (a : ℝ) :
    IsTimeVaryingInvariantFrom (integrator.closedLoop (feedback k₁ k₂))
      (integrator.hocbfRegion b (gain k₁ k₂) 2) a := by
  apply (book_certificate hk₁ hk₂ a).forwardInvariant_autonomous (gain_nonpos hk₁ hk₂)
  intro x _ _ s _
  erw [inputs_equal k₁ k₂ (s, x s)]
  exact feedback_mem k₁ k₂ _

/-- Both inequalities persist on every supplied solution with admissible initial data. -/
theorem safe {x : ℝ → ℝ × ℝ} {a t : ℝ}
    (hx : IsSolutionFrom (integrator.closedLoop (feedback k₁ k₂)) x a)
    (hq : 0 ≤ (x a).1) (hv : 0 ≤ (x a).2 + k₁ * (x a).1) (ht : a ≤ t) :
    0 ≤ (x t).1 ∧ 0 ≤ (x t).2 + k₁ * (x t).1 :=
  (region k₁ k₂ (t := t)).mp
    (invariant hk₁ hk₂ a x hx ((region k₁ k₂).mpr ⟨hq, hv⟩) t ht)

end

end HOCBFDoubleIntegrator
