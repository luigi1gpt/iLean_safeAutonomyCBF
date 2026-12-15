module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! # Equation (2.11): external state constraints on the same closed-loop solution -/

open Set SafeAutonomyCBF

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {C X : Set E} {x : ℝ → E}

example (hC : IsForwardInvariant F C) (hCX : C ⊆ X)
    (hx : IsSolution F x) (h0 : x 0 ∈ C) : ∀ t ≥ 0, x t ∈ X :=
  hC.mem_of_subset hCX hx h0

example (hC : IsForwardInvariant F C) (hX : IsForwardInvariant F X)
    (hx : IsSolution F x) (h0 : x 0 ∈ C ∩ X) : ∀ t ≥ 0, x t ∈ C ∩ X :=
  (hC.inter hX) x hx h0

-- A finite-horizon certificate can be used directly on its own interval.
example {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {P : OCP E U ι} {u : ℝ → U} (h : P.Feasible x u) (hCX : safeSet P.b ⊆ X) :
    ∀ t ∈ Icc 0 P.T, x t ∈ X :=
  fun t ht ↦ hCX (h.safe t ht)

end

namespace StateDomainTest

open Examples.SingleIntegrator SafeAutonomyCBF.ControlAffineSystem

noncomputable section

def field := integrator.closedLoop fun p ↦ -p.2

/-- The CLF estimate keeps the closed loop inside the bounded state domain. -/
theorem bounded_domain : IsForwardInvariant field (Icc (-1) 1) := by
  intro x hx h0 t ht
  have h := (neg_feedback_stable 0).bound x hx t ht
  have hdecay : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hnorm : |x t| ≤ Real.exp (-t) * |x 0| := by
    simpa [Real.norm_eq_abs] using h
  have hcontract := hnorm.trans (mul_le_of_le_one_left (abs_nonneg _) hdecay)
  exact abs_le.mp (hcontract.trans (abs_le.mpr h0))

/-- Intersect the CBF half-line with the CLF interval, using the same feedback. -/
theorem unit_interval : IsForwardInvariant field (Icc 0 1) := by
  have h := neg_feedback_safe.inter bounded_domain
  have heq : safeSet (id : ℝ → ℝ) ∩ Icc (-1) 1 = Icc 0 1 := by
    ext z
    exact ⟨fun hz ↦ ⟨hz.1, hz.2.2⟩,
      fun hz ↦ ⟨hz.1, (neg_nonpos.mpr zero_le_one).trans hz.1, hz.2⟩⟩
  rw [heq] at h
  exact h

example (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ y, IsSolution field y ∧ y 0 = z ∧ ∀ t ≥ 0, y t ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨y, hy, rfl⟩ := neg_feedback_complete z
  exact ⟨y, hy, rfl, unit_interval.mem_of_subset (Icc_subset_Icc le_rfl one_le_two) hy hz⟩

/-- Counterexample 23. Adding an isolated initial state to an invariant
interval need not give an invariant domain, even for a complete stable field. -/
theorem larger_domain_not_invariant :
    let X : Set ℝ := Icc 0 1 ∪ {4}
    IsCompact X ∧ Icc 0 1 ⊆ X ∧ IsForwardComplete field ∧
    IsForwardInvariant field (Icc 0 1) ∧
    (∀ y, IsSolution field y → y 0 ∈ Icc 0 1 → ∀ t ≥ 0, y t ∈ X) ∧
    ¬ IsForwardInvariant field X := by
  intro X
  have hsub : Icc 0 1 ⊆ X := subset_union_left
  refine ⟨isCompact_Icc.union isCompact_singleton, hsub, neg_feedback_complete, unit_interval,
    fun _ hy h0 ↦ unit_interval.mem_of_subset hsub hy h0, ?_⟩
  intro h
  have hx : IsSolution field (fun t ↦ Real.exp (-t) * 4) := by
    intro t _
    simpa [field, closedLoop, integrator] using
      ((hasDerivAt_id' t).neg.exp.mul_const (4 : ℝ)).hasDerivWithinAt (s := Ici 0)
  have hbad := h _ hx (by simp [X]) (Real.log 2) (Real.log_nonneg one_le_two)
  norm_num [X, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hbad

end

end StateDomainTest
