module

import ILeanSafeAutonomyCBF.Invariance.Nagumo
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Closed intervals, time rays and finite escape -/

open Set SafeAutonomyCBF

section Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {C : Set E} {a b c : ℝ}

example : IsForwardInvariantOn F C a a := isForwardInvariantOn_self F C a

example (h : ∀ t ≥ 0, IsForwardInvariantOn F C 0 t) : IsForwardInvariant F C :=
  isForwardInvariantFrom_zero_iff.mp (isForwardInvariantFrom_of_forall_on h)

example (h : IsForwardInvariant F C)
    (extend : ∀ x, IsSolutionOn F x (Icc 0 b) → x 0 ∈ C →
      ∃ y, IsSolution F y ∧ EqOn x y (Icc 0 b)) :
    IsForwardInvariantOn F C 0 b :=
  (isForwardInvariantFrom_zero_iff.mpr h).on_of_extension extend

example (h₁ : IsForwardInvariantOn F C a b) (h₂ : IsForwardInvariantOn F C b c)
    (hab : a ≤ b) (hbc : b ≤ c) {x : ℝ → E}
    (hx : IsSolutionOn F x (Icc a c)) (ha : x a ∈ C) :
    IsSolutionOn F x (Icc b c) ∧ ∀ t ∈ Icc b c, x t ∈ C :=
  (h₁.trans h₂ hab hbc).restrict_solution hx ha (Icc_subset_Icc hab le_rfl)

end Interval

namespace IntervalEscape

noncomputable section

/-- For x' = x², the zero solution is global, but the trajectory from 1
reaches 2 at time 1/2 and cannot be continued through time 1. -/
def field (p : ℝ × ℝ) : ℝ := p.2 ^ 2

theorem zero_solution : IsSolution field (fun _ ↦ 0) := by
  intro t _
  simpa [field] using (hasDerivWithinAt_const (x := t) (s := Ici 0) (0 : ℝ))

-- If a global solution reaches a value greater than 1, it stays above 1 for
-- one more time unit. Its reciprocal would have to decrease at rate 1.
theorem ray_safe : IsForwardInvariant field (Iic 1) := by
  intro x hx _ t ht
  change x t ≤ 1
  by_contra! h
  have hd (s : ℝ) (hs : s ∈ Icc t (t + 1)) :
      HasDerivWithinAt x (x s ^ 2) (Icc t (t + 1)) s :=
    (hx s (ht.trans hs.1)).mono (fun _ hr ↦ ht.trans hr.1)
  have hl := nonneg_of_deriv_nonneg_of_neg_on (a := t) (b := t + 1)
    (y := fun s ↦ x s - 1) (dy := fun s ↦ x s ^ 2)
    (sub_nonneg.mpr h.le) (fun s hs ↦ (hd s hs).sub_const 1) (fun s _ _ ↦ sq_nonneg _)
  have hp (s : ℝ) (hs : s ∈ Icc t (t + 1)) : 0 < x s :=
    lt_of_lt_of_le zero_lt_one (sub_nonneg.mp (hl s hs))
  have hrec (s : ℝ) (hs : s ∈ Icc t (t + 1)) :
      HasDerivWithinAt (fun r ↦ (x r)⁻¹) (-1) (Icc t (t + 1)) s := by
    simpa only [neg_div, div_self (pow_ne_zero 2 (hp s hs).ne')] using!
      (hd s hs).inv (hp s hs).ne'
  have hu := nonneg_of_deriv_nonneg_of_neg_on (a := t) (b := t + 1)
    (y := fun s ↦ (x t)⁻¹ - (s - t) - (x s)⁻¹) (dy := fun _ ↦ -1 - -1)
    (by simp)
    (fun s hs ↦ (((hasDerivWithinAt_id s _).sub_const t).const_sub _).sub (hrec s hs))
    (fun _ _ _ ↦ le_of_eq (sub_self _).symm)
  have hm : t + 1 ∈ Icc t (t + 1) := right_mem_Icc.mpr (by linarith)
  linarith [hu _ hm, inv_lt_one_of_one_lt₀ h, inv_pos.mpr (hp _ hm)]

theorem interval_unsafe : ¬ IsForwardInvariantOn field (Iic 1) 0 (1 / 2) := by
  intro h
  have hsol : IsSolutionOn field (fun t ↦ (1 - t)⁻¹) (Icc 0 (1 / 2)) := by
    intro t ht
    have hn : 1 - t ≠ 0 := by linarith [ht.2]
    simpa [field, inv_pow] using!
      (((hasDerivWithinAt_id t (Icc 0 (1 / 2))).const_sub 1).inv hn)
  have hbad := h _ hsol (by simp) (1 / 2) (right_mem_Icc.mpr (by norm_num))
  norm_num at hbad

theorem ray_does_not_imply_interval :
    IsForwardInvariant field (Iic 1) ∧ IsSolution field (fun _ ↦ 0) ∧
      ¬ IsForwardInvariantOn field (Iic 1) 0 (1 / 2) :=
  ⟨ray_safe, zero_solution, interval_unsafe⟩

/-- Counterexample 16 also shows why necessity needs a solution through the
tested boundary point. The global zero solution does not start at 1. -/
theorem no_boundary_solution :
    IsForwardInvariant field (safeSet (fun z : ℝ ↦ 1 - z)) ∧
    fderiv ℝ (fun z : ℝ ↦ 1 - z) 1 (field (0, 1)) < 0 ∧
    ¬ ∃ x, IsSolution field x ∧ x 0 = 1 := by
  have hinv : IsForwardInvariant field (safeSet (fun z : ℝ ↦ 1 - z)) := by
    rw [show safeSet (fun z : ℝ ↦ 1 - z) = Iic 1 by ext z; simp [safeSet, sub_nonneg]]
    exact ray_safe
  have hd := (hasDerivAt_id' (1 : ℝ)).const_sub 1
  have hneg : fderiv ℝ (fun z : ℝ ↦ 1 - z) 1 (field (0, 1)) < 0 := by
    rw [fderiv_eq_deriv_mul, hd.deriv]
    norm_num [field]
  refine ⟨hinv, hneg, fun hex ↦ hneg.not_ge ?_⟩
  exact (isForwardInvariantFrom_zero_iff.mpr hinv).boundary_nonneg
    hd.differentiableAt (sub_self 1) hex

end

end IntervalEscape
