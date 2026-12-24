module

import all Tests.PACBFDouble
import ILeanSafeAutonomyCBF.Adaptive.Strict
import ILeanSafeAutonomyCBF.Adaptive.ConstantChain
import Mathlib.Tactic.NormNum

/-! # Theorem 6.2 on actual solutions of the second-order model -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF PACBFDouble

namespace PACBFStrict

noncomputable section

private theorem stationary_start : coast 0 0 ∈ safe S A D 0 := by
  rw [safe_iff]
  norm_num [coast]

private theorem stationary_executes (r : ℝ) (t : ℝ) :
    (0 : ℝ × ℝ) ∈ PACBF.inputs S A D (value S A D) t (coast 0 t) r := by
  have h := chosen t (coast 0 t) r
  rw [show choose (coast 0 t) r = 0 by simp [choose, coast]] at h
  exact ⟨h.1, h.2.ge⟩

/-- The first high-order level may be zero. Even an unbounded last weight
does not affect the strictness of the physical output in this example. -/
theorem stationary (r : ℝ → ℝ) (hr : ∀ t ≥ 0, 0 ≤ r t) :
    (∀ t ≥ (0 : ℝ), 0 < (coast 0 t).1.1) ∧
      ∀ t, psi S A D 1 (coast 0 t) = 0 := by
  refine ⟨certificate.physical_pos regular signs (coast_solution 0)
    stationary_start ?_ hr (fun he ↦ absurd he (by decide))
    (fun t _ ↦ stationary_executes _ t), ?_⟩
  · change (0 : ℝ) < 1 + 0 * 0
    norm_num
  · simp [first, coast]

/-- Call the general inequality with the actual expanded row at order two. -/
example (d : ℝ) : ∀ t ∈ Icc (0 : ℝ) d, 0 < (coast 0 t).1.1 := by
  have h : IsPACBFWith S A D (printed S A D O) 0 := printed_certificate
  apply h.level_pos_on_of_le regular signs (r := fun _ ↦ 0)
    (IsSolutionOn.mono (T := Ici 0) (coast_solution 0) Icc_subset_Ici_self)
    stationary_start (show 0 < D.m by decide)
  · change (0 : ℝ) < 1 + 0 * 0
    norm_num
  · exact fun _ _ ↦ le_rfl
  · exact fun he ↦ absurd he (by decide)
  · rw [expansion]
    exact fun t _ ↦ stationary_executes 0 t
  · rw [expansion]
    exact fun _ _ ↦ le_rfl

/-- Keep the feedback and the dynamic auxiliary trajectory fixed while
selecting only the terminal weight. -/
theorem decay_equivalence :
    (∀ t ≥ (0 : ℝ), ∀ j < D.m, 0 < psi S A D j (decay t)) ↔
    ∃ r : ℝ → ℝ, ContinuousOn r (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ r t ∧ choose (decay t) 1 ∈
        PACBF.inputs S A D (value S A D) t (decay t) (r t) := by
  apply certificate.strict_iff regular signs decay_solution (decay_safe 0 le_rfl).2
    _ (fun t _ ↦ (chosen t (decay t) 1).1)
  · simp only [exact_value, choose, decay]
    fun_prop
  · intro j hj
    change j < 2 at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact zero_lt_one
    · simp [first, decay]

example : ∀ t ≥ (0 : ℝ), ∀ j < D.m, 0 < psi S A D j (decay t) :=
  decay_equivalence.mpr ⟨fun _ ↦ 1, continuousOn_const, fun t _ ↦
    ⟨zero_le_one, (chosen t (decay t) 1).1, (chosen t (decay t) 1).2.ge⟩⟩

example (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ → ℝ, (∀ j, 0 < p j) ∧
      (∀ j < m, Differentiable ℝ (constantLevel Real.exp p j)) ∧
      (∀ j < m, 0 < constantLevel Real.exp p j 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ constantLevel Real.exp p m t :=
  (positive_iff_exists_constantChain hm zero_le_one Real.contDiff_exp).mp
    (fun _ _ ↦ Real.exp_pos _)

end

end PACBFStrict
