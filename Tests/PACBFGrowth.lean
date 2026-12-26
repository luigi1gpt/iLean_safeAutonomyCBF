module

import ILeanSafeAutonomyCBF.Adaptive.Existence
import ILeanSafeAutonomyCBF.Dynamics.LocalGrowth
import all Tests.Counterexamples.PACBFContact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded PACBF feedback without a uniform state Lipschitz constant

Keep the scalar integrator and zero-dimensional auxiliary block of
counterexample 119. Saturating the product of time and state bounds
the velocity even though its state slope can be arbitrarily large.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Counterexamples.PACBFContact (S A D Z admissible row certificate regular signs)
open scoped NNReal

namespace PACBFGrowth

noncomputable section

def u (p : ℝ × ℝ × Z) := min (max (p.1 * p.2.1) 0) 1

def command (p : ℝ × ℝ × Z) : ℝ × Z := (u p, 0)

abbrev field := (joint S A).closedLoop command

theorem formula (p : ℝ × ℝ × Z) : field p = (u p, 0) := by
  change ((0 : ℝ) + 0 + u p, (0 : Z) + 0) = _
  simp

theorem local_field : LocallyLipschitz field := by
  have hd : ContDiff ℝ 1 (fun p : ℝ × ℝ × Z ↦ p.1 * p.2.1) := contDiff_fst.mul contDiff_snd.fst
  rw [show field = command from funext formula]
  exact ((hd.locallyLipschitz.max_const 0).min_const 1).prodMk (LocallyLipschitz.const _)

theorem bounds (p : ℝ × ℝ × Z) : u p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- Any proposed uniform constant fails at x = 1/t and x = 0 for t larger
than that constant. -/
theorem no_uniform : ¬ ∃ K : ℝ≥0, ∀ t ≥ (0 : ℝ), LipschitzWith K (fun y ↦ field (t, y)) := by
  rintro ⟨K, h⟩
  let t : ℝ := K + 1
  have ht : 0 < t := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  have hv := (h t ht.le).norm_le_mul (by simp [formula, u]) (t⁻¹, (0 : Z))
  simp only [formula, u, mul_inv_cancel₀ ht.ne', max_eq_left zero_le_one, min_self,
    Prod.norm_def, norm_zero, norm_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
    max_eq_left (inv_pos.mpr ht).le] at hv
  rw [← div_eq_mul_inv, le_div_iff₀ ht, one_mul] at hv
  exact (lt_add_one (K : ℝ)).not_ge hv

theorem complete : IsForwardCompleteFrom field 0 := by
  apply isForwardCompleteFrom_of_linearGrowth local_field
  intro b _
  refine ⟨1, fun s _ y ↦ ?_⟩
  rw [formula, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (bounds _).1, NNReal.coe_one, one_mul]
  exact (bounds _).2.trans (le_add_of_nonneg_right (norm_nonneg _))

theorem executes (t : ℝ) (y : ℝ × Z) :
    command (t, y) ∈ inputs S A D (value S A D) t y 0 := by
  obtain ⟨hl, hu⟩ := bounds (t, y)
  refine ⟨admissible _ y ⟨le_trans (by norm_num : (-2 : ℝ) ≤ 0) hl,
    hu.trans (by norm_num : (1 : ℝ) ≤ 2)⟩, ?_⟩
  rw [row, zero_mul, add_zero]
  exact hl

theorem global_safe {z : ℝ × Z} (hz : z ∈ safe S A D 0) :
    ∃ y, IsSolutionFrom field y 0 ∧ y 0 = z ∧
      ∀ t ≥ 0, y t ∈ safe S A D t ∧ 0 ≤ (y t).1 :=
  certificate.onSafe.exists_safe (k := command) (r := fun _ ↦ 0) regular signs
    (fun _ _ ↦ le_rfl) (fun y _ _ t _ ↦ executes t (y t)) (complete z) hz

end

end PACBFGrowth
