module

import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Initial gains for x' = −1, b(t, x) = x at x₀ = 1 -/

open Set SafeAutonomyCBF

namespace InitialGainTests

noncomputable section

def drift (_ : ℝ × ℝ) : ℝ := -1

theorem first (α : ℕ → ℝ → ℝ) :
    hobfPsi drift Prod.snd α 1 = fun p ↦ -1 + α 0 p.2 := by
  funext p
  rw [show 1 = 0 + 1 by rfl, hobfPsi_succ, hobfPsi_zero]
  simp only [totalDerivative, fderiv_snd]
  rfl

/-- The first slope must exceed 1 to make the next level strictly positive. -/
theorem threshold (k : ℝ) :
    1 < k ↔ 0 < k ∧ 0 < hobfPsi drift Prod.snd (fun _ r ↦ k * r) 1 (0, 1) := by
  have h := linearGain_pos_iff (d := -1) (k := k) (y := 1) one_pos
  norm_num [first] at h ⊢
  exact h

/-- Apply the finite-order construction to the actual first two derivatives. -/
theorem strict :
    ∃ k : ℕ → ℝ, (∀ j, ClassKOn (fun r ↦ k j * r) (Ici 0)) ∧
      ∀ i < 3, 0 < hobfPsi drift Prod.snd (fun j r ↦ k j * r) i (0, 1) := by
  have hd : ∀ k : ℕ → ℝ, (∀ j, 0 < k j) → ∀ i, i + 1 < 3 →
      DifferentiableAt ℝ (hobfPsi drift Prod.snd (fun j r ↦ k j * r) i) (0, 1) := by
    intro k _ i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
    · exact differentiableAt_snd
    · rw [first]
      exact (differentiableAt_snd.const_mul (k 0)).const_add (-1)
  obtain ⟨k, hk, _, hlevels⟩ := exists_strict_initial_gains one_pos hd
  exact ⟨k, fun j ↦ classKOn_linearGain (hk j) _, hlevels⟩

/-- At the threshold ψ₁ vanishes. Every normalized second gain leaves ψ₂ = −1.
Only the three-level intersection tests this negative value. -/
theorem boundary {α : ℕ → ℝ → ℝ} (h₀ : α 0 = id) (h₁ : α 1 0 = 0) :
    1 ∈ hobfIntersection drift Prod.snd α 2 0 ∧
    hobfPsi drift Prod.snd α 2 (0, 1) = -1 ∧
    1 ∉ hobfIntersection drift Prod.snd α 3 0 := by
  have he : hobfPsi drift Prod.snd α 1 = fun p ↦ -1 + p.2 := by
    rw [first, h₀]
    rfl
  have hy : hobfPsi drift Prod.snd α 1 (0, 1) = 0 := by rw [he]; norm_num
  have hd : totalDerivative drift (hobfPsi drift Prod.snd α 1) (0, 1) = -1 := by
    rw [he, totalDerivative, fderiv_const_add, fderiv_snd]
    rfl
  refine ⟨mem_hobfIntersection_iff.mpr ?_, (hobfPsi_succ_of_eq_zero h₁ hy).trans hd,
    notMem_hobfIntersection_of_zero_of_neg (by decide) h₁ hy (by rw [hd]; norm_num)⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact zero_le_one
  · exact hy.ge

/-- Choosing slopes 2 and 3 successively gives unit margin at every initial level. -/
theorem selected :
    let α := fun (i : ℕ) (r : ℝ) ↦ (if i = 0 then 2 else 3) * r
    hobfPsi drift Prod.snd α 0 (0, 1) = 1 ∧
    hobfPsi drift Prod.snd α 1 (0, 1) = 1 ∧
    hobfPsi drift Prod.snd α 2 (0, 1) = 1 := by
  intro α
  have he : hobfPsi drift Prod.snd α 1 = fun p ↦ -1 + 2 * p.2 := by
    rw [first]
    rfl
  have hy : hobfPsi drift Prod.snd α 1 (0, 1) = 1 := by rw [he]; norm_num
  have hd : totalDerivative drift (hobfPsi drift Prod.snd α 1) (0, 1) = -2 := by
    rw [he, totalDerivative, fderiv_const_add, fderiv_const_mul differentiableAt_snd, fderiv_snd]
    change (2 : ℝ) * -1 = -2
    norm_num
  refine ⟨rfl, hy, ?_⟩
  change totalDerivative drift (hobfPsi drift Prod.snd α 1) (0, 1) +
    α 1 (hobfPsi drift Prod.snd α 1 (0, 1)) = 1
  rw [hd, hy]
  norm_num [α]

end

end InitialGainTests
