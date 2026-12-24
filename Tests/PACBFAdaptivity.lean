module

import Examples.PACBFAdaptivity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Example 6.2, adaptive input authority and actual trajectories -/

open Set SafeAutonomyCBF Examples.ACC Examples.ACC.PACBF

namespace PACBFAdaptivity

noncomputable section

/-- Gap one, closing speed one, ψ₁ = 0. The same ν = 4 covers the entire
box for |e| ≤ 1. The nominal ν = 3 fails at the upper endpoint. -/
theorem common :
    level 1 1 (2, 2) 1 = 0 ∧ threshold 1 1 (2, 2) 1 2 1 = 4 ∧
    (∀ u ∈ Icc (-1) 2, robust 1 (-1) 2 1 (2, 2) 1 4 u 1) ∧
    accepts 1 (-1) 2 1 (2, 2) 1 3 1 2 ∧ ¬robust 1 (-1) 2 1 (2, 2) 1 3 2 1 := by
  have ht : threshold 1 1 (2, 2) 1 2 1 = 4 := by
    norm_num [threshold, max_def, gap, rel]
  refine ⟨by norm_num [level, gap, rel], ht, ?_, ?_, ?_⟩
  · intro u hu
    rw [← ht]
    exact common_input zero_le_one (by norm_num [gap]) hu
  · norm_num [accepts, row, level, mem_Icc, gap, rel]
  · rw [robust_iff zero_le_one]
    norm_num [mem_Icc, rel, gap]

/-- With this input box the sharp auxiliary cap for existence is one. -/
theorem sharp_cap (N : ℝ) :
    (∃ u ν, ν ≤ N ∧ robust 1 (-1) 2 1 (2, 2) 1 ν u 1) ↔ 1 ≤ N := by
  rw [capped_iff N zero_le_one (by norm_num [gap])]
  norm_num [gap, rel]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- At equal speeds and zero gap even a nonnegative first level and
an unlimited auxiliary control cannot accommodate positive acceleration. -/
theorem contact :
    level 1 1 (1, 1) 1 = 0 ∧ accepts 1 0 1 1 (1, 1) 1 (-1) 1 0 ∧
    ¬(∃ ν, accepts 1 0 1 1 (1, 1) 1 ν 1 1) := by
  refine ⟨by norm_num [level, rel, gap], by norm_num [accepts, mem_Icc, row, level, rel, gap],
    ?_⟩
  simp only [← robust_zero]
  rw [boundary_iff le_rfl (by norm_num [gap])]
  norm_num [mem_Icc, rel]

/-- Even with p = 1 and equal speeds there is no common cap in any
right neighborhood of the boundary when the acceleration box is [1, 2]. -/
theorem shrinking (N ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ Ioo 1 (1 + ε), (∃ ν, accepts 1 1 2 1 (1, z) 1 ν 1 1) ∧
      ¬∃ u ν, ν ≤ N ∧ accepts 1 1 2 1 (1, z) 1 ν 1 u := by
  simp only [← robust_zero]
  exact no_uniform_cap 1 N (by norm_num) le_rfl (by norm_num) hε

/-- An actual solution with p = 0 initially and ψ₁ = 0, on any horizon.
The terminal penalty is fixed to one in this example. -/
theorem nominal (d : ℝ) :
    let x : ℝ → ℝ × ℝ := fun _ ↦ (1, 2)
    let k : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    IsSolutionOn ((sys 1 (-1) 2).closedLoop k) x (Icc 0 d) ∧
    (∀ t ∈ Icc 0 d, row 1 1 (x t) t 1 1 (k (t, x t)) = 1 + t) ∧
    ∀ t ∈ Icc 0 d, 0 ≤ level 1 1 (x t) t ∧ 1 < (x t).2 := by
  intro x k
  have hx : IsSolutionOn ((sys 1 (-1) 2).closedLoop k) x (Icc 0 d) := by
    intro t _
    rw [dynamics, show rel 1 (x t) = 0 by norm_num [rel, x]]
    exact (hasDerivAt_const t ((1, 2) : ℝ × ℝ)).hasDerivWithinAt
  have hr (t : ℝ) : row 1 1 (x t) t 1 1 (k (t, x t)) = 1 + t := by
    rw [equation_6_15]
    norm_num [x, k, gap, rel]
  have hu (t : ℝ) (ht : t ∈ Icc 0 d) : accepts 1 (-1) 2 1 (x t) t 1 1 (k (t, x t)) := by
    rw [accepts, hr]
    exact ⟨by norm_num [k, mem_Icc], add_nonneg zero_le_one ht.1, zero_le_one,
      add_nonneg zero_le_one ht.1⟩
  have hs := strict_nominal_on (p := id) (ν := fun _ ↦ 1) hx
    (fun t _ ↦ hasDerivWithinAt_id t _) le_rfl (by norm_num [x])
    (by norm_num [level, rel, gap, x]) hu
  exact ⟨hx, fun t _ ↦ hr t, fun t ht ↦ (hs t ht).2⟩

/-- The lead and ego speeds are 1+t. Acceleration u = 1 is in the moving
box [1-t, 1+t], while e = 1 offsets -u and is covered by ρ = 2.
The auxiliary dynamics p = 2+t, ν = 1 satisfy the robust row on every
closed prefix. The worst-case row is tight at the initial instant. -/
theorem moving_box (d : ℝ) :
    let x : ℝ → ℝ × ℝ := fun t ↦ (1 + t, 2)
    (∀ t ∈ Icc 0 d,
      robust (1 + t) (1 - t) (1 + t) 1 (x t) (2 + t) 1 1 2) ∧
    ∀ t ∈ Icc 0 d, 0 ≤ level (1 + t) 1 (x t) (2 + t) ∧ 1 < (x t).2 := by
  intro x
  have hu (t : ℝ) (ht : t ∈ Icc 0 d) :
      robust (1 + t) (1 - t) (1 + t) 1 (x t) (2 + t) 1 1 2 := by
    rw [robust_iff (by norm_num)]
    norm_num [x, mem_Icc, gap, rel]
    exact ⟨ht.1, by linarith [ht.1], by linarith [ht.1]⟩
  have hg (t : ℝ) (_ : t ∈ Icc 0 d) : HasDerivWithinAt (fun s ↦ gap 1 (x s))
      (rel (1 + t) (x t)) (Icc 0 d) t := by
    rw [show rel (1 + t) (x t) = 0 by simp [x, rel]]
    exact (hasDerivAt_const t ((2 : ℝ) - 1)).hasDerivWithinAt
  have hr (t : ℝ) (_ : t ∈ Icc 0 d) : HasDerivWithinAt (fun s ↦ rel (1 + s) (x s))
      (-1 + 1) (Icc 0 d) t := by
    simpa [rel, x] using
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt (s := Icc 0 d)
  have hs := strict_gap_on (ν := fun _ ↦ 1) (u := fun _ ↦ 1) (ρ := fun _ ↦ 2)
    (e := fun _ ↦ 1) (p := fun s ↦ 2 + s) (lo := fun s ↦ 1 - s)
    (hi := fun s ↦ 1 + s) (vp := fun s ↦ 1 + s) hg hr
    (fun t _ ↦ ((hasDerivAt_id' t).const_add 2).hasDerivWithinAt)
    (by norm_num [mem_Icc]) (by norm_num) (by norm_num [x])
    (by norm_num [x, level, gap, rel]) hu
  exact ⟨hu, fun t ht ↦ (hs t ht).2⟩

end

end PACBFAdaptivity
