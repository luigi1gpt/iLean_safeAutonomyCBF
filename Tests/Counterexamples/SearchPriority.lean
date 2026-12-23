module

import ILeanSafeAutonomyCBF.Learning.ParameterSearch
import all Tests.Offline
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! # Counterexample 107: a measured zero secant enables two legacy outcomes

The same one-dimensional measurement and search step allow the legacy
relation to keep the incumbent or move to a strictly better point. Both
results still satisfy its verified-output invariant.
-/

open Set SafeAutonomyCBF.Learning OfflineTests

namespace SearchPriorityTests

noncomputable section

/-- Positive and negative examples for each of two disjoint balanced samples. -/
theorem balanced :
    Search.Balanced A 1 (fun _ ↦ 3) (fun _ ↦ 0) ∧
    Search.Balanced A 1 (fun _ ↦ 2) (fun _ ↦ 1 / 2) ∧
    A.Fits H {0, 1 / 2, 2, 3} := by
  have hpos (p : ℝ) (hp : p ∈ Icc (1 : ℝ) 3) : A.label p = some 1 :=
    Offline.label_positive_iff.mpr ⟨⟨zero_le_one.trans hp.1, hp.2⟩, hp.1⟩
  have hneg (p : ℝ) (hp : p ∈ Ico (0 : ℝ) 1) : A.label p = some (-1) :=
    Offline.label_negative_iff.mpr ⟨⟨hp.1, hp.2.le.trans (by norm_num)⟩, hp.2.not_ge⟩
  refine ⟨⟨Nat.one_pos, fun _ ↦ ⟨hpos _ (by norm_num), hneg _ (by norm_num)⟩⟩,
    ⟨Nat.one_pos, fun _ ↦ ⟨hpos _ (by norm_num), hneg _ (by norm_num)⟩⟩, ?_⟩
  intro p hp
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [A, H]

theorem incumbent : A.Verified (3, 1) := by
  refine ⟨by norm_num [A], by norm_num [A], ?_⟩
  simpa only [show ((3 : ℝ) - 2) ^ 2 = 1 by norm_num] using measured 3

/-- The perturbation is a successful measurement, even though H rejects it. -/
theorem perturbed : A.Verified (1, 1) ∧ H 1 < 0 := by
  refine ⟨⟨by norm_num [A], by norm_num [A], ?_⟩, by norm_num [H]⟩
  simpa only [show ((1 : ℝ) - 2) ^ 2 = 1 by norm_num] using measured 1

theorem secant_zero : Secant A (3, 1) 1 (-2) 0 := by
  refine ⟨by norm_num, 1, ?_, by norm_num⟩
  norm_num [smul_eq_mul]
  exact perturbed.1

/-- No missed measurements or zero filling: the only available slope is zero. -/
theorem slope_iff (s : ℝ) : Secant A (3, 1) 1 (-2) s ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun he ↦ he.symm ▸ secant_zero⟩
  obtain ⟨_, d, h, hs⟩ := h
  norm_num [smul_eq_mul] at h
  have hd : d = 1 := h.2.2.unique perturbed.1.2.2
  simpa [hd] using hs

theorem measured_zero :
    (search (some 0)).UsesSecants A (fun _ : Unit ↦ 1) (fun _ ↦ -2) 1 (3, 1) :=
  ⟨⟨(), 0, secant_zero⟩, fun _ ↦ .inl secant_zero⟩

/-- The realized score has nonzero derivative, including from within the domain. -/
theorem true_derivative :
    (∀ p d, (A.observe p).Score d ↔ d = (p - 2) ^ 2) ∧
    HasDerivAt (fun p : ℝ ↦ (p - 2) ^ 2) 2 3 ∧
    HasDerivWithinAt (fun p : ℝ ↦ (p - 2) ^ 2) 2 A.domain 3 ∧
    ¬ Secant A (3, 1) 1 (-2) 2 := by
  have h : HasDerivAt (fun p : ℝ ↦ (p - 2) ^ 2) 2 3 := by
    have hs : HasDerivAt (fun p : ℝ ↦ p - 2) 1 3 := (hasDerivAt_id' _).sub_const _
    have hh := hs.pow 2
    norm_num at hh
    exact hh
  exact ⟨fun p _ ↦ ⟨fun hd ↦ hd.unique (measured p), fun he ↦ he.symm ▸ measured p⟩,
    h, h.hasDerivWithinAt, fun hs ↦ (by norm_num : (2 : ℝ) ≠ 0) ((slope_iff 2).mp hs)⟩

/-- The guided LP with the measured zero objective admits direction -1. -/
theorem guided : MinimizesSlope (guidedDirections H id (Icc (-1) 1) 3) 0 (-1) := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (3 : ℝ)).sub_const (3 / 2)
  refine ⟨⟨by norm_num, hd.differentiableAt, ?_⟩, isMinOn_iff.mpr (fun _ _ ↦ le_rfl)⟩
  unfold H
  erw [hd.fderiv]
  change (0 : ℝ) ≤ -1 + (3 - 3 / 2)
  norm_num

theorem proposal : (search (some 0)).Proposes A 1 3 2 := by
  refine ⟨0, -1, rfl, guided, .inl ?_⟩
  norm_num [search, smul_eq_mul, A]

theorem improves : Search.Improves A (3, 1) (2, 0) :=
  ⟨retained.1, zero_le_one⟩

theorem stays : (search (some 0)).Run A 1 (3, 1) (3, 1) := .stationary rfl

theorem moves : (search (some 0)).Run A 1 (3, 1) (2, 0) :=
  .update (y := (2, 0)) proposal improves (.done _)

/-- Both legacy conclusions hold for the very same measured estimate.
The first incumbent is strictly worse than the returned global minimizer. -/
theorem overlap :
    (search (some 0)).UsesSecants A (fun _ : Unit ↦ 1) (fun _ ↦ -2) 1 (3, 1) ∧
    (search (some 0)).Run A 1 (3, 1) (3, 1) ∧
    (search (some 0)).Run A 1 (3, 1) (2, 0) ∧
    ¬ Offline.Best A.Verified (3, 1) ∧ Offline.Best A.Verified (2, 0) := by
  refine ⟨measured_zero, stays, moves, ?_, retained⟩
  exact fun h ↦ (by norm_num : ¬ (1 : ℝ) ≤ 0) (h.2 _ retained.1)

theorem verified :
    (A.Verified (3, 1) ∧ (1 : ℝ) ≤ 1) ∧ (A.Verified (2, 0) ∧ (0 : ℝ) ≤ 1) :=
  ⟨stays.verified incumbent, moves.verified incumbent⟩

end

end SearchPriorityTests
