module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Comparing two frozen programs at a zero terminal coefficient

The physical box is [-3, 5]. The auxiliary rate has a positive lower bound
and enters the first program with coefficient two. Both programs require
positive slack. We compare the feasible physical inputs for every real cap.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison

namespace IntegralDemo.AdaptiveBoundary

noncomputable section

def P : PACBF.Program (ℝ × ℝ) 1 where
  domain := {w | w.1 ∈ Icc (-3) 5 ∧ 1 ≤ w.2}
  offset w := w.1 - 5 + 2 * w.2
  slope := 0
  soft w _ := w.2 + 1
  cost z := z.1.1 ^ 2 + z.1.2 ^ 2 + z.2.1 ^ 2 + z.2.2 0 ^ 2

def R : PointProblem (ℝ × ℝ) where
  hard := {w | w.1 ∈ Icc (-3) 5 ∧ 1 ≤ w.2 ∧ w.2 ≤ w.1}
  residual w := w.2 + 1
  effort w := w.1 ^ 2 + w.2 ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem baseline : relaxationCommands R = Icc 1 5 := by
  ext u
  constructor
  · rintro ⟨ν, δ, ⟨hu, hv, hν⟩, _⟩
    exact ⟨le_trans hv hν, hu.2⟩
  · intro hu
    exact ⟨1, 2, ⟨⟨le_trans (by norm_num : (-3 : ℝ) ≤ 1) hu.1, hu.2⟩, le_rfl, hu.1⟩,
      by norm_num [R]⟩

theorem domain (u ν : ℝ) : (u, ν) ∈ P.domain ↔ u ∈ Icc (-3) 5 ∧ 1 ≤ ν := Iff.rfl

theorem offset (u ν : ℝ) : P.offset (u, ν) = u - 5 + 2 * ν := rfl

/-- Any permitted nonnegative multiplier suffices in the absence of a rate cap. -/
theorem free {G : Set ℝ} (hg : ∃ p ∈ G, 0 ≤ p) : penaltyCommands P G = Icc (-3) 5 := by
  exact zero_slope_full P rfl domain offset (by norm_num) hg

theorem negative : penaltyCommands P (Iio 0) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨⟨p, hp, hp₀⟩, _⟩ := (zero_slope_iff P u rfl).mp hu
  exact (show p < 0 from hp).not_ge hp₀

/-- The terminal multiplier is restricted to [3, 5], independently of M. -/
def U (M : ℝ) := penaltyCommands (auxCap P M) (Icc 3 5)

theorem admissible : ∃ p ∈ Icc (3 : ℝ) 5, 0 ≤ p := ⟨3, by norm_num, by norm_num⟩

theorem invariant (M : ℝ) : U M = penaltyCommands (auxCap P M) univ :=
  zero_slope_eq (auxCap P M) rfl admissible

theorem increasing : Monotone U := fun _ _ h ↦ auxCap_mono P h

theorem below {M : ℝ} (hm : M < 1) : U M = ∅ :=
  auxCap_empty P (fun u ν h ↦ ((domain u ν).mp h).2) hm

theorem projection {M : ℝ} (hm : 1 ≤ M) : U M = cut (-3) 5 (5 - 2 * M) :=
  auxCap_projection P rfl domain offset (by norm_num) admissible hm

theorem saturation (M : ℝ) : U M = Icc (-3) 5 ↔ 4 ≤ M := by
  rcases lt_or_ge M 1 with hm | hm
  · rw [below hm]
    refine iff_of_false (fun he ↦ ?_) (by linarith)
    have h : (0 : ℝ) ∈ Icc (-3) 5 := by norm_num
    rw [← he] at h
    exact h
  · rw [auxCap_full_iff (projection hm) (by norm_num) (by norm_num)]
    norm_num

/-- The comparison remains exact even when the two bounds on ν conflict. -/
theorem compare_all (M : ℝ) :
    (U M ⊂ relaxationCommands R ↔ M < 2) ∧
    (U M = relaxationCommands R ↔ M = 2) ∧
    (relaxationCommands R ⊂ U M ↔ 2 < M) := by
  rcases lt_or_ge M 1 with hm | hm
  · rw [below hm]
    have hs : ∅ ⊂ relaxationCommands R := empty_ssubset.mpr ⟨1, by rw [baseline]; norm_num⟩
    exact ⟨iff_of_true hs (by linarith),
      iff_of_false (Set.ssubset_iff_subset_ne.mp hs).2 (by linarith),
      iff_of_false (fun h ↦ hs.2 h.1) (by linarith)⟩
  · have h := auxCap_compare (projection hm) baseline (by norm_num) (by norm_num) (by norm_num)
    norm_num at h
    exact h

theorem witnesses :
    1 ∈ relaxationCommands R ∧ 1 ∉ U 1 ∧ U 2 = relaxationCommands R ∧
      -1 ∈ U 3 ∧ -1 ∉ relaxationCommands R := by
  rw [baseline, projection (M := 1) le_rfl, projection (M := 2) (by norm_num),
    projection (M := 3) (by norm_num)]
  norm_num [cut, max_def]

end

end IntegralDemo.AdaptiveBoundary
