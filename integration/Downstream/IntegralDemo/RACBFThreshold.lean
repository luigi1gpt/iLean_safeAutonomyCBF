module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A different braking law and a sharp uniform threshold

The independent plant has acceleration u − v/10 on the box [−D,2].
Both chains have gains (1/2,2), the reserve is 2, the lead speed is 6,
and the disturbance budgets are (1,1/2). The slack is needed even at
the point where the two hard rows determine both inputs uniquely.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.RACBF.Gap

namespace IntegralDemo.RACBFThreshold

noncomputable section

def acc (v u : ℝ) := u - v / 10

def program (D v b r q : ℝ) : PointProblem (ℝ × ℝ) where
  hard := {w | w.1 ∈ Icc (-D) 2 ∧ 0 ≤ aux (1/2) 2 2 r q w.2 ∧
    0 ≤ main (1/2) 2 1 (1/2) b (6 - v) r q (acc v w.1) w.2}
  residual w := 1 + w.2
  effort w := w.1 ^ 2 + w.2 ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def available (D v b r q : ℝ) := (program D v b r q).IsFeasible
def minimumAcc (D v : ℝ) := acc v (-D)

theorem point_iff {D : ℝ} (hD : 0 ≤ D) (v b r q : ℝ) :
    available D v b r q ↔
      minimumAcc D v ≤ cap (1/2) 2 (1/2) 2 2 1 (1/2) b (6 - v) r q := by
  have hm : Monotone (acc v) := fun _ _ h ↦ by unfold acc; linarith
  have h := box_iff (1/2) 2 (1/2) 2 2 1 (1/2) b (6 - v) r q (-D) 2 hm
  rw [available, PointProblem.isFeasible_iff]
  constructor
  · rintro ⟨⟨u, ν⟩, hu, ha, hp⟩
    exact (h.mp ⟨u, hu, ν, ha, hp⟩).2
  · intro hx
    obtain ⟨u, hu, ν, ha, hp⟩ := h.mpr ⟨by linarith, hx⟩
    exact ⟨(u, ν), hu, ha, hp⟩

theorem worst (D : ℝ) (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 10) :
    floorMargin (1/2) 1 (1/2) 6 (minimumAcc D) 10 ≤
      floorMargin (1/2) 1 (1/2) 6 (minimumAcc D) v := by
  unfold floorMargin minimumAcc acc
  linarith [hv.2]

theorem critical (D : ℝ) :
    0 ≤ floorMargin (1/2) 1 (1/2) 6 (minimumAcc D) 10 ↔ 2 ≤ D := by
  unfold floorMargin minimumAcc acc
  constructor <;> intro h <;> linarith

theorem threshold {D : ℝ} (hD : 0 ≤ D) :
    CoversDomain (Ioc 0 10) (1/2) 2 1 6 (available D) ↔ 2 ≤ D := by
  exact (uniform_iff (V := 10) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (worst D) (fun v _ ↦ point_iff hD v)).trans (critical D)

theorem strict_threshold {D : ℝ} (hD : 0 ≤ D) :
    CoversStrict (Ioc 0 10) (1/2) 2 1 6 (available D) ↔ 2 ≤ D := by
  exact (uniform_strict_iff (V := 10) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (worst D) (fun v _ ↦ point_iff hD v)).trans (critical D)

theorem corner :
    Qualified (1/2) 2 1 12 (6 - 10) 2 0 ∧
    floorMargin (1/2) 1 (1/2) 6 (minimumAcc 2) 10 = 0 ∧
    CoversDomain (Ioc 0 10) (1/2) 2 1 6 (available 2) := by
  refine ⟨?_, ?_, (threshold (by norm_num)).mpr le_rfl⟩
  · norm_num [Qualified, level]
  · norm_num [floorMargin, minimumAcc, acc]

/-- The boundary requires full braking and a strictly positive slack. -/
theorem corner_command (u ν δ : ℝ) :
    (program 2 10 12 2 0).Feasible ((u, ν), δ) ↔ u = -2 ∧ ν = 0 ∧ 1 ≤ δ := by
  change (u ∈ Icc (-2 : ℝ) 2 ∧ 0 ≤ aux (1/2) 2 2 2 0 ν ∧
    0 ≤ main (1/2) 2 1 (1/2) 12 (6 - 10) 2 0 (acc 10 u) ν) ∧ 1 + ν ≤ δ ↔ _
  unfold aux main acc
  constructor
  · rintro ⟨⟨⟨hu, _⟩, ha, hm⟩, hs⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, hδ⟩
    norm_num [hδ]

/-- With D = 1, both lower levels are 1/8 yet no decision is feasible. -/
theorem inadequate :
    StrictQualified (1/2) 2 1 (25/2) (6 - 10) (9/4) 0 ∧
    ¬ available 1 10 (25/2) (9/4) 0 := by
  rw [point_iff zero_le_one]
  norm_num [StrictQualified, level, minimumAcc, acc, cap]

end

end IntegralDemo.RACBFThreshold
