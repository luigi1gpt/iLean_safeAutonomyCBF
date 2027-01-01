module

import ILeanSafeAutonomyCBF.Synthesis.RecoveryOptimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Common input and positive-rate floors

A nonzero minimal slack is essential for the optimal input in this test.
The two-row test contrasts individual and simultaneous recovery.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Recovery

namespace RecoveryProgram

noncomputable section

def base : PointProblem ℝ where
  hard := Icc (-1) 1
  residual := id
  effort u := u ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def Q : Program ℝ := ⟨base, id, 4⟩

theorem domain (u : ℝ) : u ∈ Q.positive ↔ 0 < u ∧ u ≤ 1 := by
  change (-1 ≤ u ∧ u ≤ 1) ∧ 0 < u ↔ _
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩

theorem canonical : Q.Feasible (Q.canonical 1) :=
  (Q.canonical_iff 1).mpr ((domain 1).mpr ⟨one_pos, le_rfl⟩)

theorem exists_pair : ∃ z, Q.Feasible z :=
  Q.feasible_iff.mpr ⟨1, (domain _).mpr ⟨one_pos, le_rfl⟩⟩

theorem floor_iff {ε : ℝ} (he : 0 < ε) :
    (∃ z, Q.Guarded ε z) ↔ ε ≤ 1 := by
  rw [Q.guarded_iff he]
  exact ⟨fun ⟨_, h, h'⟩ ↦ h'.trans h.2, fun h ↦ ⟨1, ⟨by norm_num, le_rfl⟩, h⟩⟩

theorem lower (z : (ℝ × ℝ) × ℝ) (hz : Q.Feasible z) :
    Q.reduced z.1.1 ≤ Q.cost z :=
  Q.reduced_le (by change (0 : ℝ) ≤ 4; norm_num) hz

theorem rate_reward : Q.IsOptimal (Q.canonical 1) := by
  apply (Q.reward_gap_iff (by change (0 : ℝ) ≤ 4; norm_num) ((Q.canonical_iff _).mp canonical)).mpr
  intro v hv
  have hp := (domain v).mp hv
  change 4 * (v - 1) ≤ (v ^ 2 + 1 * max 0 v ^ 2) - (1 ^ 2 + 1 * max 0 1 ^ 2)
  rw [max_eq_right hp.1.le, max_eq_right zero_le_one]
  linarith [sq_nonneg (v - 1)]

theorem minimizes : IsMinOn Q.reduced Q.positive 1 :=
  ((Q.canonical_optimal_iff (by change (0 : ℝ) ≤ 4; norm_num) 1).mp rate_reward).2

theorem guarded : ∃ z, Q.GuardedOptimal (1 / 2) z := by
  apply Q.guarded_attainment (by norm_num) (by change (0 : ℝ) ≤ 4; norm_num)
    isCompact_Icc continuous_id _ ((floor_iff (by norm_num)).mpr (by norm_num))
  change Continuous (fun u : ℝ ↦ (u ^ 2 + 1 * max 0 u ^ 2) - 4 * u)
  exact ((continuous_id.pow 2).add
    (continuous_const.mul ((continuous_const.sup continuous_id).pow 2))).sub
    (continuous_const.mul continuous_id)

def opposite (i : Bool) (u : ℝ) : ℝ := if i then u else -u

theorem separate :
    (∀ i, ∃ u ∈ base.hard, 0 < opposite i u) ∧
    ¬ ∃ u δ c, base.Feasible (u, δ) ∧ 0 < c ∧ ∀ i, c ≤ opposite i u := by
  constructor
  · rintro (_ | _)
    · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by norm_num [opposite]⟩
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num [opposite]⟩
  · rw [Program.common_rate_iff]
    rintro ⟨u, _, h⟩
    have h₁ : 0 < u := h true
    have h₂ : 0 < -u := h false
    linarith

theorem shared : ∃ u δ c, base.Feasible (u, δ) ∧ 0 < c ∧
    ∀ i, c ≤ 1 + opposite i u :=
  (Program.common_rate_iff base (fun i u ↦ 1 + opposite i u)).mpr
    ⟨0, ⟨by norm_num, by norm_num⟩, by intro i; simp [opposite]⟩

end

end RecoveryProgram
