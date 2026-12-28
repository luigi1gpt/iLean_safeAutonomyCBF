module

import all IntegralDemo.GapMarginPath
import ILeanSafeAutonomyCBF.EventDriven.GapMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A limited force at the last hold and another feasible decision after reset

At event k the reference force changes from three to four. The force
window is active and the optimizer is 7/2. After the hold, use the
actual cumulative correction and recenter at the physical terminal state.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap SafeAutonomyCBF.SampledData

namespace IntegralDemo.GapMargin

noncomputable section

def box (v b : ℝ) : Gap.Box :=
  ⟨v, b, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20, by norm_num⟩

def stage (a r : ℝ) : Decision where
  A := A
  B := box 1 (5 + a)
  vertex := 21 / 20
  minimum := by
    refine ⟨by norm_num [Box.speeds, box], fun y hy ↦ ?_⟩
    have hm := hy.2
    norm_num [box] at hm
    norm_num [A]
    linarith
  lo := -10
  hi := 10
  ordered := by norm_num
  reference := r
  target := 1
  ε := 1
  ε_pos := by norm_num
  penalty := 1
  positive := by norm_num

def A₁ : Gap.Model := { A with h₁ := -(1 / 40), h₂ := 1 / 800 }

def terminal (a : ℝ) : Decision where
  A := A₁
  B := box v₁ (x₁ a)
  vertex := v₁ + 1 / 20
  minimum := by
    refine ⟨by norm_num [Box.speeds, box, v₁], fun y hy ↦ ?_⟩
    have hm := hy.2
    norm_num [box, v₁] at hm
    norm_num [A₁, A, v₁]
    linarith
  lo := -10
  hi := 10
  ordered := by norm_num
  reference := 4
  target := 1
  ε := 1
  ε_pos := by norm_num
  penalty := 1
  positive := by norm_num

theorem stage_reserve (a r : ℝ) :
    (stage a r).WindowReserve 3 (1 / 2) (5 + a) 1 0 := by
  constructor <;> norm_num [stage, box, A, max_def, min_def]

theorem terminal_reserve (a : ℝ) :
    (terminal a).WindowReserve (7 / 2) (19 / 20) (x₁ a) q₁ 0 := by
  constructor <;> norm_num [terminal, box, A₁, A, v₁, q₁, max_def, min_def]

theorem stage_opt {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Icc (3 : ℝ) 4) :
    (stage a r).qp.IsOptimal (r, 0) := by
  refine ⟨⟨?_, by norm_num [stage, Decision.qp, box]⟩, fun z _ ↦ ?_⟩
  · rw [Decision.hard_iff, (stage a r).minimum.robust_iff]
    norm_num [stage, A, box, Box.corner, Reading.gap, Gap.Model.row,
      Gap.Model.second, Gap.Model.rate]
    rcases hr with ⟨hl, hu⟩
    constructor
    · constructor <;> linarith
    · linarith
  · norm_num [PointProblem.cost, stage, Decision.qp, A]
    positivity

theorem cruise_opt {a : ℝ} (ha : 0 ≤ a) :
    ((stage a 3).limited 3 (1 / 2)).IsOptimal (3, 0) :=
  Decision.limited_optimal _ (stage_opt ha (by norm_num)) (by norm_num)

theorem change_opt {a : ℝ} (ha : 0 ≤ a) :
    ((stage a 4).limited 3 (1 / 2)).IsOptimal (7 / 2, 0) := by
  refine ⟨((stage a 4).limited_feasible_iff _ _ _).mpr ⟨⟨?_, ?_⟩, by norm_num⟩,
    fun z hz ↦ ?_⟩
  · exact (stage_opt (r := 7 / 2) ha (by norm_num)).1.1
  · norm_num [stage, Decision.qp, box]
  · have hj := (((stage a 4).limited_feasible_iff _ _ _).mp hz).2
    have hu : z.1 ≤ 7 / 2 := by linarith [(abs_le.mp hj).2]
    norm_num [PointProblem.cost, stage, Decision.limited, Decision.qp, A]
    nlinarith [sq_nonneg z.2, sq_nonneg (z.1 - 7 / 2)]

theorem active_limit {a : ℝ} (ha : 0 ≤ a) :
    (stage a 4).qp.IsOptimal (4, 0) ∧
    ¬ ((stage a 4).limited 3 (1 / 2)).Feasible (4, 0) ∧
    ((stage a 4).limited 3 (1 / 2)).IsOptimal (7 / 2, 0) := by
  refine ⟨stage_opt ha (by norm_num), ?_, change_opt ha⟩
  rw [Decision.limited_feasible_iff]
  norm_num

/-- The literal correction gives a nonzero terminal rate offset.
No extra hold after the target horizon is assumed. -/
theorem terminal_restart (k : ℕ) {z : ℝ × ℝ}
    (hf : ((terminal (clock.tick k)).limited (7 / 2) (19 / 20)).Feasible z) :
    GapReset.Inside ((data v₁).sample v₁
      (GapReset.update 0 (driftSum (sample k) (k + 1))) z.1) (1 / 20) (1 / 20) := by
  apply (data v₁).limited_restart (h := 0) (δ := driftSum (sample k) (k + 1))
    (base := 0) (K := 1 / 20) hf
  · rw [final_update]
    norm_num [GapReset.Data.sample, data, terminal, box]
  · rw [final_update]
    norm_num [GapReset.Data.sample, data, A]
  · norm_num [data]
  · norm_num [terminal, box]

end

end IntegralDemo.GapMargin
