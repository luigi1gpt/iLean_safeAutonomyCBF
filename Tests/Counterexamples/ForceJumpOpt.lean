module

import all Tests.Counterexamples.ForceJumpQP
import ILeanSafeAutonomyCBF.EventDriven.GapMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Attainment and non-attainment with the same effort and CLF slack

Eliminate the slack on the interval of interest. Forcing the second
decision to lie strictly between 2 and 4 preserves feasibility but loses
attainment. The cost values in the infimum include every feasible slack.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven

namespace Counterexamples.ForceJump

noncomputable section

theorem slack {u : ℝ} (hu : u ≤ 5) (b : ℝ) :
    (Q b).qp.bestSlack u = 11 - 2 * u := by
  rw [PointProblem.bestSlack, residual, max_eq_right (by linarith : 0 ≤ 11 - 2 * u)]

theorem reduced {u : ℝ} (hu : u ≤ 5) (b : ℝ) :
    (Q b).qp.reducedCost u = 5 * (5 - u) ^ 2 + 5 := by
  rw [PointProblem.reducedCost, cost, slack hu]
  dsimp
  ring

theorem decreasing (b : ℝ) : StrictAntiOn (Q b).qp.reducedCost (Iic 5) := by
  intro x hx y hy h
  rw [reduced hy, reduced hx]
  have h₁ : 0 ≤ 5 - y := sub_nonneg.mpr hy
  have h₂ : 5 - y < 5 - x := by linarith
  nlinarith only [pow_lt_pow_left₀ h₂ h₁ (by decide : 2 ≠ 0)]

/-- Changing only the hard set leaves slack elimination untouched. -/
theorem at_upper (b : ℝ) {S : Set ℝ} {h : ℝ}
    (hh : IsGreatest S h) (hle : h ≤ 5) (z : ℝ × ℝ) :
    ({ (Q b).qp with hard := S } : PointProblem ℝ).IsOptimal z ↔ z = (h, 11 - 2 * h) := by
  let P : PointProblem ℝ := { (Q b).qp with hard := S }
  have opt : P.IsOptimal (h, P.bestSlack h) := by
    apply (P.isOptimal_bestSlack_iff h).mpr
    refine ⟨hh.1, isMinOn_iff.mpr fun w hw ↦ ?_⟩
    exact (decreasing b).antitoneOn ((hh.2 hw).trans hle) hle (hh.2 hw)
  constructor
  · intro hz
    change P.IsOptimal z at hz
    have hs : z.2 = (Q b).qp.bestSlack z.1 := hz.slack (by exact zero_lt_one)
    have hu : z.1 = h := by
      apply (hh.2 hz.1.1).eq_or_lt.resolve_right
      intro hlt
      have hlt' : P.reducedCost h < P.reducedCost z.1 :=
        decreasing b (hlt.le.trans hle) hle hlt
      exact hlt'.not_ge ((P.reducedCost_le hz.1.2).trans (hz.2 _ opt.1))
    exact Prod.ext hu (hs.trans (by rw [hu, slack hle]))
  · rintro rfl
    rw [← slack hle b]
    exact opt

theorem original₀ (z : ℝ × ℝ) : (Q b₀).qp.IsOptimal z ↔ z = (3, 5) := by
  have hg : IsGreatest (Q b₀).qp.hard 3 := by
    rw [hard₀]
    exact isGreatest_Icc (by norm_num)
  simpa only [show (11 : ℝ) - 2 * 3 = 5 by norm_num] using!
    at_upper b₀ hg (by norm_num) z

theorem original₂ (z : ℝ × ℝ) : (Q (b₀ + 2)).qp.IsOptimal z ↔ z = (5, 1) := by
  have hg : IsGreatest (Q (b₀ + 2)).qp.hard 5 := by
    rw [hard₂]
    exact isGreatest_Icc (by norm_num)
  simpa only [show (11 : ℝ) - 2 * 5 = 1 by norm_num] using!
    at_upper (b₀ + 2) hg le_rfl z

def strict : PointProblem ℝ := { (Q (b₀ + 2)).qp with hard := Ioo 2 4 }

theorem strict_feasible : strict.Feasible (3, 5) :=
  ⟨by norm_num [strict], ((original₀ _).mpr rfl).1.2⟩

theorem strict_bound {z : ℝ × ℝ} (hz : strict.Feasible z) : 10 < strict.cost z := by
  have hu : z.1 < 4 := hz.1.2
  have ht : strict.reducedCost 4 < strict.reducedCost z.1 :=
    decreasing (b₀ + 2) (show z.1 ≤ 5 by linarith) (by norm_num : (4 : ℝ) ≤ 5) hu
  have he : strict.reducedCost 4 = 10 := by
    change (Q (b₀ + 2)).qp.reducedCost 4 = 10
    rw [reduced (by norm_num)]
    norm_num
  exact he ▸ ht.trans_le (strict.reducedCost_le hz.2)

theorem strict_inf : IsGLB (strict.cost '' strict.feasibleSet) 10 := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact (strict_bound hz).le
  intro y hy
  by_contra! hy'
  let d := min (1/2 : ℝ) ((y - 10) / 16)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd₁ : d ≤ 1/2 := min_le_left _ _
  have hd₂ : d ≤ (y - 10) / 16 := min_le_right _ _
  have hw : (4 - d, strict.bestSlack (4 - d)) ∈ strict.feasibleSet :=
    ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, le_max_right _ _⟩
  have hm : y ≤ (Q (b₀ + 2)).qp.reducedCost (4 - d) := hy ⟨_, hw, rfl⟩
  rw [reduced (by linarith)] at hm
  nlinarith only [hm, hd₂, hd, mul_nonneg hd.le (sub_nonneg.mpr hd₁)]

theorem strict_no_optimum : ¬ strict.HasOptimum := by
  rintro ⟨z, hz⟩
  apply (strict_bound hz.1).not_ge
  apply strict_inf.2
  rintro _ ⟨w, hw, rfl⟩
  exact hz.2 _ hw

/-- A closed jump limit keeps exactly this intersection of the hard rows. -/
theorem window {r : ℝ} (hu : r ≤ 1) :
    ((Q (b₀ + 2)).limited 3 r).hard = Icc (3 - r) (3 + r) := by
  ext w
  rw [Gap.Decision.limited_hard_iff, hard₂, mem_Icc, mem_Icc, abs_le]
  constructor
  · rintro ⟨_, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> constructor <;> linarith

theorem optimum_window {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (z : ℝ × ℝ) :
    ((Q (b₀ + 2)).limited 3 r).IsOptimal z ↔ z = (3 + r, 5 - 2 * r) := by
  have hg : IsGreatest ((Q (b₀ + 2)).limited 3 r).hard (3 + r) := by
    rw [window hu]
    exact isGreatest_Icc (by linarith)
  have he := at_upper (b₀ + 2) hg (by linarith) z
  rw [show 11 - 2 * (3 + r) = 5 - 2 * r by ring] at he
  exact he

theorem half (z : ℝ × ℝ) :
    ((Q (b₀ + 2)).limited 3 (1/2)).IsOptimal z ↔ z = (7/2, 4) := by
  rw [optimum_window (by norm_num) (by norm_num)]
  norm_num

theorem quarter (z : ℝ × ℝ) :
    ((Q (b₀ + 2)).limited 3 (1/4)).IsOptimal z ↔ z = (13/4, 9/2) := by
  rw [optimum_window (by norm_num) (by norm_num)]
  norm_num

theorem prices :
    ((Q (b₀ + 2)).limited 3 (1/2)).cost (7/2, 4) = 65/4 ∧
    ((Q (b₀ + 2)).limited 3 (1/4)).cost (13/4, 9/2) = 325/16 := by
  change (Q (b₀ + 2)).qp.cost (7/2, 4) = _ ∧ (Q (b₀ + 2)).qp.cost (13/4, 9/2) = _
  norm_num [cost]

/-- The sufficient braking test is conservative even in the half-unit window. -/
theorem reserve_not_necessary :
    ((Q (b₀ + 2)).limited 3 (1/2)).HasUniqueOptimum ∧
    ¬ ∃ C ≥ 0, (Q (b₀ + 2)).WindowReserve 3 (1/2) (b₀ + 2) 1 C := by
  refine ⟨((Q (b₀ + 2)).limited_unique_iff _ _).mpr ⟨_, ((half _).mpr rfl).1⟩, ?_⟩
  rintro ⟨C, hC, h⟩
  have hb := h.brake
  norm_num [Q, A, B, estimate, Examples.UnknownACC.nominal, car,
    Examples.ACCResistance.Model.resistance, Real.sign_of_pos] at hb
  linarith

end

end Counterexamples.ForceJump
