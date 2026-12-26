module

import ILeanSafeAutonomyCBF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A moving halfspace with two independent parameters

The first coordinate rotates the normal and the second changes the threshold.
The solution crosses from an inactive row to an active one. The additional
hard inequalities and the soft row have strict margin on the whole strip.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.RACBF

namespace IntegralDemo.RACBFFeedback

noncomputable section

def strip : Set (ℝ × ℝ) := {x | x.2 ≤ 1}

def program (x : ℝ × ℝ) : PointProblem (ℝ × ℝ) where
  hard := {w | x.2 ≤ x.1 * w.1 + (-2) * w.2 ∧ w.1 ∈ Icc (-1) 1 ∧ -1 ≤ w.2}
  residual w := w.1 - 1 / 2
  effort w := w.1 ^ 2 + w.2 ^ 2
  weight := 2
  weight_nonneg := by norm_num

def policy (x : ℝ × ℝ) := Halfspace.project x.1 (-2) x.2

theorem normal_pos (x : ℝ × ℝ) : 0 < x.1 ^ 2 + (-2 : ℝ) ^ 2 := by
  linarith [sq_nonneg x.1]

/-- The physical box, auxiliary lower bound and soft residual are all strict. -/
theorem bounds {x : ℝ × ℝ} (hx : x ∈ strip) :
    (policy x).1.1 ∈ Icc (-(1 : ℝ) / 4) (1 / 4) ∧
    -(1 : ℝ) / 2 ≤ (policy x).1.2 ∧
    (program x).residual (policy x).1 ≤ -(1 : ℝ) / 4 := by
  have hm : (max 0 x.2) ^ 2 ≤ 1 := by
    have h := max_le (show (0 : ℝ) ≤ 1 by norm_num) (show x.2 ≤ 1 from hx)
    nlinarith [le_max_left (0 : ℝ) x.2]
  have hl : -(1 : ℝ) / 4 ≤ (policy x).1.1 := by
    apply (le_div_iff₀ (normal_pos x)).2
    nlinarith [sq_nonneg (x.1 + 2 * max 0 x.2)]
  have hu : (policy x).1.1 ≤ 1 / 4 := by
    apply (div_le_iff₀ (normal_pos x)).2
    nlinarith [sq_nonneg (x.1 - 2 * max 0 x.2)]
  refine ⟨⟨hl, hu⟩, ?_, ?_⟩
  · apply (le_div_iff₀ (normal_pos x)).2
    have h := max_le zero_le_one (show x.2 ≤ 1 from hx)
    linarith [sq_nonneg x.1]
  · change (policy x).1.1 - 1 / 2 ≤ _
    linarith

theorem feasible {x : ℝ × ℝ} (hx : x ∈ strip) : (program x).Feasible (policy x) := by
  obtain ⟨⟨hl, hu⟩, ha, hs⟩ := bounds hx
  refine ⟨⟨?_, ⟨by linarith, by linarith⟩, by linarith⟩, hs.trans ?_⟩
  · exact (le_max_right 0 x.2).trans (Halfspace.row (normal_pos x) x.2).ge
  · change -(1 : ℝ) / 4 ≤ 0
    norm_num

theorem optimal_iff {x : ℝ × ℝ} (hx : x ∈ strip) (z : (ℝ × ℝ) × ℝ) :
    (program x).IsOptimal z ↔ z = policy x :=
  Halfspace.optimal_iff (program x) (d := x.2) (normal_pos x) (fun _ ↦ rfl)
    (by norm_num [program]) (fun _ hz ↦ hz.1.1) (feasible hx) z

theorem optimal_feedback {k : ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hk : ∀ x ∈ strip, (program x).IsOptimal (k x)) : LocallyLipschitzOn strip k :=
  Halfspace.feedback (Q := program) (a := Prod.fst) (b := fun _ ↦ -2) (d := Prod.snd)
    LipschitzWith.prod_fst.locallyLipschitz.locallyLipschitzOn
    (LocallyLipschitz.const _).locallyLipschitzOn
    LipschitzWith.prod_snd.locallyLipschitz.locallyLipschitzOn
    (fun x _ ↦ normal_pos x) (fun _ _ _ ↦ rfl) (by norm_num [program])
    (fun _ _ _ hz ↦ hz.1.1) (fun _ hx ↦ feasible hx) hk

theorem policy_lip : LocallyLipschitzOn strip policy :=
  optimal_feedback fun _ hx ↦ (optimal_iff hx _).mpr rfl

/-- Strict inactivity for q < 0, equality at and above q = 0. -/
theorem active_iff (x : ℝ × ℝ) :
    x.1 * (policy x).1.1 + (-2) * (policy x).1.2 = x.2 ↔ 0 ≤ x.2 := by
  unfold policy
  rw [Halfspace.row (normal_pos x), max_eq_right_iff]

end

end IntegralDemo.RACBFFeedback
