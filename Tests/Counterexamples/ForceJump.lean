module

import all Tests.Counterexamples.ForceJumpQP
import all Tests.Counterexamples.ForceJumpOpt
import all Tests.Counterexamples.ForceJumpPath
import all Tests.Counterexamples.ForceJumpFlow
import ILeanSafeAutonomyCBF.EventDriven.GapMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample 156: loss of restart after an optimal force switch

The first optimal hold ends in a second feasible decision with a unique
optimum. Despite the braking reserves, the new force takes the acceleration
reading outside its box. The strict restart test has no minimizing pair.
Two closed corrections leave the original objective unchanged.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.EventDriven.Gap SafeAutonomyCBF.SampledData

namespace Counterexamples.ForceJump

noncomputable section

theorem strict_iff (z : ℝ × ℝ) :
    strict.Feasible z ↔ (Q (b₀ + 2)).qp.Feasible z ∧
      GapReset.Inside (after z.1) (1/20) (1/20) := by
  rw [restart_iff, PointProblem.Feasible, PointProblem.Feasible, hard₂]
  change (2 < z.1 ∧ z.1 < 4) ∧ _ ↔ _ ∧ _
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hr⟩
    exact ⟨⟨⟨by linarith, by linarith⟩, hr⟩, h₁, h₂⟩
  · exact fun ⟨h, hj⟩ ↦ ⟨hj, h.2⟩

theorem observed_margin_iff (z : ℝ × ℝ) :
    ((Q (b₀ + 2)).limited 3 (1/2)).Feasible z ↔
    (Q (b₀ + 2)).qp.Feasible z ∧ |(after z.1).2| + 1/40 ≤ 1/20 := by
  rw [Gap.Decision.limited_feasible_iff, switched]
  simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

/-- The gain-only uncertainty test is conditional on a zero baseline. -/
theorem range_margin_iff (z : ℝ × ℝ) :
    ((Q (b₀ + 2)).limited 3 (1/4)).Feasible z ↔
    (Q (b₀ + 2)).qp.Feasible z ∧
    ∀ k ∈ Icc (9/10 : ℝ) 1, |(1 - k) * (z.1 - 3)| + 1/40 ≤ 1/20 := by
  rw [Gap.Decision.limited_feasible_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro hj k ⟨hl, hu⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
    have h := mul_le_mul (show 1 - k ≤ 1/10 by linarith) hj (abs_nonneg _) (by norm_num)
    linarith
  · intro h
    have hx := h (9/10) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 9/10)] at hx
    linarith

theorem actual_restart {z : ℝ × ℝ} (hz : ((Q (b₀ + 2)).limited 3 (1 / 2)).Feasible z) :
    GapReset.Inside (after z.1) (1/20) (1/20) := by
  have hf := ((Q (b₀ + 2)).limited_feasible_iff _ _ _).mp hz
  rw [restart_iff]
  obtain ⟨hl, hu⟩ := abs_le.mp hf.2
  constructor <;> linarith

theorem optimum_restart_iff {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    {z : ℝ × ℝ} (hz : ((Q (b₀ + 2)).limited 3 r).IsOptimal z) :
    GapReset.Inside (after z.1) (1/20) (1/20) ↔ r < 1 := by
  rw [(optimum_window hr hu z).mp hz, restart_iff]
  dsimp
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    constructor <;> linarith

/-- Replacing strict restart by its closure alone leaves the new
optimizer exactly on the acceleration face. -/
theorem boundary :
    (∀ z, ((Q (b₀ + 2)).limited 3 1).IsOptimal z ↔ z = (4, 3)) ∧
    |(after 4).2| = 1/20 ∧ ¬ GapReset.Inside (after 4) (1/20) (1/20) := by
  refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · rw [optimum_window zero_le_one le_rfl]
    norm_num
  · rw [switched]
    norm_num
  · rw [restart_iff]
    norm_num

/-- Instantiate EVT-192 on the completed hold. No data beyond the second
decision point enter this result. -/
def τ := Schedule.periodic 0 2 (by norm_num)

/-- The periodic extension only names the first two decision times. -/
theorem first_execution :
    Execution τ (fun i ↦ Q (b₀ + τ.tick i)) (fun _ ↦ H.reading)
      (fun _ ↦ (3, 5)) (fun t ↦ b₀ + t) (fun _ ↦ 1) 1 := by
  have h₀ : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  have h₁ : τ.tick 1 = 2 := by simp [τ, Schedule.periodic]
  constructor
  · intro i _
    exact ⟨0, budget _⟩
  · intro i hi _
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [h₀, add_zero]
    exact (original₀ _).mpr rfl
  · intro i hi _
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rw [h₀, h₁, add_zero]
    exact ⟨run.follows, ⟨guard⟩⟩
  · intro i _ t _
    rw [reading]
    exact ⟨add_zero _, by norm_num [Q, A, Model.rate, car]⟩

theorem prefix_decisions :
    (Q b₀).qp.HasUniqueOptimum ∧ (Q (b₀ + 2)).qp.HasUniqueOptimum ∧
    ∀ t ∈ T, 0 ≤ b₀ + t ∧ 0 ≤ 1 + (b₀ + t) := by
  obtain ⟨he, _, hs⟩ := first_execution.recursive
    (by norm_num [τ, Schedule.periodic, b₀]) (by norm_num [τ, Schedule.periodic, b₀])
  exact ⟨by simpa [τ, Schedule.periodic] using (he 0 (by decide)).2,
    by simpa [τ, Schedule.periodic] using (he 1 le_rfl).2,
    by simpa [τ, Schedule.periodic, T] using hs⟩

/-- No two-hold instance with the actual post-switch reading can meet
the original hold contract. The duration of the second hold is arbitrary. -/
theorem no_second {s : Schedule} {d : ℕ → Decision} {y : ℕ → ℝ → Reading}
    {z : ℕ → ℝ × ℝ} {gap q : ℝ → ℝ} (ht : s.tick 1 = 2)
    (hd : d 1 = Q (b₀ + 2)) (hy : (y 1 2).d = (after (z 1).1).2) :
    ¬ Execution s d y z gap q 2 := by
  intro h
  have hf : (d 1).qp.IsFeasible := by
    rw [hd]
    exact ⟨_, ((original₂ _).mpr rfl).1⟩
  have ho := h.solve 1 (by decide) hf
  obtain ⟨_, ⟨g⟩⟩ := h.hold 1 (by decide) ho
  have hb := (g.contains (left_mem_Icc.mpr (s.strict (Nat.lt_succ_self 1)).le)).2.2.2.2
  rw [hd] at ho
  rw [ht, hd, hy, (original₂ _).mp ho] at hb
  exact failure.2.not_ge hb

/-- The violation concerns the guard at the second start, not a collision. -/
theorem counterexample156 :
    PathEvidence ∧ FlowEvidence ∧
    (Q b₀).qp.HasUniqueOptimum ∧ (Q (b₀ + 2)).qp.HasUniqueOptimum ∧
    (Q b₀).Reserve b₀ 1 0 ∧ (Q (b₀ + 2)).Reserve (b₀ + 2) 1 0 ∧
    (Q b₀).qp.hard = Icc (-10) 3 ∧ (Q (b₀ + 2)).qp.hard = Icc (-10) 5 ∧
    (∀ z, (Q b₀).qp.IsOptimal z ↔ z = (3, 5)) ∧
    (∀ z, (Q (b₀ + 2)).qp.IsOptimal z ↔ z = (5, 1)) ∧
    (∀ z, (Q (b₀ + 2)).qp.IsOptimal z → (B (b₀ + 2)).μ < |(after z.1).2|) ∧
    (∀ z, strict.Feasible z ↔ (Q (b₀ + 2)).qp.Feasible z ∧
      GapReset.Inside (after z.1) (1/20) (1/20)) ∧
    strict.Feasible (3, 5) ∧ IsGLB (strict.cost '' strict.feasibleSet) 10 ∧
    ¬ strict.HasOptimum ∧
    (∀ z, ((Q (b₀ + 2)).limited 3 (1/2)).IsOptimal z ↔ z = (7/2, 4)) ∧
    (∀ z, ((Q (b₀ + 2)).limited 3 (1/4)).IsOptimal z ↔ z = (13/4, 9/2)) ∧
    (∀ z, ((Q (b₀ + 2)).limited 3 (1/2)).Feasible z →
      GapReset.Inside (after z.1) (1/20) (1/20)) := by
  refine ⟨pathEvidence, flowEvidence, prefix_decisions.1, prefix_decisions.2.1,
    budget _, budget _, hard₀, hard₂, original₀, original₂, ?_,
    strict_iff, strict_feasible, strict_inf, strict_no_optimum, half, quarter,
    fun _ hz ↦ actual_restart hz⟩
  intro z hz
  rw [(original₂ z).mp hz]
  exact failure.2

end

end Counterexamples.ForceJump
