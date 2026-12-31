module

import all Tests.Counterexamples.FreeNormalization
import ILeanSafeAutonomyCBF.OptimalControl.FreePlanning
import ILeanSafeAutonomyCBF.OptimalControl.Normalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Regression tests for the boundaries of equations (8.1)–(8.6) -/

open Set SafeAutonomyCBF Counterexamples.FreeNormalization

namespace FreePlanning

noncomputable section

theorem hard_min : P.IsOptimal 1 A := (optimal_iff A).mpr ⟨valid_A.1, rfl⟩

/-- This is a test derived from the constrained problem, not an assumed extremal rule. -/
theorem reduced :
    P.IsOptimal 1 A ↔ P.Valid A ∧ A.T = 1 ∧
      ∀ q, P.Valid q → q.T = 1 → P.cost 1 A ≤ P.cost 1 q :=
  FreeOCP.Necessary.optimal_iff (test := fun p ↦ p.T = 1)
    (fun p hp ↦ ((optimal_iff p).mp hp).2) ⟨A, hard_min⟩

theorem integral_check :
    (∫ t in P.t₀..B.T, 1 + P.C (B.x t) (B.u t) t) = 11 / 4 ∧
    (∫ t in P.t₀..B.T, (1/2 : ℝ) + (1 - 1/2) * P.C (B.x t) (B.u t) t / rate B.T) =
      13 / 16 :=
  ⟨(FreeOCP.cost_eq_integral valid_B.2 1).symm.trans values_B.2.2.1,
   (FreeOCP.normalized_eq_integral valid_B.2 (1/2) rate).symm.trans values_B.2.2.2.2⟩

theorem endpoints (p : Plan ℝ ℝ) :
    (P.Minimizes (P.normalized 0 (fun _ ↦ 4)) p ↔ P.IsOptimal 0 p) ∧
    (P.Minimizes (P.normalized 1 rate) p ↔ P.Valid p ∧ ∀ q, P.Valid q → p.T ≤ q.T) :=
  ⟨P.zero_optimal_iff (by norm_num), P.one_optimal_iff rate⟩

/-- The obstruction is strict separation from the minimum, not a lost tie. -/
theorem fails_separation :
    ¬ (∀ q, P.Minimizes (P.cost 1) q ↔ P.Minimizes (P.normalized (1/2) rate) q) := by
  rw [FreeOCP.normalized_argmin_iff (J := P.cost 1) hard_min (by norm_num)
    (fun p hp ↦ (scale p hp).1)]
  intro h
  have bad := h.2 B valid_B reversal.1
  rw [values_A.1, values_B.1, values_A.2.2.2.1, values_B.2.2.2.1] at bad
  norm_num at bad

/-- With a larger time fraction, the same nonconstant scale preserves earliest
arrival. The excess is d(10 - 48d + 448d²) divided by a positive denominator. -/
theorem time_dominates {p : Plan ℝ ℝ} (hp : P.Feasible p) :
    1 ≤ P.normalized (9/10) rate p ∧
      (P.normalized (9/10) rate p ≤ 1 → p.T = 1) := by
  let d := p.T - 1
  have hd : 0 ≤ d := sub_nonneg.mpr (earliest hp)
  have hpoly : 0 < 10 - 48*d + 448*d^2 := by
    nlinarith only [sq_nonneg (2 - 12*d), sq_nonneg d]
  have hden : 0 < 10 * rate p.T := mul_pos (by norm_num) (rate_pos _)
  have hmul : (P.normalized (9/10) rate p - 1) * (10 * rate p.T) =
      d * (10 - 48*d + 448*d^2) := by
    rw [FreeOCP.normalized, effort hp, show P.t₀ = 0 from rfl]
    have hz := (rate_pos p.T).ne'
    rw [sub_mul, add_mul, ← mul_assoc (_ / rate p.T) 10 (rate p.T),
      mul_right_comm (_ / _) (10 : ℝ),
      div_mul_cancel₀ _ hz]
    unfold rate
    rw [max_eq_right hd]
    dsimp [d]
    ring
  constructor
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hden).mp
      (hmul.ge.trans' (mul_nonneg hd hpoly.le)))
  intro h
  by_contra hne
  have hpos : 0 < d := sub_pos.mpr (lt_of_le_of_ne (earliest hp) (Ne.symm hne))
  exact (mul_pos hpos hpoly).not_ge
    (hmul.symm.le.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le))

/-- Coincidence of minimizers is weaker than using a common scale. -/
theorem nonconstant_success :
    rate A.T ≠ rate B.T ∧
      ∀ p, P.IsOptimal 1 p ↔ P.Minimizes (P.normalized (9/10) rate) p := by
  have one (p : Plan ℝ ℝ) (hf : P.Feasible p) (ht : p.T = 1) :
      P.normalized (9/10) rate p = 1 := by
    rw [FreeOCP.normalized, effort hf, ht]
    norm_num [P, rate]
  refine ⟨by norm_num [values_A.1, values_B.1], fun p ↦ ?_⟩
  rw [optimal_iff]
  constructor
  · rintro ⟨hf, ht⟩
    exact ⟨⟨hf, integrable p⟩, fun q hq ↦ (one p hf ht).le.trans (time_dominates hq.1).1⟩
  intro h
  exact ⟨h.1.1, (time_dominates h.1.1).2 ((h.2 A valid_A).trans_eq (one A valid_A.1 rfl))⟩

/-- Keep all dynamics and constraints of the two feasible trips, and set C = 0. -/
def zeroRate : FreeOCP ℝ ℝ Unit Unit Unit :=
  { P with C := fun _ _ _ ↦ 0, nonneg := fun _ _ _ ↦ le_rfl }

theorem valid_zero : zeroRate.Valid A := by
  have h := valid_A.1
  exact ⟨⟨⟨h.time, h.start, h.solution, h.inputs, h.domain, h.state, h.safe⟩, h.terminal⟩,
    intervalIntegrable_const (c := (0 : ℝ))⟩

theorem zero_cost (p : Plan ℝ ℝ) : zeroRate.cost 0 p = 0 := by
  simp [FreeOCP.cost, FreeOCP.effort, zeroRate]

/-- The terminal penalty is the entire objective. Its minimum is attained at A. -/
theorem soft_and_hard : zeroRate.SoftOptimal 0 1 A ∧ zeroRate.IsOptimal 0 A := by
  have hs : zeroRate.SoftOptimal 0 1 A := by
    refine ⟨valid_zero.1.toAdmissible, valid_zero.2, fun p hp _ ↦ ?_⟩
    rw [valid_zero.1.softCost_eq, zero_cost, FreeOCP.softCost, one_mul]
    have h := hp.time_cost_le 0
    rw [zero_mul] at h
    exact add_nonneg h (sq_nonneg _)
  exact ⟨hs, hs.hard_iff.mpr valid_zero.1.terminal⟩

/-- A singleton attained cost set suffices even though the terminal time is free. -/
theorem compact_attainment : zeroRate.HasOptimum 0 := by
  apply FreeOCP.hasOptimum_of_compact_costs ⟨A, valid_zero⟩
  have he : zeroRate.cost 0 '' {p | zeroRate.Valid p} = {0} := by
    ext z
    constructor
    · rintro ⟨p, _, rfl⟩
      exact zero_cost p
    · rintro rfl
      exact ⟨A, valid_zero, zero_cost A⟩
  rw [he]
  exact isCompact_singleton

/-- Attainment and nonempty feasibility do not ensure a positive denominator. -/
theorem no_positive_scale : ¬ ∃ M, zeroRate.IsScale M := by
  intro h
  obtain ⟨_, ⟨_, _, _, _, _, _, rfl⟩, hz⟩ :=
    (FreeOCP.exists_scale_iff.mp h A valid_zero).2
  exact lt_irrefl (0 : ℝ) hz

/-- Exercise both parts of the free-time comparison against valid alternatives. -/
theorem split_times :
    (∀ p, P.Valid p → p.T = A.T → P.effort A ≤ P.effort p) ∧
      P.cost 1 A ≤ P.cost 1 B := by
  obtain ⟨⟨_, same⟩, other⟩ := FreeOCP.optimal_iff_same_and_other_times.mp hard_min
  exact ⟨same, other B valid_B (by norm_num [A, B, line])⟩

/-- An along-path bound on A extends to the larger domain of B. -/
theorem nested_scales {t : ℝ} (ht : t ∈ Icc P.t₀ A.T) :
    P.C (A.x t) (A.u t) t ≤ rate B.T ∧
      FreeOCP.timeWeight (1 / 2) (rate A.T) ≠ FreeOCP.timeWeight (1 / 2) (rate B.T) := by
  refine ⟨(scale.along valid_A ht).trans (scale.mono valid_A valid_B
    (by norm_num [A, B, line])), ?_⟩
  rw [ne_eq, FreeOCP.timeWeight_eq_iff (by norm_num), values_A.1, values_B.1]
  norm_num

/-- Four bounds the domains of A and B. Across all horizons it serves as an
external fixed divisor, with no claim that it bounds the running cost globally. -/
theorem common_bound :
    0 ≤ FreeOCP.timeWeight (1 / 5) 4 ∧
      P.normalized (1 / 5) (fun _ ↦ 4) A ≤ P.normalized (1 / 5) (fun _ ↦ 4) B ∧
      P.Minimizes (P.normalized (1 / 5) (fun _ ↦ 4)) A := by
  have h := FreeOCP.tradeoff_of_weight zero_le_one (by norm_num : (0 : ℝ) < 4)
  rw [show (1 : ℝ) + 4 = 5 by norm_num] at h
  refine ⟨FreeOCP.timeWeight_nonneg h.1 (by norm_num), ?_, ?_⟩
  · rw [P.normalized_le_iff h.1.2 (m := 4) (by norm_num) rfl rfl, h.2]
    exact split_times.2
  rw [FreeOCP.normalized_optimal_iff h.1 (m := 4) (by norm_num) (fun _ _ ↦ rfl), h.2]
  exact hard_min

/-- The exact scale at B shrinks its reweighted cost by a factor of eight. -/
theorem changing_bound :
    P.normalized (1 / 2) rate B = P.reweighted (1 / 2) rate B / 8 ∧
      ¬ P.Minimizes (P.normalized (1 / 2) rate) A := by
  constructor
  · rw [P.normalized_eq_scaled B (by norm_num) (rate_pos _), values_B.1]
    ring
  intro h
  have hc := (FreeOCP.normalized_min_iff_cross (by norm_num : (1 / 2 : ℝ) < 1)
    (M := rate) (fun p hp ↦ (scale p hp).1) valid_A).mp h B valid_B
  exact reversal.2.2.not_ge ((P.normalized_le_iff_cross (by norm_num)
    (rate_pos A.T) (rate_pos B.T)).mpr hc)

end
end FreePlanning
