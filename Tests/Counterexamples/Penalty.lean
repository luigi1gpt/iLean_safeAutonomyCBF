module

import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.Constraints.InputBox
import ILeanSafeAutonomyCBF.Feasibility.SecondOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counterexamples 58 and 59: a single strictly positive penalty vector

The double integrator has relative degree two for position. On the face
ψ₁ = v + p₁ q = 0, the last row reduces to u − p₁² q, independent of p₂.
All weights may be zero in the nonnegative existence statement of §4.1.
The failures below concern the stronger requirement of positive weights.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator

namespace Counterexamples.Penalty

noncomputable section

def S (l h : ℝ) : ControlAffineSystem (ℝ × ℝ) ℝ :=
  { integrator with
    inputs := (InputBox.scalar l h).inputs
    closed_inputs := (InputBox.scalar l h).isClosed_inputs }

def gains (p : ℕ → ℝ) := penaltyGain p (fun _ ↦ id)

def b : ℝ × ℝ × ℝ → ℝ := Prod.fst ∘ Prod.snd

variable (l h t : ℝ) (p : ℕ → ℝ)

theorem degree : (S l h).HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, position_degree.leading⟩
  · intro i hi z hz
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact position_degree.smooth 0 hi z hz
    · exact position_degree.smooth 1 hi z hz
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact position_degree.lower 0 hi

theorem drift : (S l h).iteratedLieF Prod.fst 2 = 0 := by
  change integrator.lieF (integrator.lieF Prod.fst) = 0
  rw [lieF_position, lieF_velocity]

theorem velocity : (S l h).lieF Prod.fst = Prod.snd := lieF_position

theorem acceleration (z : ℝ × ℝ) :
    (S l h).lieG Prod.snd z = ContinuousLinearMap.id ℝ ℝ := lieG_velocity z

theorem coefficient (z : ℝ × ℝ) :
    (S l h).lieG ((S l h).iteratedLieF Prod.fst 1) z = ContinuousLinearMap.id ℝ ℝ := by
  rw [iteratedLieF_succ, iteratedLieF_zero, velocity, acceleration]

theorem loads : (S l h).penaltyLoads Prod.fst 2 univ = Icc (-h) (-l) := by
  ext r
  constructor
  · rintro ⟨z, _, u, hu, rfl⟩
    have hmem := InputBox.mem_scalar.mp hu
    rw [show 2 - 1 = (1 : ℕ) by decide, coefficient]
    exact ⟨neg_le_neg hmem.2, neg_le_neg hmem.1⟩
  · rintro ⟨hr, hr'⟩
    refine ⟨0, mem_univ _, -r, InputBox.mem_scalar.mpr ⟨le_neg.mpr hr', neg_le.mp hr⟩, ?_⟩
    rw [show 2 - 1 = (1 : ℕ) by decide, coefficient]
    exact neg_neg r

theorem bounds (hlh : l ≤ h) :
    (S l h).penaltyUmin Prod.fst 2 univ = -h ∧
    (S l h).penaltyUmax Prod.fst 2 univ = -l ∧
    (S l h).penaltyFmin Prod.fst 2 univ = 0 := by
  have hf : (S l h).penaltyDrifts Prod.fst 2 univ = {0} := by
    ext r
    simp [penaltyDrifts, drift]
  rw [penaltyUmin, penaltyUmax, penaltyFmin, loads, hf, csInf_singleton,
    csInf_Icc (neg_le_neg hlh), csSup_Icc (neg_le_neg hlh)]
  exact ⟨rfl, rfl, rfl⟩

/-- The nonnegative theorem applies to all three boxes {0}, [0,1], [1,2]. -/
theorem theorem_nonneg (hl : 0 ≤ l) (hlh : l ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → ℝ, (∀ i < 2, w i ∈ Ico 0 ε) ∧
      (S l h).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  obtain ⟨_, hu, hf⟩ := bounds l h hlh
  refine exists_nonneg_penalty_of_extrema (degree l h)
    ⟨l, InputBox.mem_scalar.mpr ⟨le_rfl, hlh⟩⟩ ?_ ?_ ?_ _ hε
  · rw [loads]
    exact bddAbove_Icc
  · rw [penaltyDrifts, drift]
    exact ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  · rw [hu, hf]
    exact neg_nonpos.mpr hl

/-- Corollary 4.1 applies to [−1,0] despite the maximum load being positive. -/
theorem corollary_nonneg {ε : ℝ} (hε : 0 < ε) :
    ∃ w : ℕ → ℝ, (∀ i < 2, w i ∈ Ico 0 ε) ∧
      (S (-1) 0).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  exact exists_nonneg_penalty_of_zero_input (degree (-1) 0)
    (InputBox.mem_scalar.mpr ⟨neg_one_lt_zero.le, le_rfl⟩)
    (fun _ _ ↦ by rw [drift]; exact le_rfl) _ hε

theorem levels (q v : ℝ) :
    (q, v) ∈ (S l h).hocbfRegion b (gains p) 2 t ↔ 0 ≤ q ∧ 0 ≤ v + p 0 * q := by
  rw [b, gains, mem_linear_penalty_region_iff, velocity]

theorem row (q v u : ℝ) :
    (S l h).hocbfValue b (gains p) 2 (t, q, v) u =
      u + (p 0 + p 1) * v + p 0 * p 1 * q := by
  obtain ⟨hr, _⟩ := linear_penalty_values (degree l h) (mem_univ (q, v)) p t u
  rw [b, gains, hr, drift, velocity, acceleration]
  simp only [Pi.zero_apply, ContinuousLinearMap.id_apply]
  ring

/-- For this plant the literal bracket (3.8) gives exactly the same test. -/
theorem printed (z : ℝ × ℝ) (u : ℝ) :
    (S l h).hocbfValue b (gains p) 2 (t, z) u =
      (S l h).autonomousValue Prod.fst (gains p) 2 z u := by
  obtain ⟨hr, hb⟩ := linear_penalty_values (degree l h) (mem_univ z) p t u
  exact hr.trans hb.symm

theorem face (q u : ℝ) :
    (S l h).hocbfValue b (gains p) 2 (t, q, -(p 0 * q)) u = u - p 0 ^ 2 * q := by
  rw [row]
  ring

/-- A state on the boundary of the second-level set witnesses failure. -/
theorem conflict (q : ℝ) (hq : 0 ≤ q) (hbad : h < p 0 ^ 2 * q) :
    (q, -(p 0 * q)) ∈ (S l h).hocbfRegion b (gains p) 2 t ∧
    ¬ ((S l h).hocbfInputs b (gains p) 2 (t, q, -(p 0 * q))).Nonempty := by
  refine ⟨(levels l h t p _ _).mpr ⟨hq, by simp⟩, ?_⟩
  rintro ⟨u, hu, hv⟩
  rw [face] at hv
  exact hbad.not_ge ((sub_nonneg.mp hv).trans (InputBox.mem_scalar.mp hu).2)

/-- The proposed point q = 1, v = −p₁ works for both [−1,0] and {0}.
No restriction on the second weight is needed. -/
theorem conflict_one (hp : 0 < p 0) :
    (1, -p 0) ∈ (S l 0).hocbfRegion b (gains p) 2 t ∧
    ¬ ((S l 0).hocbfInputs b (gains p) 2 (t, 1, -p 0)).Nonempty := by
  simpa only [mul_one] using
    conflict l 0 t p 1 zero_le_one (by rw [mul_one]; exact sq_pos_of_pos hp)

theorem no_uniform_zero_upper :
    ¬ ∃ w : ℕ → ℝ, (∀ i < 2, 0 < w i) ∧
      (S l 0).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  rintro ⟨w, hw, hu⟩
  obtain ⟨hz, hn⟩ := conflict_one l 0 w (hw 0 (by decide))
  obtain ⟨u, hi, _⟩ := hu _ (mem_univ _) 0 hz
  exact hn ⟨u, hi⟩

/-- Counterexample 58. The hypotheses of Corollary 4.1 hold. Theorem 4.1
does not apply, as the maximum load is one. -/
theorem counterexample58 :
    (S (-1) 0).HasRelativeDegreeOn Prod.fst univ 2 ∧
    0 ∈ (S (-1) 0).inputs ∧
    (∀ z, 0 ≤ (S (-1) 0).iteratedLieF Prod.fst 2 z) ∧
    (S (-1) 0).penaltyUmax Prod.fst 2 univ = 1 ∧
    (S (-1) 0).penaltyFmin Prod.fst 2 univ = 0 ∧
    ¬ ∃ w : ℕ → ℝ, (∀ i < 2, 0 < w i) ∧
      (S (-1) 0).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  obtain ⟨_, hu, hf⟩ := bounds (-1) 0 neg_one_lt_zero.le
  exact ⟨degree _ _, InputBox.mem_scalar.mpr ⟨neg_one_lt_zero.le, le_rfl⟩,
    fun z ↦ by rw [drift]; exact le_rfl, by simpa only [neg_neg] using hu, hf,
    no_uniform_zero_upper _⟩

/-- The proposed singleton box also meets the global bound of Theorem 4.1. -/
theorem singleton :
    (S 0 0).inputs = {0} ∧
    (S 0 0).penaltyUmax Prod.fst 2 univ ≤ (S 0 0).penaltyFmin Prod.fst 2 univ ∧
    ¬ ∃ w : ℕ → ℝ, (∀ i < 2, 0 < w i) ∧
      (S 0 0).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  obtain ⟨_, hu, hf⟩ := bounds 0 0 le_rfl
  refine ⟨?_, by rw [hu, hf, neg_zero], no_uniform_zero_upper _⟩
  ext u
  exact InputBox.mem_scalar.trans ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ by
    rw [mem_singleton_iff] at h
    exact ⟨h.ge, h.le⟩⟩

/-- For a nonnegative upper endpoint h, the position (h + 1) / p₁²
escapes every bounded interval as p₁ tends to zero. -/
theorem conflict_interval (hh : 0 ≤ h) (hp : 0 < p 0) :
    let q := (h + 1) / p 0 ^ 2
    (q, -(p 0 * q)) ∈ (S l h).hocbfRegion b (gains p) 2 t ∧
    ¬ ((S l h).hocbfInputs b (gains p) 2 (t, q, -(p 0 * q))).Nonempty := by
  have hs := sq_pos_of_pos hp
  exact conflict l h t p _ (div_nonneg (add_nonneg hh zero_le_one) hs.le)
    (by rw [mul_div_cancel₀ _ hs.ne']; exact lt_add_one _)

theorem no_uniform_interval (hh : 0 ≤ h) :
    ¬ ∃ w : ℕ → ℝ, (∀ i < 2, 0 < w i) ∧
      (S l h).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  rintro ⟨w, hw, hall⟩
  obtain ⟨hz, hn⟩ := conflict_interval l h 0 w hh (hw 0 (by decide))
  obtain ⟨u, hi, _⟩ := hall _ (mem_univ _) 0 hz
  exact hn ⟨u, hi⟩

/-- Counterexample 59. Equality in the global comparison does not yield
uniform strictly positive penalties, even with an available positive input. -/
theorem counterexample59 :
    (S 0 1).HasRelativeDegreeOn Prod.fst univ 2 ∧
    0 ∈ (S 0 1).inputs ∧ 1 ∈ (S 0 1).inputs ∧
    (S 0 1).penaltyUmax Prod.fst 2 univ = 0 ∧
    (S 0 1).penaltyFmin Prod.fst 2 univ = 0 ∧
    ¬ ∃ w : ℕ → ℝ, (∀ i < 2, 0 < w i) ∧
      (S 0 1).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  obtain ⟨_, hu, hf⟩ := bounds 0 1 zero_le_one
  exact ⟨degree _ _, InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩,
    InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩, hu.trans neg_zero, hf,
    no_uniform_interval _ _ zero_le_one⟩

/-- Variant of 59. Strict separation of the extrema alone does not
control the penalty loss on an unbounded domain. Here q = 3 / p₁². -/
theorem strict_gap :
    1 ∈ (S 1 2).inputs ∧ 2 ∈ (S 1 2).inputs ∧
    (S 1 2).penaltyUmax Prod.fst 2 univ < (S 1 2).penaltyFmin Prod.fst 2 univ ∧
    ¬ ∃ w : ℕ → ℝ, (∀ i < 2, 0 < w i) ∧
      (S 1 2).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 univ w := by
  obtain ⟨_, hu, hf⟩ := bounds 1 2 one_le_two
  exact ⟨InputBox.mem_scalar.mpr ⟨le_rfl, one_le_two⟩,
    InputBox.mem_scalar.mpr ⟨one_le_two, le_rfl⟩,
    by rw [hu, hf]; exact neg_one_lt_zero, no_uniform_interval _ _ zero_le_two⟩

/-- The prescribed initial state (1,−1) is lost for every p₁ below one. -/
theorem initial_iff :
    (1, -1) ∈ (S l h).hocbfRegion b (gains p) 2 t ↔ 1 ≤ p 0 := by
  rw [levels, mul_one, and_iff_right zero_le_one]
  constructor <;> intro <;> linarith

/-- Sharp repair on the strip q ≤ R, allowing unbounded velocity. At
equality the upper input is feasible on the face, with exactly zero slack. -/
theorem bounded_iff (hlh : l ≤ h) (hp : 0 ≤ p 0) (hp' : 0 ≤ p 1)
    {R : ℝ} (hR : 0 ≤ R) :
    (S l h).PenaltyCompatibleOn Prod.fst (fun _ ↦ id) 2 {z | z.1 ≤ R} p ↔
      p 0 ^ 2 * R ≤ h := by
  constructor
  · intro hall
    by_contra! hbad
    obtain ⟨hz, hn⟩ := conflict l h 0 p R hR hbad
    obtain ⟨u, hi, _⟩ := hall (R, -(p 0 * R)) (show R ≤ R from le_rfl) 0 hz
    exact hn ⟨u, hi⟩
  · intro hm
    refine compatible_linear_penalty_of_margin
      ((degree l h).mono (subset_univ _) ⟨(0, 0), hR⟩) (fun _ hx ↦ hx) ?_ hp hp' hm
    intro z _
    refine ⟨h, InputBox.mem_scalar.mpr ⟨hlh, le_rfl⟩, ?_⟩
    rw [drift, velocity, acceleration, Pi.zero_apply, zero_add]
    exact le_rfl

end

end Counterexamples.Penalty
