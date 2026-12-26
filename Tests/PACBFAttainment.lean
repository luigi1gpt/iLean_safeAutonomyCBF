module

import Examples.PACBFOrientation
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveAttainment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A sign test for the two frozen objectives of Counterexample 138

The optimizer criterion here is specific to the stated data and state.
A coordinate change alone must transport the cost along with the constraints.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples.PACBFOrientation

namespace Tests.PACBFAttainment

noncomputable section

variable {g : ℝ}

theorem lower (hg : 0 < g) (z : Cmd) (hz : (point g).Feasible z) (i : Fin 1) :
    -1 / g ≤ z.1.2 i := by
  have ha := ((feasible g z).mp hz).2.1
  rw [Subsingleton.elim i 0, div_le_iff₀ hg, mul_comm]
  linarith

private theorem physical (g : ℝ) :
    IsCompact ((design g).plant.inputs ∩ ((design g).bounds.atTime 0).inputs) :=
  isCompact_Icc.inter_right (bounds.atTime 0).isClosed_inputs

private theorem effort : ContinuousOn obj.C (Ici 0) :=
  (continuous_id.pow 2).continuousOn

theorem feasible_min (hg : 0 < g) : (point g).Feasible (cmd (-1 / g)) := by
  rw [feasible]
  norm_num [cmd, mul_div_cancel₀ _ hg.ne']

/-- Use the general attainment result on the actual positive-channel design
without assuming upper bounds on either ν or r. -/
theorem attained (hg : 0 < g) (M : ℝ) :
    IsCompact {z | (point g).Feasible z ∧ (point g).cost z ≤ M} ∧
    ∃ z, (point g).IsOptimal z := by
  have hQ : 0 < obj.Q := by norm_num [obj]
  exact ⟨(design g).isCompact_sublevel_of_lower (t := 0) (y := start) (L := fun _ ↦ -1 / g)
      valid hQ effort (physical g) (lower hg) M,
    (design g).exists_optimal_of_lower (t := 0) (y := start) (L := fun _ ↦ -1 / g)
      valid effort (physical g) (lower hg) ⟨_, feasible_min hg⟩⟩

/-- The two objectives have different effort coefficients, but for this
family the same witness attains the same value in both programs. -/
theorem exact_min (hg : 0 < g) :
    (point g).IsOptimal (cmd (-1 / g)) ∧ (raw g).IsOptimal (cmd (-1 / g)) ∧
    (point g).cost (cmd (-1 / g)) = (-1 / g) / 4 ∧
    (raw g).cost (cmd (-1 / g)) = (-1 / g) / 4 := by
  have hp : (point g).cost (cmd (-1 / g)) = (-1 / g) / 4 := by rw [cost]; simp [cmd]
  have hr : (raw g).cost (cmd (-1 / g)) = (-1 / g) / 4 := by rw [raw_cost]; simp [cmd]
  refine ⟨⟨feasible_min hg, fun z hz ↦ ?_⟩, ⟨feasible_min hg, fun z hz ↦ ?_⟩, hp, hr⟩
  · rw [hp, cost]
    linarith only [lower hg z hz 0, sq_nonneg z.1.1, sq_nonneg (z.2.2 0), sq_nonneg (z.2.1 - 1)]
  · rw [hr, raw_cost]
    linarith only [lower hg z hz 0, sq_nonneg z.1.1, sq_nonneg (z.2.2 0), sq_nonneg (z.2.1 - 1)]

theorem escape (hg : g ≤ 0) :
    ¬ BddBelow ((point g).cost '' {z | (point g).Feasible z}) ∧
    ¬ BddBelow ((raw g).cost '' {z | (raw g).Feasible z}) := by
  have bad (b : ℝ) : ∃ z, (point g).Feasible z ∧ (point g).cost z < b ∧ (raw g).cost z < b := by
    let ν := min 0 (4 * b - 1)
    have hν : ν ≤ 4 * b - 1 := min_le_right _ _
    have h : 0 ≤ g * ν := mul_nonneg_of_nonpos_of_nonpos hg (min_le_left _ _)
    refine ⟨cmd ν, ?_, ?_, ?_⟩
    · rw [feasible]
      norm_num [cmd]
      constructor <;> linarith
    · rw [cost]
      norm_num [cmd]
      linarith
    · rw [raw_cost]
      norm_num [cmd]
      linarith
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨z, hz, h, _⟩ := bad b
    exact h.not_ge (hb ⟨z, hz, rfl⟩)
  · rintro ⟨b, hb⟩
    obtain ⟨z, hz, _, h⟩ := bad b
    exact h.not_ge (hb ⟨z, hz, rfl⟩)

/-- At g = 0 the frozen algebra still makes sense, but relative degree
one of the auxiliary output would fail. The PACBF examples use g ≠ 0. -/
theorem optimal_iff (g : ℝ) :
    ((∃ z, (point g).IsOptimal z) ↔ 0 < g) ∧ ((∃ z, (raw g).IsOptimal z) ↔ 0 < g) := by
  by_cases h : 0 < g
  · exact ⟨iff_of_true (attained h 0).2 h, iff_of_true ⟨_, (exact_min h).2.1⟩ h⟩
  · obtain ⟨hp, hr⟩ := escape (le_of_not_gt h)
    exact ⟨iff_of_false ((point g).no_optimal_of_not_bddBelow hp) h,
      iff_of_false ((raw g).no_optimal_of_not_bddBelow hr) h⟩

/-- Replace ν by −μ. The map is its own inverse. -/
def flip (z : Cmd) : Cmd := ((z.1.1, -z.1.2), z.2)

theorem flip_flip (z : Cmd) : flip (flip z) = z := by simp [flip]

theorem same_dynamics (g : ℝ) (y : State) (z : Cmd) :
    (joint S (A (-g))).f y + (joint S (A (-g))).g y (flip z).1 =
      (joint S (A g)).f y + (joint S (A g)).g y z.1 := by
  simp [dynamics, flip]

theorem flip_feasible (g : ℝ) (z : Cmd) :
    (point (-g)).Feasible (flip z) ↔ (point g).Feasible z := by
  simp [feasible, flip]

/-- Express the negative-channel objective in positive-channel coordinates. -/
def transported (g : ℝ) : Program (ℝ × Aux) 1 :=
  { point g with cost := fun z ↦ (point (-g)).cost (flip z) }

theorem transported_cost (g : ℝ) (z : Cmd) :
    (transported g).cost z = (z.1.1 ^ 2 - z.1.2 0 + z.2.2 0 ^ 2 + (z.2.1 - 1) ^ 2) / 4 := by
  rw [transported]
  simp [cost, flip, sub_eq_add_neg]

theorem same_values (g : ℝ) :
    (transported g).cost '' {z | (transported g).Feasible z} =
      (point (-g)).cost '' {z | (point (-g)).Feasible z} := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨flip z, (flip_feasible g z).mpr hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have h : (point g).Feasible (flip z) := (flip_feasible g _).mp (by rwa [flip_flip])
    exact ⟨flip z, h, congrArg (point (-g)).cost (flip_flip z)⟩

/-- Identical constraints in μ, opposite signs on its linear cost. -/
theorem sign_matters (hg : 0 < g) :
    (∀ z, (transported g).Feasible z ↔ (point g).Feasible z) ∧
    (¬ ∃ z, (transported g).IsOptimal z) ∧ (point g).IsOptimal (cmd (-1 / g)) := by
  refine ⟨fun _ ↦ Iff.rfl, (transported g).no_optimal_of_not_bddBelow ?_, (exact_min hg).1⟩
  rw [same_values]
  exact (escape (neg_nonpos.mpr hg.le)).1

end

end Tests.PACBFAttainment
