module

public import Examples.PACBFSampledModel
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The normalized sampled program for counterexample 130

There are two physical controls, no auxiliary blocks, and a free
nonnegative terminal weight. The origin in the physical input space
and the target weight jointly attain zero cost when feasible.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF

namespace Examples.PACBFSampled

@[expose] public noncomputable section

abbrev Cmd := Choice W 0

def obj : Objective 0 :=
  ⟨fun x ↦ x ^ 2, 4, 1 / 2, 0, 0, 1 / 2, 2, 0, 0, 1⟩

theorem valid : obj.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    change 0 ≤ x at hx
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [obj]

theorem effort (u : U) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The reference effort is attained by the corner (-1,-1). -/
theorem scale : obj.CorrectScale box := by
  apply IsGreatest.isLUB
  refine ⟨⟨vec (-1) (-1), ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> exact left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)
  · norm_num [obj, effort]
  · rintro _ ⟨u, hu, rfl⟩
    change ‖u‖ ^ 2 ≤ (2 : ℝ)
    rw [effort]
    have bound (i : Fin 2) : u i ^ 2 ≤ 1 := by
      obtain ⟨hl, hr⟩ := hu i
      nlinarith
    linarith [bound 0, bound 1]

def cost (z : Cmd) := obj.normalized z.1.1 z.1.2 z.2.2 z.2.1

theorem cost_eq (z : Cmd) : cost z = ‖z.1.1‖ ^ 2 / 4 + (z.2.1 - 4) ^ 2 / 2 := by
  simp [cost, obj, Objective.normalized]
  ring

def z₀ : Cmd := ((0, 0), 4, 0)

def point (t : ℝ) (y : State) : Program W 0 :=
  atPoint S A D t y box 0 cost

def aux : W → Fin 0 → ℝ := 0

theorem feasible_iff (t : ℝ) (y : State) (z : Cmd) :
    (point t y).Feasible z ↔
      z.1.1 ∈ box ∧ 0 ≤ z.2.1 ∧ 0 ≤ value S A D y z.2.1 z.1 := by
  constructor
  · intro h
    have hz := (atPoint_feasible_iff S A D t y box 0 cost z).mp h
    exact ⟨hz.2.1, hz.2.2.1, hz.1.2⟩
  · rintro ⟨hu, hr, hv⟩
    apply (atPoint_feasible_iff S A D t y box 0 cost z).mpr
    exact ⟨⟨(decisions_iff _ _ _).mpr hu, hv⟩, hu, hr, fun i ↦ Fin.elim0 i⟩

theorem cost_zero : cost z₀ = 0 := by
  norm_num [cost_eq, z₀]

theorem cost_nonneg (z : Cmd) : 0 ≤ cost z := by
  rw [cost_eq]
  exact add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (div_nonneg (sq_nonneg _) (by norm_num))

theorem cost_zero_iff (z : Cmd) : cost z = 0 ↔ z = z₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.symm ▸ cost_zero⟩
  rw [cost_eq] at h
  have hu : ‖z.1.1‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖z.1.1‖, sq_nonneg (z.2.1 - 4)]
  have hr : (z.2.1 - 4) ^ 2 = 0 := by
    linarith
  exact Prod.ext (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hu)) (Subsingleton.elim _ _))
    (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hr)) (Subsingleton.elim _ _))

theorem optimal_of_feasible {t : ℝ} {y : State} (h : (point t y).Feasible z₀) :
    (point t y).IsOptimal z₀ :=
  ⟨h, fun w _ ↦ cost_zero.le.trans (cost_nonneg w)⟩

theorem unique_of_feasible {t : ℝ} {y : State} (h : (point t y).Feasible z₀)
    (w : Cmd) (hw : (point t y).IsOptimal w) : w = z₀ :=
  (cost_zero_iff w).mp (le_antisymm ((hw.2 z₀ h).trans cost_zero.le) (cost_nonneg w))

/-- A sharp criterion for the preferred command to be optimal. -/
theorem optimal_iff (t : ℝ) (y : State) :
    (point t y).IsOptimal z₀ ↔ 3 * y.1.2 ^ 2 ≤ 4 * y.1.1 := by
  have h : (point t y).Feasible z₀ ↔ 3 * y.1.2 ^ 2 ≤ 4 * y.1.1 := by
    rw [feasible_iff, exact_value]
    have hz : (0 : U) ∈ box := fun i ↦ by norm_num [mem_Icc]
    norm_num [z₀, hz]
  exact ⟨fun hz ↦ h.mp hz.1, fun hs ↦ optimal_of_feasible (h.mpr hs)⟩

theorem optimal_zero : (point 0 ((1, -1), 0)).IsOptimal z₀ := by
  norm_num [optimal_iff]

theorem unique_zero (w : Cmd) (h : (point 0 ((1, -1), 0)).IsOptimal w) : w = z₀ :=
  unique_of_feasible optimal_zero.1 w h

theorem optimal_one : (point 1 ((0, 0), 0)).IsOptimal z₀ := by
  norm_num [optimal_iff]

theorem unique_one (w : Cmd) (h : (point 1 ((0, 0), 0)).IsOptimal w) : w = z₀ :=
  unique_of_feasible optimal_one.1 w h

/-- At the failed successor the second input has zero coefficient.
Even a terminal weight of zero cannot produce a feasible row. -/
theorem failed_bound (w : W) (r : ℝ) (hw : w.1 ∈ box) (hr : 0 ≤ r) :
    value S A D ((-1, 1), 0) r w ≤ -3 := by
  rw [exact_value]
  dsimp only
  linarith [(hw 0).2]

theorem failed : ¬(point 2 ((-1, 1), 0)).IsFeasible := by
  rintro ⟨z, hz⟩
  obtain ⟨hu, hr, hv⟩ := (feasible_iff _ _ _).mp hz
  linarith [failed_bound z.1 z.2.1 hu hr]

/-- One constant command maintains x = 1. Its strictly positive
normalized cost excludes it from the initial set of minimizers. -/
def backup : Cmd := ((vec 0 (-1 / 2), 0), 4, 0)

theorem backup_cost : cost backup = 1 / 16 := by
  norm_num [cost_eq, backup, effort]

theorem backup_feasible (t s : ℝ) : (point t ((1, s), 0)).Feasible backup := by
  rw [feasible_iff, exact_value]
  refine ⟨?_, by norm_num [backup], ?_⟩
  · intro i
    fin_cases i
    · exact right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    · change (-1 / 2 : ℝ) ∈ Icc (-1) 0
      norm_num [mem_Icc]
  · simp only [backup, vec_zero, vec_one]
    linarith

theorem backup_not_optimal : ¬(point 0 ((1, -1), 0)).IsOptimal backup := by
  intro h
  have hu := unique_zero _ h
  have hc := backup_cost
  rw [hu, cost_zero] at hc
  norm_num at hc

/-- Outside x ≥ 0 the only feasible states are on s = 0,
where zero terminal weight and zero input are admitted. -/
theorem isFeasible_iff (t : ℝ) (y : State) :
    (point t y).IsFeasible ↔ 0 ≤ y.1.1 ∨ y.1.2 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hu, hr, hv⟩ := (feasible_iff _ _ _).mp hz
    rw [exact_value] at hv
    by_contra! h
    obtain ⟨hx, hs⟩ := h
    have hpos : 0 < 1 + z.1.1 1 + y.1.1 * z.1.1 1 := by
      rcases lt_or_eq_of_le (hu 1).2 with hlt | heq
      · exact add_pos_of_nonneg_of_pos (by linarith [(hu 1).1]) (mul_pos_of_neg_of_neg hx hlt)
      · simp [heq]
    have hprod := mul_pos (sq_pos_of_ne_zero hs) hpos
    linarith [(hu 0).2, mul_nonpos_of_nonneg_of_nonpos hr hx.le]
  · intro h
    refine ⟨((vec 0 (-1), 0), 0, 0), (feasible_iff _ _ _).mpr ⟨?_, le_rfl, ?_⟩⟩
    · intro i
      fin_cases i
      · exact right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)
      · exact left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    · rw [exact_value]
      simp only [vec_zero, vec_one]
      rcases h with hx | hs
      · linarith [mul_nonneg (sq_nonneg y.1.2) hx]
      · simp [hs]

end

end Examples.PACBFSampled
