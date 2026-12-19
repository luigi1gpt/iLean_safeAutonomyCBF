module

public import Examples.ACCStopping
public import Examples.ACCTable
public import Examples.ACCInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 4.3: pointwise optimization with the stopping-distance row

This variant keeps the actuator limits, tracking slack and objective of (4.36).
Its only barrier row is the derivative inequality for (4.38) with gain two.
We check separately what changes if the original row (4.6) is retained.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)

namespace Examples.ACCResistance.Stopping

@[expose] public noncomputable section

def qp (x : ℝ × ℝ) : PointProblem ℝ where
  hard := table.system.safeInputs table.stopping (fun s ↦ 2 * s) x
  residual := table.soft desired rate x
  effort := table.effort x.1
  weight := penalty
  weight_nonneg := positive.2.2.1.le

theorem feasible_iff (x : ℝ × ℝ) :
    (qp x).IsFeasible ↔
      (table.system.safeInputs table.stopping (fun s ↦ 2 * s) x).Nonempty :=
  PointProblem.isFeasible_iff _

private theorem row_interval (l h c d : ℝ) :
    ∃ a b, {u ∈ Icc l h | 0 ≤ c * u + d} = Icc a b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · refine ⟨l, min h (-d / c), ?_⟩
    ext u
    rw [mem_ofPred_eq, mem_Icc, mem_Icc, le_min_iff, le_div_iff_of_neg' hc, and_assoc]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by constructor <;> intro <;> linarith
  · by_cases hd : 0 ≤ d
    · exact ⟨l, h, by ext; simp [hd]⟩
    · exact ⟨1, 0, by simp [hd]⟩
  · refine ⟨max l (-d / c), h, ?_⟩
    ext u
    rw [mem_ofPred_eq, mem_Icc, mem_Icc, max_le_iff, div_le_iff₀ hc, mul_comm u,
      and_assoc, and_assoc]
    refine and_congr_right fun _ ↦ ?_
    rw [and_comm]
    exact and_congr_left fun _ ↦ by constructor <;> intro <;> linarith

/-- The zero input coefficient at equal speeds also gives a (possibly empty) interval. -/
theorem hard_interval (x : ℝ × ℝ) : ∃ lo hi, (qp x).hard = Icc lo hi := by
  let c := rel table.vp x / (table.cd * table.gravity) / table.mass
  let d := table.system.lieF table.stopping x + 2 * table.stopping x
  obtain ⟨lo, hi, h⟩ := row_interval table.lower table.upper c d
  refine ⟨lo, hi, ?_⟩
  rw [← h]
  ext u
  have he : table.system.cbfValue table.stopping (fun s ↦ 2 * s) x u = c * u + d := by
    rw [cbfValue, table.stopping_input]
    unfold c d
    ring
  change (_ ∧ 0 ≤ table.system.cbfValue table.stopping (fun s ↦ 2 * s) x u) ↔ _
  rw [he]
  rfl

theorem quadratic (x : ℝ × ℝ) : (qp x).IsQuadraticProgram (Option Bool) := by
  obtain ⟨lo, hi, hd⟩ := hard_interval x
  exact PointProblem.isQuadraticProgram_relaxed_Icc (r := table.resistance x.1) (m := table.mass)
    hd (fun _ ↦ rfl) (table.soft_affine 1 1 desired rate penalty positive.2.2.1.le x)

theorem unique_iff (x : ℝ × ℝ) : (qp x).HasUniqueOptimum ↔ (qp x).IsFeasible := by
  obtain ⟨lo, hi, hd⟩ := hard_interval x
  rw [PointProblem.isFeasible_iff, hd, nonempty_Icc]
  exact PointProblem.hasUniqueOptimum_iff_relaxed_Icc (r := table.resistance x.1)
    hd (fun _ ↦ rfl) (table.soft_affine 1 1 desired rate penalty positive.2.2.1.le x)
    table.mass_pos positive.2.2.1

def start : ℝ × ℝ := (13.90, 10.025)

def decision : ℝ × ℝ := (table.upper, table.soft desired rate start table.upper)

theorem moving : 0 < start.1 := by norm_num [start]

theorem start_safe : 0 < table.stopping start := by
  norm_num [Model.stopping, start, table, gap, rel]

theorem start_row :
    0.03 < table.system.cbfValue table.stopping (fun s ↦ 2 * s) start table.upper := by
  rw [table.stopping_value moving]
  norm_num [Model.stopping, Model.resistance, Real.sign_of_pos, Model.upper, start, table, gap, rel]

theorem upper_acceleration :
    0 < table.acceleration start.1 table.upper ∧ table.acceleration start.1 table.upper < 4 := by
  norm_num [Model.acceleration, Model.resistance, Real.sign_of_pos, Model.upper, start, table]

/-- The tracking penalty selects maximum thrust even though the gap is closing. -/
theorem optimal : (qp start).IsOptimal decision := by
  let a := table.acceleration start.1
  let U := table.upper
  let D := decision.2
  have hr (u : ℝ) : (qp start).residual u = -20.2 * a u + 1020.1 := by
    change 2 * (13.90 - 24) * a u + 10 * (13.90 - 24) ^ 2 = _
    norm_num
  have he : -20.2 * a U + 1020.1 = D := (hr U).symm
  have ha : a U < 4 := upper_acceleration.2
  have hD : 0 ≤ D := by linarith only [ha, he]
  have hm : 0 ≤ 20.2 * D - a U := by linarith only [ha, he]
  refine ⟨⟨⟨⟨table.ordered, le_rfl⟩, le_trans (by norm_num) start_row.le⟩, le_rfl⟩, ?_⟩
  rintro ⟨u, δ⟩ ⟨hh, hd⟩
  have hu : u ≤ U := hh.1.2
  have hu' : a u ≤ a U :=
    div_le_div_of_nonneg_right (sub_le_sub hu le_rfl) table.mass_pos.le
  rw [hr] at hd
  have hδ : 0 ≤ δ - D - 20.2 * (a U - a u) := by linarith only [hd, he]
  change a U ^ 2 + 1 * D ^ 2 ≤ a u ^ 2 + 1 * δ ^ 2
  linarith only [sq_nonneg (a U - a u), sq_nonneg (δ - D),
    mul_nonneg hm (sub_nonneg.mpr hu'), mul_nonneg hD hδ]

theorem optimal_iff (z : ℝ × ℝ) : (qp start).IsOptimal z ↔ z = decision := by
  have h := (unique_iff start).mpr ⟨decision, optimal.1⟩
  exact ⟨fun hz ↦ h.unique hz optimal, by rintro rfl; exact optimal⟩

/-- With gains (1/2, 1), (4.6) requires strictly negative acceleration here. -/
theorem high_iff (t u : ℝ) :
    0 ≤ table.system.hocbfValue (output table.l₀) (gains (1/2) 1) 2 (t, start) u ↔
      table.acceleration start.1 u ≤ -0.0025 := by
  rw [table.acceleration_iff (1/2) 1 t moving u]
  norm_num [Model.cap, Model.acceleration, start, table, gap, rel]
  constructor <;> intro <;> linarith

theorem upper_excluded (t : ℝ) :
    table.upper ∉ table.system.hocbfInputs (output table.l₀) (gains (1/2) 1) 2 (t, start) := by
  rw [mem_hocbfInputs_iff, high_iff]
  exact fun h ↦ (by norm_num : ¬ (0 : ℝ) < -0.0025) (upper_acceleration.1.trans_le h.2)

/-- Coasting satisfies both derivative rows and both physical force bounds. -/
theorem zero_joint (t : ℝ) :
    0 ∈ (qp start).hard ∩
      table.system.hocbfInputs (output table.l₀) (gains (1/2) 1) 2 (t, start) := by
  have h : 0 ∈ table.system.inputs := by
    change table.lower ≤ 0 ∧ 0 ≤ table.upper
    rw [limits.1, limits.2]
    norm_num
  rw [mem_inter_iff, mem_hocbfInputs_iff, high_iff]
  refine ⟨⟨h, ?_⟩, h, ?_⟩
  · rw [table.stopping_value moving]
    norm_num [Model.stopping, Model.resistance, Real.sign_of_pos, start, table, gap, rel]
  · norm_num [Model.acceleration, Model.resistance, Real.sign_of_pos, start, table]

end
end Examples.ACCResistance.Stopping
