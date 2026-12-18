module

import ILeanSafeAutonomyCBF.Synthesis.DirectResidual
import all Tests.Counterexamples.HighOrderDegree
import all Tests.DirectPlant
import all Tests.DirectTrajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 76. The direct branch of (4.27) can remove every input

Compare the original high-order problem, the problem with (4.25), and
the problem with the direct residual, on the same model and horizon.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Counterexamples.HighOrderDegree (State S b)
open DirectPlant DirectTrajectory

namespace Counterexamples.DirectResidual

noncomputable section

def base (z : State) := S.hocbfInputs (b ∘ Prod.snd) α 2 (0, z)
def augmented (z : State) := S.highResidualInputs b α 1 (-1) id 0 z
def paired (z : State) := base z ∩ S.safeInputs (S.highFeasibilityBarrier b α 1 (-1)) id z

theorem original (z : State) : base z = Icc (-1) (min 1 (2 * W z)) := by
  ext u
  rw [base, mem_hocbfInputs_iff, value, sub_nonneg]
  change (u ∈ Icc (-1 : ℝ) 1 ∧ u ≤ 2 * W z) ↔ _
  rw [mem_Icc, mem_Icc, le_min_iff, and_assoc]

theorem interval (z : State) :
    augmented z = Icc (-1) (min (min 1 (2 * W z)) (1 - 2 * W z)) :=
  highResidualInputs_eq_Icc rfl (value 0 z) (auxiliary z)

theorem nonempty_iff (z : State) :
    (augmented z).Nonempty ↔ W z ∈ Icc (-1 / 2 : ℝ) 1 := by
  rw [augmented, highResidualInputs_nonempty_iff (l := -1) (h := 1) rfl
    (value 0 z) (auxiliary z), mem_Icc]
  constructor
  · rintro ⟨_, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨by norm_num, by linarith, by linarith⟩

/-- The direct row first cuts the base interval above W = 1/4. -/
theorem strict_iff (z : State) : augmented z ⊂ base z ↔ 1 / 4 < W z := by
  rw [augmented, base, highResidualInputs_ssubset_iff (l := -1) (h := 1) rfl
    (value 0 z) (auxiliary z), le_min_iff, lt_min_iff]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩

/-- Even relative to the two simultaneous inequalities (4.22) and
(4.25), the loss is strict above the very same threshold. -/
theorem strict_paired_iff (z : State) : augmented z ⊂ paired z ↔ 1 / 4 < W z := by
  rw [augmented, paired, base, highResidualInputs_ssubset_auxiliary_iff]
  constructor
  · rintro ⟨u, hu, ha, hlt⟩
    have hh := hu.2
    rw [value] at hh hlt
    rw [auxiliary] at ha hlt
    linarith
  · intro h
    refine ⟨1 / 2, ⟨show (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num, ?_⟩, ?_, ?_⟩
    · rw [value]
      linarith
    · rw [auxiliary]
      norm_num
    · rw [value, auxiliary]
      linarith

theorem pointwise_iff (z : State) :
    ((data z).highPointwise α 1 rows z).IsFeasible ↔ W z ∈ Icc (-1 / 2 : ℝ) 1 :=
  ((data z).highPointwise_residual_iff α 1 (-1) id 0 z).trans (nonempty_iff z)

/-- At a = 1/2 the direct row removes the upper half of the box.
Input 1/2 still passes both original and auxiliary inequalities. -/
theorem reduced :
    let z : State := (1 / 2, 0)
    base z = Icc (-1 : ℝ) 1 ∧ augmented z = Icc (-1 : ℝ) 0 ∧
    (1 / 2 : ℝ) ∈ paired z ∧ (1 / 2 : ℝ) ∉ augmented z ∧
    ((data z).highPointwise α 1 rows z).IsFeasible := by
  dsimp only
  rw [original, interval, pointwise_iff, paired, original, mem_inter_iff]
  refine ⟨?_, ?_, ⟨?_, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · norm_num [W, min_def]
  · norm_num [W, min_def]
  · norm_num [W, min_def]
  · change (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1
    norm_num
  · rw [auxiliary]
    norm_num
  · norm_num [W, min_def]
  · norm_num [W]

/-- Check both directions of the trajectory interface and reuse the
very same state, control and slack for the weaker joint constraints. -/
theorem compare_paths (z : State) (y : ℝ → State) (u δ : ℝ → ℝ) :
    (data z).HighFeasible α 1 rows y u δ ↔
      (data z).HighFeasible α 1 auxRows y u δ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ 1 - 2 * W (y t) := by
  have he := (data z).highFeasible_residual_iff α 1 (-1) id (y := y) (u := u) (δ := δ)
  constructor
  · intro h
    refine ⟨(data z).highFeasible_auxiliary_of_residual α 1 (-1) id h, fun t ht ↦ ?_⟩
    have hi : S.hocbfValue (b ∘ Prod.snd) α 2 (t, y t) (u t) ≤
        S.cbfValue (S.highFeasibilityBarrier b α 1 (-1)) id (y t) (u t) := (he.mp h).2 t ht
    rw [value, auxiliary] at hi
    linarith
  · rintro ⟨h, hr⟩
    refine he.mpr ⟨⟨h.toAdmissible, h.high, fun _ _ i ↦ i.elim, h.relaxed⟩, fun t ht ↦ ?_⟩
    change S.hocbfValue (b ∘ Prod.snd) α 2 (t, y t) (u t) ≤
      S.cbfValue (S.highFeasibilityBarrier b α 1 (-1)) id (y t) (u t)
    rw [value, auxiliary]
    linarith [hr t ht]

/-- Failure at the initial state excludes all controls and all slacks. -/
theorem obstruction (z : State) (hw : W z ∉ Icc (-1 / 2 : ℝ) 1) :
    ¬ ∃ y u δ, (data z).HighFeasible α 1 rows y u δ :=
  (data z).not_exists_highFeasible_of_initial α 1
    (fun h ↦ hw ((pointwise_iff z).mp h))

/-- For this system the pointwise condition also characterizes
existence over the horizon. Sufficiency uses the explicit control −1. -/
theorem trajectory_iff (z : State) :
    (∃ y u δ, (data z).HighFeasible α 1 rows y u δ) ↔ W z ∈ Icc (-1 / 2 : ℝ) 1 := by
  exact ⟨fun h ↦ Classical.byContradiction fun hn ↦ obstruction z hn h, exists_for_band z⟩

theorem finite_cost_iff (z : State) :
    (∃ y u δ, (data z).HighFeasible α 1 rows y u δ ∧ (data z).CostIntegrable u δ) ↔
      ((data z).highPointwise α 1 rows z).IsFeasible := by
  rw [pointwise_iff]
  exact ⟨fun ⟨y, u, δ, hf, _⟩ ↦ (trajectory_iff z).mp ⟨y, u, δ, hf⟩,
    fun hw ↦ ⟨_, _, _, band_feasible z hw, band_integrable z⟩⟩

/-- The original and auxiliary rows have value 4 and 1 under zero
input. The residual would require u ≤ −3, outside the physical box. -/
theorem conflict :
    let z : State := (2, 0)
    S.hocbfValue (b ∘ Prod.snd) α 2 (0, z) 0 = 4 ∧
    S.cbfValue (S.highFeasibilityBarrier b α 1 (-1)) id z 0 = 1 ∧
    (∀ u, u ∈ (rows z ()).inputs ↔ u ≤ -3) ∧
    (0 : ℝ) ∈ paired z ∧ augmented z = ∅ ∧
    ¬ ((data z).highPointwise α 1 rows z).IsFeasible := by
  dsimp only
  rw [value, auxiliary, paired, original, mem_inter_iff, interval, pointwise_iff]
  refine ⟨?_, ?_, ?_, ⟨?_, ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · norm_num [W]
  · norm_num
  · intro u
    rw [rows, mem_highResidualRow_iff, DirectPlant.residual, sub_nonneg]
    norm_num [W]
  · norm_num [W, min_def]
  · exact (DirectTrajectory.admissible 2).inputs 0 (left_mem_Icc.mpr (problem (2, 0)).T_pos.le)
  · rw [auxiliary]
    norm_num
  · apply Icc_eq_empty_of_lt
    norm_num [W, min_def]
  · norm_num [W]

/-- The unaugmented trajectory and the auxiliary-row trajectory share
their initial state, horizon, control, slack and finite running cost.
The residual problem admits no trajectory even with freely chosen slack. -/
theorem counterexample76 :
    let z : State := (2, 0)
    z ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 0 ∧
    (data z).HighFeasible α 1 noRows (path 2) (fun _ ↦ 0) (slack 2) ∧
    (data z).HighFeasible α 1 auxRows (path 2) (fun _ ↦ 0) (slack 2) ∧
    (data z).CostIntegrable (fun _ ↦ 0) (slack 2) ∧
    (problem z).Feasible (path 2) (fun _ ↦ 0) ∧
    (0 : ℝ) ∈ paired z ∧ augmented z = ∅ ∧
    ¬ ((data z).highPointwise α 1 rows z).IsFeasible ∧
    ¬ ∃ y u δ, (data z).HighFeasible α 1 rows y u δ := by
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := conflict
  exact ⟨(region 0 _).mpr (by norm_num [W]), unaugmented zero_le_two,
    with_auxiliary zero_le_two, integrable _, (DirectTrajectory.safe zero_le_two).1,
    h₁, h₂, h₃, obstruction _ (by norm_num [W])⟩

end

end Counterexamples.DirectResidual
