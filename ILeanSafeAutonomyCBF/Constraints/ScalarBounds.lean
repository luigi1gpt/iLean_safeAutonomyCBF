module

public import ILeanSafeAutonomyCBF.Constraints.JointFeasibility
public import Mathlib.Data.EReal.Basic
import Mathlib.Order.Interval.Set.LinearOrder

set_option linter.style.header false

/-! # A bounded scalar input subject to upper bounds

In ACC the relative-degree-two control expression is cap - u.
All results here concern one fixed time and state.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {lo hi cap : ℝ} {score : ℝ → ℝ}

/-- The lowest admissible input is a common witness for any family of upper
bounds, including an empty family. A reversed input interval is infeasible. -/
theorem isJointlyFeasible_Icc_upper_iff {ι : Type*} (bounds : ι → ℝ) :
    IsJointlyFeasible (Icc lo hi) (fun i ↦ Iic (bounds i)) ↔
      lo ≤ hi ∧ ∀ i, lo ≤ bounds i := by
  rw [isJointlyFeasible_iff]
  constructor
  · rintro ⟨u, hu, hall⟩
    exact ⟨hu.1.trans hu.2, fun i ↦ hu.1.trans (hall i)⟩
  · rintro ⟨hle, hall⟩
    exact ⟨lo, ⟨le_rfl, hle⟩, hall⟩

/-- A single upper bound cuts the input interval at its smaller upper endpoint. -/
theorem inputs_sub_nonneg_Icc (he : ∀ u, score u = cap - u) :
    {u ∈ Icc lo hi | 0 ≤ score u} = Icc lo (min hi cap) := by
  ext u
  simp only [mem_ofPred_eq, mem_Icc, he, sub_nonneg, le_min_iff, and_assoc]

/-- On a nonempty interval the maximum of the row is cap minus the lower
endpoint. The extended-real form also applies directly to HOCBF certificates. -/
theorem iSup_sub_input_Icc (h : lo ≤ hi) (he : ∀ u, score u = cap - u) :
    (⨆ u : Icc lo hi, (score u : EReal)) = ((cap - lo : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun u ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [he]
    exact sub_le_sub_left u.property.1 _
  · refine le_iSup_of_le (⟨lo, le_rfl, h⟩ : Icc lo hi) ?_
    exact EReal.coe_le_coe_iff.mpr (he lo).ge

end SafeAutonomyCBF
