module

import Examples.ACCTable
import ILeanSafeAutonomyCBF.CBF.Restricted
import Mathlib.Tactic.NormNum

/-! # Counterexample 77: the conservative ACC margin need not be a global CBF

At positive speed the original two initial levels are strictly positive
and maximum braking satisfies the high-order row. Both versions of (4.30)
vanish here, so every gain vanishing at zero gives the same outward-pointing
derivative even under maximum braking. This point is outside (4.35).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace Counterexamples.ACCBarrierBoundary

noncomputable section

/-- Table 4.1 vehicle at v = 24 m/s, z = 26.296 m, with unit barrier gains. -/
def state : ℝ × ℝ := (24, 3287 / 125)

theorem moving : 0 < state.1 := by norm_num [state]

theorem levels :
    gap table.l₀ state = 2037 / 125 ∧
    table.system.autonomousPsi (gap table.l₀) (gains 1 1) 1 state = 3093 / 500 ∧
    table.margin 1 1 state = 2641 / 16500 ∧
    table.candidate 1 1 state = -(1131 / 1000) ∧ table.speedLimit 1 1 < state.1 := by
  rw [table.first]
  norm_num [Model.margin, Model.cap, Model.resistance, Real.sign_of_pos, Model.candidate,
    Model.speedLimit, state, rel, gap, ratio, table]

theorem boundary : table.reduced 1 1 state = 0 ∧ table.normalized 1 1 state = 0 := by
  norm_num [Model.reduced, Model.normalized, state, rel, gap, ratio, table]

theorem legal : table.lower ∈ table.system.inputs := ⟨le_rfl, table.ordered⟩

theorem original (t : ℝ) :
    table.lower ∈ table.system.hocbfInputs (output table.l₀) (gains 1 1) 2 (t, state) := by
  refine ⟨legal, ?_⟩
  rw [(table.values 1 1 t moving _).1]
  norm_num [Model.cap, Model.resistance, Real.sign_of_pos, state, rel, gap, Model.lower, table]

theorem normalized_braking {α : ℝ → ℝ} (hα : α 0 = 0) :
    table.system.cbfValue (table.normalized 1 1) α state table.lower = -(32041 / 33000) := by
  have he := table.normalized_value 1 1 moving 0 table.lower
  rw [cbfValue, boundary.2, hα]
  rw [cbfValue, boundary.2, mul_zero] at he
  rw [he]
  norm_num [Model.resistance, Real.sign_of_pos, state, rel, ratio, Model.lower, table]

theorem scaled {α : ℝ → ℝ} (hα : α 0 = 0) (u : ℝ) :
    table.system.cbfValue (table.reduced 1 1) α state u =
      2 * table.system.cbfValue (table.normalized 1 1) α state u := by
  simpa only [cbfValue, boundary.1, boundary.2, hα, mul_zero, one_add_one_eq_two] using
    table.reduced_value 1 1 one_pos one_pos state 0 u

/-- The maximum over the actual bounded force set is attained at its lower endpoint. -/
theorem normalized_max {α : ℝ → ℝ} (hα : α 0 = 0) :
    IsGreatest (table.system.cbfValue (table.normalized 1 1) α state '' table.system.inputs)
      (-(32041 / 33000)) := by
  refine ⟨⟨table.lower, legal, normalized_braking hα⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [← normalized_braking hα, cbfValue, cbfValue, table.normalized_input, table.normalized_input]
  exact add_le_add (add_le_add le_rfl (neg_le_neg
    (div_le_div_of_nonneg_right hu.1 table.mass_pos.le))) le_rfl

theorem reduced_max {α : ℝ → ℝ} (hα : α 0 = 0) :
    IsGreatest (table.system.cbfValue (table.reduced 1 1) α state '' table.system.inputs)
      (-(32041 / 16500)) := by
  refine ⟨⟨table.lower, legal, ?_⟩, ?_⟩
  · rw [scaled hα, normalized_braking hα]
    norm_num
  · rintro _ ⟨u, hu, rfl⟩
    rw [scaled hα]
    apply (mul_le_mul_of_nonneg_left ((normalized_max hα).2 ⟨u, hu, rfl⟩) zero_le_two).trans
    norm_num

theorem no_inputs {α : ℝ → ℝ} (hα : α 0 = 0) :
    table.system.safeInputs (table.normalized 1 1) α state = ∅ ∧
    table.system.safeInputs (table.reduced 1 1) α state = ∅ := by
  constructor <;> apply eq_empty_iff_forall_notMem.mpr <;> rintro u ⟨hu, hr⟩
  · exact (hr.trans ((normalized_max hα).2 ⟨u, hu, rfl⟩)).not_gt (by norm_num)
  · exact (hr.trans ((reduced_max hα).2 ⟨u, hu, rfl⟩)).not_gt (by norm_num)

theorem normalized_bound (u : ℝ) (hu : u ∈ table.system.inputs) :
    table.system.cbfValue (table.normalized 1 1) (fun _ ↦ 0) state u ≤ -(32041 / 33000) :=
  (normalized_max (α := fun _ ↦ 0) rfl).2 ⟨u, hu, rfl⟩

theorem reduced_bound (u : ℝ) (hu : u ∈ table.system.inputs) :
    table.system.cbfValue (table.reduced 1 1) (fun _ ↦ 0) state u ≤ -(32041 / 16500) :=
  (reduced_max (α := fun _ ↦ 0) rfl).2 ⟨u, hu, rfl⟩

/-- A domain containing this point cannot carry either restricted certificate. -/
theorem not_on {X : Set (ℝ × ℝ)} (hx : state ∈ X) (α : ℝ → ℝ) :
    ¬ table.system.IsCBFWithOn (table.normalized 1 1) α X ∧
    ¬ table.system.IsCBFWithOn (table.reduced 1 1) α X := by
  constructor
  · intro h
    exact (h.boundary_bound hx boundary.2 normalized_bound).not_gt (by norm_num)
  · intro h
    exact (h.boundary_bound hx boundary.1 reduced_bound).not_gt (by norm_num)

theorem not_global :
    ¬ table.system.IsCBF (table.normalized 1 1) ∧ ¬ table.system.IsCBF (table.reduced 1 1) :=
  ⟨not_isCBF_of_boundary_bound boundary.2 (by norm_num) normalized_bound,
   not_isCBF_of_boundary_bound boundary.1 (by norm_num) reduced_bound⟩

/-- Both auxiliary levels have relative degree one, yet neither is a global
CBF. At the same state the original high-order input set is nonempty. -/
theorem counterexample77 :
    0 < state.1 ∧ 0 < gap table.l₀ state ∧
    0 < table.system.autonomousPsi (gap table.l₀) (gains 1 1) 1 state ∧
    0 < table.margin 1 1 state ∧ table.candidate 1 1 state < 0 ∧
    table.speedLimit 1 1 < state.1 ∧
    table.reduced 1 1 state = 0 ∧ table.normalized 1 1 state = 0 ∧
    (∀ t, table.lower ∈ table.system.hocbfInputs (output table.l₀) (gains 1 1) 2 (t, state)) ∧
    table.system.HasRelativeDegreeOn (table.normalized 1 1) univ 1 ∧
    table.system.HasRelativeDegreeOn (table.reduced 1 1) univ 1 ∧
    (∀ α : ℝ → ℝ, α 0 = 0 →
      table.system.safeInputs (table.normalized 1 1) α state = ∅ ∧
      table.system.safeInputs (table.reduced 1 1) α state = ∅) ∧
    ¬ table.system.IsCBF (table.normalized 1 1) ∧ ¬ table.system.IsCBF (table.reduced 1 1) := by
  obtain ⟨hg, hψ, hB, hφ, hv⟩ := levels
  exact ⟨moving, by rw [hg]; norm_num, by rw [hψ]; norm_num, by rw [hB]; norm_num,
    by rw [hφ]; norm_num, hv, boundary.1, boundary.2, original, table.normalized_degree 1 1,
    table.reduced_degree 1 1 one_pos one_pos, fun _ hα ↦ no_inputs hα, not_global⟩

end

end Counterexamples.ACCBarrierBoundary
