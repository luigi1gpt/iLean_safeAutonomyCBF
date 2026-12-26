module

import ILeanSafeAutonomyCBF
import all IntegralDemo.PACBFProcess
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Pointwise attainment on a genuine second-order PACBF process

Use the same trajectory, nonempty auxiliary channel and time-dependent
input box twice. At Q = 1/4 all feasible sublevels are compact. At Q = 0
every nonempty one contains an unbounded ray, yet the optimum is attained.
These are frozen problems. The witness process need not itself be optimal.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF
open IntegralDemo.PACBFProcess

namespace IntegralDemo.AdaptiveAttainment

noncomputable section

abbrev Decision := Choice (ℝ × V) 1

/-- The physical box shrinks along the actual process. -/
theorem physical_box {t : ℝ} (ht : t ∈ Icc 0 2) :
    B.plant.inputs ∩ (B.bounds.atTime t).inputs = Icc (-3) (3 - t) := by
  change univ ∩ (InputBox.scalar (-3) (max 1 (3 - max t 0))).inputs = _
  rw [univ_inter, max_eq_left ht.1, max_eq_right (by linarith [ht.2] : 1 ≤ 3 - t)]
  exact Set.ext fun _ ↦ InputBox.mem_scalar

theorem compact_box {t : ℝ} (ht : t ∈ Icc 0 2) :
    IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs) := by
  rw [physical_box ht]
  exact isCompact_Icc

/-- The lower bound comes from the auxiliary barrier ν₀ + p ≥ 0 with
p = 1. No lower bound was imposed on the auxiliary plant's input set. -/
theorem lower (t : ℝ) (z : Decision) (hz : (B.point t (y t)).Feasible z) (i : Fin 1) :
    -1 ≤ z.1.2 i := by
  have ha : z.1.2 ∈ A.hocbfInputs (id ∘ Prod.snd) (fun _ ↦ id) 1 (t, 1) :=
    hz.1.1.2.2 0 (by decide)
  rw [hocbfInputs_one_autonomous] at ha
  have h : 0 ≤ z.1.2 0 + 1 := by
    simpa [cbfValue, lieF, lieG, A, fderiv_id] using ha.2
  rw [Subsingleton.elim i 0]
  linarith

theorem effort : ContinuousOn B.objective.C (Ici 0) :=
  (continuous_id'.pow 2).continuousOn

theorem feasible {t : ℝ} (ht : t ∈ Icc 0 2) : (B.point t (y t)).IsFeasible :=
  ⟨w t, B.point_of_augmented augmented ht⟩

theorem compact_sublevel {t : ℝ} (ht : t ∈ Icc 0 2) (M : ℝ) :
    IsCompact {z | (B.point t (y t)).Feasible z ∧ (B.point t (y t)).cost z ≤ M} :=
  B.isCompact_sublevel_of_lower (L := fun _ ↦ -1) valid (by norm_num [B, objective])
    effort (compact_box ht) (lower t) M

theorem attained {t : ℝ} (ht : t ∈ Icc 0 2) : ∃ z, (B.point t (y t)).IsOptimal z :=
  B.exists_optimal_of_lower (L := fun _ ↦ -1) valid effort (compact_box ht) (lower t)
    (feasible ht)

namespace ZeroWeight

/-- Transfer the terminal weight to physical effort, preserving the total. -/
def weights : Objective 1 := { objective with c₀ := 1 / 2, Q := 0 }

def design : Design (ℝ × ℝ) ℝ ℝ Unit D := { B with objective := weights }

abbrev program (t : ℝ) : Program (ℝ × V) 1 := design.point t (y t)

theorem valid_weights : weights.Valid := by
  refine ⟨valid.increasing, valid.target_pos, ?_, valid.W_pos, valid.P_pos,
    le_rfl, ?_, valid.effort_pos, valid.ν_pos, valid.δ_pos, valid.r_pos⟩
  all_goals norm_num [weights, objective, Fin.sum_univ_one]

/-- Only the objective changed. The previous feasible commands and the
lower bound established for their whole feasible set are still applicable. -/
theorem attained {t : ℝ} (ht : t ∈ Icc 0 2) : ∃ z, (program t).IsOptimal z :=
  design.exists_optimal_of_lower (t := t) (y := y t) (L := fun _ ↦ -1)
    valid_weights effort (compact_box ht) (lower t) (feasible ht)

theorem compact_section {t : ℝ} (ht : t ∈ Icc 0 2) (M : ℝ) :
    IsCompact {z | (program t).Feasible z ∧
      z.2.1 = (program t).leastTerminal z.1 ∧ (program t).cost z ≤ M} :=
  design.isCompact_least_sublevel (t := t) (y := y t) (L := fun _ ↦ -1)
    valid_weights rfl effort (compact_box ht) (lower t) M

theorem slope (t : ℝ) : (program t).slope = Real.exp (-t) := by
  change psi S A D 1 (y t) = _
  rw [first]
  simp only [y]
  ring

/-- Any larger last gain preserves all rows and costs exactly the same. -/
theorem ray {t : ℝ} {z : Decision} (hz : (program t).Feasible z)
    {r : ℝ} (hr : z.2.1 ≤ r) :
    (program t).Feasible (z.1, r, z.2.2) ∧
      (program t).cost (z.1, r, z.2.2) = (program t).cost z := by
  refine ⟨⟨hz.1, hz.2.1.trans hr, ?_, hz.2.2.2⟩, ?_⟩
  · apply hz.2.2.1.trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr
      (by rw [slope]; exact (Real.exp_pos _).le))
  · change weights.normalized z.1.1 z.1.2 z.2.2 r =
      weights.normalized z.1.1 z.1.2 z.2.2 z.2.1
    simp [Objective.normalized, weights]

/-- This includes the optimal sublevel itself. -/
theorem noncompact {t M : ℝ}
    (hne : {z | (program t).Feasible z ∧ (program t).cost z ≤ M}.Nonempty) :
    ¬ IsCompact {z | (program t).Feasible z ∧ (program t).cost z ≤ M} := by
  intro hc
  obtain ⟨z, hz, hM⟩ := hne
  have hcont : Continuous (fun v : Decision ↦ v.2.1) := continuous_snd.fst
  obtain ⟨R, hR⟩ := (hc.image hcont).bddAbove
  let r := max z.2.1 (R + 1)
  obtain ⟨hf, he⟩ := ray hz (le_max_left z.2.1 (R + 1))
  have h : r ≤ R := hR ⟨(z.1, r, z.2.2), ⟨hf, he.le.trans hM⟩, rfl⟩
  exact (not_le_of_gt (lt_add_one R)) ((le_max_right _ _).trans h)

/-- An independent check of the optimum value of the frozen problem.
The auxiliary input 3/8 does not generate the original path p = 1. -/
def candidate (t : ℝ) : Decision := ((0, fun _ ↦ 3 / 8), t, fun _ ↦ 1 / 4)

theorem soft (ν : V) :
    A.clfValue (trackingCLF (fun z ↦ z - 2)) 1 1 ν = 1 - 2 * ν 0 := by
  have hd : DifferentiableAt ℝ (fun z : ℝ ↦ z - 2) 1 := differentiableAt_id.sub_const 2
  rw [trackingCLF_value _ hd]
  simp [lieF, lieG, A, fderiv_sub_const]
  ring

theorem candidate_feasible {t : ℝ} (ht : t ∈ Icc 0 2) :
    (program t).Feasible (candidate t) := by
  refine ⟨⟨?_, ?_⟩, ht.1, ?_, ?_⟩
  · exact PACBFProcess.allowed t 1 0 (fun _ ↦ 3 / 8) (by norm_num)
  · have hu : (0 : ℝ) ∈ B.plant.inputs ∩ (B.bounds.atTime t).inputs := by
      rw [physical_box ht]
      exact ⟨by norm_num, by linarith [ht.2]⟩
    exact hu.2
  · rw [slope]
    change 0 ≤ value S A D (y t) 0 (0, fun _ ↦ 3 / 8) + t * Real.exp (-t)
    rw [row]
    simp only [y]
    nlinarith [Real.exp_pos (-t), mul_nonneg ht.1 (Real.exp_pos (-t)).le]
  · intro _
    change A.clfValue (trackingCLF (fun z ↦ z - 2)) 1 1 (fun _ ↦ 3 / 8) ≤ 1 / 4
    rw [soft]
    norm_num

theorem cost (t : ℝ) (z : Decision) :
    (program t).cost z = z.1.1 ^ 2 / 18 + z.1.2 0 / 4 + z.2.2 0 ^ 2 / 4 := by
  change weights.normalized z.1.1 z.1.2 z.2.2 z.2.1 = _
  simp [weights, Objective.normalized, objective, Real.norm_eq_abs, sq_abs]
  ring

theorem minimum {t : ℝ} (ht : t ∈ Icc 0 2) :
    (program t).IsOptimal (candidate t) ∧ (program t).cost (candidate t) = 7 / 64 := by
  have hc : (program t).cost (candidate t) = 7 / 64 := by
    rw [cost]
    norm_num [candidate]
  refine ⟨⟨candidate_feasible ht, fun z hz ↦ ?_⟩, hc⟩
  have hs : A.clfValue (trackingCLF (fun z ↦ z - 2)) 1 1 z.1.2 ≤ z.2.2 0 :=
    hz.2.2.2 0
  rw [soft] at hs
  rw [hc, cost]
  nlinarith [sq_nonneg z.1.1, sq_nonneg (z.2.2 0 - 1 / 4)]

theorem optimal_sublevel_noncompact {t : ℝ} (ht : t ∈ Icc 0 2) :
    ¬ IsCompact {z | (program t).Feasible z ∧ (program t).cost z ≤ 7 / 64} :=
  noncompact ⟨candidate t, candidate_feasible ht, (minimum ht).2.le⟩

theorem least_gain (t : ℝ) :
    (program t).leastTerminal (candidate t).1 = max 0 ((5 * t - 3) / 8) := by
  rw [Program.leastTerminal, slope, ite_eq_left (Real.exp_pos _)]
  congr 1
  apply (div_eq_iff (Real.exp_pos (-t)).ne').mpr
  change -value S A D (y t) 0 (0, fun _ ↦ 3 / 8) = _
  rw [row]
  simp only [y]
  ring

/-- On the compact section the smallest gain switches branches at t = 3/5. -/
def selected (t : ℝ) : Decision :=
  ((candidate t).1, max 0 ((5 * t - 3) / 8), (candidate t).2.2)

theorem minimum_on_section {t : ℝ} (ht : t ∈ Icc 0 2) :
    (program t).IsOptimal (selected t) ∧
      (selected t).2.1 = (program t).leastTerminal (selected t).1 ∧
      (program t).cost (selected t) = 7 / 64 := by
  have hf := ((program t).isLeast_terminal (candidate_feasible ht)).1
  rw [least_gain] at hf
  have hc : (program t).cost (selected t) = (program t).cost (candidate t) := by
    rw [cost, cost]
    rfl
  exact ⟨⟨hf, fun z hz ↦ hc.trans_le ((minimum ht).1.2 z hz)⟩,
    (least_gain t).symm, hc.trans (minimum ht).2⟩

end ZeroWeight

end

end IntegralDemo.AdaptiveAttainment
