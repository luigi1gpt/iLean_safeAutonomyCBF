module

public import Examples.RACBFACC
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Attainment of the frozen RACBF-ACC program

The two barrier rows bound the auxiliary acceleration without adding a box
to the controller. Both tracking slacks may be minimized before taking the
minimum over the hard domain, even when provisionally allowed to be signed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table desired rate Model)

namespace Examples.RACBFACC

@[expose] public noncomputable section

theorem compact_hardAt (k : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q : ℝ) :
    IsCompact (hardAt k B t ρ σ x r q) := by
  let low := -RACBF.Gap.aux (1/10) 1 1 r q 0
  let high := RACBF.Gap.main k 1 ρ σ (gap table.l₀ x) (rel table.vp x) r q
    (table.acceleration x.1 (B.lower t)) 0
  have hc : IsCompact (Icc (B.lower t) (B.upper t) ×ˢ Icc low high) :=
    isCompact_Icc.prod isCompact_Icc
  apply hc.of_isClosed_subset
  · unfold hardAt
    rw [ofPred_and, ofPred_and]
    apply IsClosed.inter ((B.box.atTime t).isClosed_inputs.preimage continuous_fst)
    refine IsClosed.inter (isClosed_le continuous_const ?_) (isClosed_le continuous_const ?_)
    · unfold RACBF.Gap.aux
      fun_prop
    · unfold RACBF.Gap.main Model.acceleration
      fun_prop
  · rintro ⟨u, ν⟩ ⟨hu, ha, hm⟩
    have hb := (B.mem_iff t u).mp hu
    have hacc : table.acceleration x.1 (B.lower t) ≤ table.acceleration x.1 u :=
      div_le_div_of_nonneg_right (sub_le_sub hb.1 le_rfl) table.mass_pos.le
    refine ⟨hb, ?_, ?_⟩
    · unfold low RACBF.Gap.aux
      unfold RACBF.Gap.aux at ha
      linarith only [ha]
    · unfold high RACBF.Gap.main
      unfold RACBF.Gap.main at hm
      linarith only [hm, hacc]

/-- Drop the sign restriction imposed by the program encoding on the
auxiliary slack. Retain the original inequalities on both slacks. -/
def signedFeasible (k : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q : ℝ) (z : Cmd) :
    Prop :=
  z.1 ∈ hardAt k B t ρ σ x r q ∧ tracking 3 (1 / 10) r q z.1.2 ≤ z.2.1 ∧
    table.soft desired rate x z.1.1 ≤ z.2.2 0

theorem signed_of_feasible {k η P : ℝ} {B : ForceBounds} {t ρ σ : ℝ} {x : ℝ × ℝ} {r q : ℝ}
    {z : Cmd} (h : (gained k η P 3 (1 / 10) B t ρ σ x r q).Feasible z) :
    signedFeasible k B t ρ σ x r q z := by
  refine ⟨h.1, ?_, h.2.2.2 0⟩
  have hr : 0 ≤ -tracking 3 (1 / 10) r q z.1.2 + z.2.1 * 1 := h.2.2.1
  linarith only [hr]

/-- Replacing both slacks by positive parts keeps the same actuator
commands, restores program feasibility and does not increase cost. -/
theorem signed_repair {k η P : ℝ} {B : ForceBounds} {t ρ σ : ℝ} {x : ℝ × ℝ} {r q : ℝ}
    {z : Cmd} (hη : 0 ≤ η) (hP : 0 ≤ P) (h : signedFeasible k B t ρ σ x r q z) :
    (gained k η P 3 (1 / 10) B t ρ σ x r q).Feasible (command x r q z.1.1 z.1.2) ∧
      cost η P (command x r q z.1.1 z.1.2) ≤ cost η P z := by
  refine ⟨(gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr h.1, ?_⟩
  have hr := (exists_trackingSlack_iff _ _).mp ⟨_, h.2.1, le_rfl⟩
  have hs := (exists_trackingSlack_iff _ _).mp ⟨_, h.2.2, le_rfl⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hP))
    (mul_le_mul_of_nonneg_left hs hη)

/-- Every encoded optimizer minimizes the same cost even against signed
competitors. This also covers a zero coefficient on either squared slack. -/
theorem optimal_against_signed {k η P : ℝ} {B : ForceBounds} {t ρ σ : ℝ} {x : ℝ × ℝ}
    {r q : ℝ} {z : Cmd} (hη : 0 ≤ η) (hP : 0 ≤ P)
    (hz : (gained k η P 3 (1 / 10) B t ρ σ x r q).IsOptimal z) :
    signedFeasible k B t ρ σ x r q z ∧
      ∀ y, signedFeasible k B t ρ σ x r q y → cost η P z ≤ cost η P y := by
  refine ⟨signed_of_feasible hz.1, fun y hy ↦ ?_⟩
  obtain ⟨hw, hc⟩ := signed_repair hη hP hy
  exact (hz.2 _ hw).trans hc

/-- Existence of a minimizer at one instant. No trajectory or optimizer
selection is assumed in the compactness argument. -/
theorem optimum_iff (k η P : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q : ℝ)
    (hη : 0 ≤ η) (hP : 0 ≤ P) :
    (∃ z, (gained k η P 3 (1/10) B t ρ σ x r q).IsOptimal z) ↔
      (gained k η P 3 (1/10) B t ρ σ x r q).IsFeasible := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.1⟩, ?_⟩
  rintro ⟨z, hz⟩
  let f (w : ℝ × ℝ) := cost η P (command x r q w.1 w.2)
  have hf : Continuous f := by
    unfold f cost command tracking Model.soft Model.acceleration
    fun_prop
  obtain ⟨w, hw, hmin⟩ := (compact_hardAt k B t ρ σ x r q).exists_isMinOn
    ⟨z.1, hz.1⟩ hf.continuousOn
  refine ⟨command x r q w.1 w.2, (gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr hw, ?_⟩
  intro y hy
  have hs := signed_of_feasible hy
  exact (hmin hs.1).trans (signed_repair hη hP hs).2

end

end Examples.RACBFACC
