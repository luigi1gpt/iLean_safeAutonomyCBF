module

public import Examples.RACBFACC
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact scalar decision test for an ACC force box -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)

namespace Examples.RACBFACC

@[expose] public noncomputable section

variable (k η P target κ : ℝ) (B : ForceBounds) (t ρ σ : ℝ) (x : ℝ × ℝ) (r q : ℝ)

/-- The physical projection includes both soft rows with their own slacks. -/
theorem projected_iff (u : ℝ) :
    (∃ z, (gained k η P target κ B t ρ σ x r q).Feasible z ∧ z.1.1 = u) ↔
      u ∈ (B.box.atTime t).inputs ∧ table.acceleration x.1 u ≤
        RACBF.Gap.cap k 1 (1/10) 1 1 ρ σ (gap table.l₀ x) (rel table.vp x) r q := by
  rw [← RACBF.Gap.exists_iff]
  constructor
  · rintro ⟨⟨⟨u, ν⟩, δ, d⟩, h, rfl⟩
    exact ⟨h.1.1, ν, h.1.2⟩
  · rintro ⟨hu, ν, hh⟩
    refine ⟨((u, ν), max 0 (tracking target κ r q ν), fun _ ↦ table.soft
      ACCResistance.desired ACCResistance.rate x u), ⟨⟨hu, hh⟩, le_max_left _ _, ?_,
        fun _ ↦ le_rfl⟩, rfl⟩
    change 0 ≤ -tracking target κ r q ν + max 0 (tracking target κ r q ν) * 1
    rw [mul_one, add_comm, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (le_max_right _ _)

def margin :=
  RACBF.Gap.cap k 1 (1/10) 1 1 ρ σ (gap table.l₀ x) (rel table.vp x) r q -
    table.acceleration x.1 (B.lower t)

/-- Retargeting and reweighting have no effect on this instantaneous test. -/
theorem feasible_iff :
    (gained k η P target κ B t ρ σ x r q).IsFeasible ↔ 0 ≤ margin k B t ρ σ x r q := by
  rw [margin, sub_nonneg]
  constructor
  · rintro ⟨z, hz⟩
    have h := (projected_iff k η P target κ B t ρ σ x r q _).mp ⟨z, hz, rfl⟩
    exact le_trans (div_le_div_of_nonneg_right
      (sub_le_sub ((B.mem_iff _ _).mp h.1).1 le_rfl) table.mass_pos.le) h.2
  · intro h
    have hb := (B.mem_iff t 0).mp (B.zero_mem t)
    obtain ⟨z, hz, _⟩ := (projected_iff k η P target κ B t ρ σ x r q (B.lower t)).mpr
      ⟨(B.mem_iff _ _).mpr ⟨le_rfl, hb.1.trans hb.2⟩, h⟩
    exact ⟨z, hz⟩

theorem matched_iff :
    (tuned η P target κ B t ρ σ x r q).IsFeasible ↔
      σ + 11 / 10 * ρ + 1 / 10 ≤
        11 / 10 * rel table.vp x + 1 / 10 * gap table.l₀ x -
          table.acceleration x.1 (B.lower t) := by
  rw [tuned, feasible_iff, margin, RACBF.Gap.matched]
  constructor <;> intro h <;> linarith

end
end Examples.RACBFACC
