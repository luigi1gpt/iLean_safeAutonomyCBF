module

public import Examples.RACBFBraking
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform instantaneous feasibility for the matched ACC design

Use net gap b as the independent variable and pass the actual separation
b + l₀ to the original frozen program. The speed bound is a state domain,
not an extra acceleration inequality. Neither qualification predicate
includes feasibility of the terminal rows.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF SafeAutonomyCBF.RACBF.Gap
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model)
open Examples.RACBFACC (tuned comparison margin command gained_command_iff)
open Examples.RACBFBraking

namespace Examples.RACBFThreshold

@[expose] public noncomputable section

def frozen (η P target κ : ℝ) (B : ForceBounds) (t ρ σ v b r q : ℝ) : Prop :=
  (tuned η P target κ B t ρ σ (v, b + table.l₀) r q).IsFeasible

def allStates (B : ForceBounds) (t ρ σ : ℝ) : Prop :=
  CoversDomain (Ioc 0 30) (1/10) 1 ρ table.vp (frozen (5/1000) (495/1000) 3 (1/10) B t ρ σ)

def strictStates (B : ForceBounds) (t ρ σ : ℝ) : Prop :=
  CoversStrict (Ioc 0 30) (1/10) 1 ρ table.vp (frozen (5/1000) (495/1000) 3 (1/10) B t ρ σ)

def threshold (ρ σ : ℝ) :=
  (1611/1000 + ρ/10 + σ - (3751/10)/1650) / (981/100)

/-- Physical state at the upper speed bound with both first levels zero. -/
def corner (ρ : ℝ) : ℝ × ℝ := (30, 1721/10 + 10 * ρ)

variable {B : ForceBounds} {t cd ρ σ : ℝ}

theorem point_iff (η P target κ : ℝ) (B : ForceBounds) (t ρ σ v b r q : ℝ) :
    frozen η P target κ B t ρ σ v b r q ↔
      table.acceleration v (B.lower t) ≤
        cap (1/10) 1 (1/10) 1 1 ρ σ b (table.vp - v) r q := by
  rw [frozen, tuned, RACBFACC.feasible_iff, margin, sub_nonneg]
  simp only [gap, rel, add_sub_cancel_right]

theorem closing (hρ : 0 ≤ ρ) : table.vp - 30 - ρ ≤ 0 := by
  norm_num [table]
  linarith

theorem worst (B : ForceBounds) (t ρ σ : ℝ) (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 30) :
    score B t ρ σ 30 ≤ score B t ρ σ v :=
  (score_strictAntiOn B t ρ σ).antitoneOn hv (by norm_num) hv.2

/-- The minimum is over the actual margins, not the speed lower bounds alone. -/
theorem least (B : ForceBounds) (t σ : ℝ) (hρ : 0 ≤ ρ) :
    IsLeast {m : ℝ | ∃ v ∈ Ioc (0 : ℝ) 30, ∃ b r q,
      Qualified (1/10) 1 ρ b (table.vp - v) r q ∧
      margin (1/10) B t ρ σ (v, b + table.l₀) r q = m} (score B t ρ σ 30) := by
  simp only [margin, gap, rel, add_sub_cancel_right]
  exact margin_minimum (a := fun v ↦ table.acceleration v (B.lower t))
    (k := 1/10) (j := 1) (σ := σ) (by norm_num) zero_le_one (by norm_num)
    (closing hρ) (worst B t ρ σ) 1

theorem corner_levels (hρ : 0 ≤ ρ) :
    gap table.l₀ (corner ρ) = 1621/10 + 10 * ρ ∧
    Qualified (1/10) 1 ρ (gap table.l₀ (corner ρ)) (rel table.vp (corner ρ)) 1 0 ∧
    level (1/10) ρ (gap table.l₀ (corner ρ)) (rel table.vp (corner ρ)) 1 0 = 0 ∧
    (0 : ℝ) + 1/10 * (1 - 1) = 0 := by
  norm_num [corner, gap, rel, table, Qualified, level]
  constructor
  · ring
  · exact ⟨⟨by linarith, by linarith⟩, by ring⟩

theorem corner_margin (B : ForceBounds) (t ρ σ : ℝ) :
    margin (1/10) B t ρ σ (corner ρ) 1 0 = score B t ρ σ 30 := by
  rw [margin, matched, score]
  simp only [gap, rel, corner, table]
  ring

/-- All soft-row parameters are left arbitrary. -/
theorem all_iff (η P target κ : ℝ) (B : ForceBounds) (t σ : ℝ) (hρ : 0 ≤ ρ) :
    CoversDomain (Ioc 0 30) (1/10) 1 ρ table.vp (frozen η P target κ B t ρ σ) ↔
      0 ≤ score B t ρ σ 30 :=
  uniform_iff (a := fun v ↦ table.acceleration v (B.lower t)) (σ := σ) (j := 1)
    (by norm_num) zero_lt_one (by norm_num) (closing hρ) (worst B t ρ σ)
    (fun v _ ↦ point_iff η P target κ B t ρ σ v)

theorem strict_iff (η P target κ : ℝ) (B : ForceBounds) (t σ : ℝ) (hρ : 0 ≤ ρ) :
    CoversStrict (Ioc 0 30) (1/10) 1 ρ table.vp (frozen η P target κ B t ρ σ) ↔
      0 ≤ score B t ρ σ 30 :=
  uniform_strict_iff (a := fun v ↦ table.acceleration v (B.lower t)) (σ := σ) (j := 1)
    (by norm_num) zero_lt_one (by norm_num) (closing hρ) (worst B t ρ σ)
    (fun v _ ↦ point_iff η P target κ B t ρ σ v)

theorem score_iff (h : HasBrake B t cd) (ρ σ : ℝ) :
    0 ≤ score B t ρ σ 30 ↔ threshold ρ σ ≤ cd := by
  rw [score_top h, threshold, div_le_iff₀ (by norm_num : (0 : ℝ) < 981/100)]
  constructor <;> intro <;> linarith

theorem brake_iff (h : HasBrake B t cd) (hρ : 0 ≤ ρ) (σ : ℝ) :
    allStates B t ρ σ ↔ threshold ρ σ ≤ cd :=
  (all_iff _ _ _ _ _ _ _ hρ).trans (score_iff h ρ σ)

theorem strict_brake_iff (h : HasBrake B t cd) (hρ : 0 ≤ ρ) (σ : ℝ) :
    strictStates B t ρ σ ↔ threshold ρ σ ≤ cd :=
  (strict_iff _ _ _ _ _ _ _ hρ).trans (score_iff h ρ σ)

/-- The equality case is attainable. The exact lower force with zero
auxiliary acceleration and the ordinary tracking slacks suffices. -/
theorem critical (h : HasBrake B t (threshold ρ σ)) :
    margin (1/10) B t ρ σ (corner ρ) 1 0 = 0 ∧
    (comparison B t ρ σ (corner ρ) 1 0).Feasible (command (corner ρ) 1 0 (B.lower t) 0) := by
  have he : margin (1/10) B t ρ σ (corner ρ) 1 0 = 0 := by
    rw [corner_margin, score_top h, threshold]
    ring
  refine ⟨he, (gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · have hz := (B.mem_iff t 0).mp (B.zero_mem t)
    exact (B.mem_iff _ _).mpr ⟨le_rfl, hz.1.trans hz.2⟩
  · norm_num [RACBF.Gap.aux]
  · rw [margin, matched] at he
    unfold RACBF.Gap.main
    linarith

/-- Neither hard input can be changed at the critical state and coefficient.
The feasibility claim does not fix the algebraic slacks. -/
theorem critical_inputs (h : HasBrake B t (threshold ρ σ)) {z : RACBFACC.Cmd}
    (hz : (comparison B t ρ σ (corner ρ) 1 0).Feasible z) :
    z.1 = (B.lower t, 0) := by
  have he := (critical h).1
  obtain ⟨hu, hν, hm⟩ := hz.1
  have hlo := ((B.mem_iff t _).mp hu).1
  have hn : 0 ≤ z.1.2 := by simpa [RACBF.Gap.aux] using hν
  have ha : table.acceleration (corner ρ).1 z.1.1 - table.acceleration (corner ρ).1 (B.lower t) =
      (z.1.1 - B.lower t) / 1650 := by
    simp only [Model.acceleration, table]
    ring
  rw [margin, matched] at he
  unfold RACBF.Gap.main at hm
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

end

end Examples.RACBFThreshold
