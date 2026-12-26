module

import ILeanSafeAutonomyCBF
import all IntegralDemo.AdaptiveQP
import all IntegralDemo.PACBF
import all IntegralDemo.RelaxationQP
import all IntegralDemo.RACBF
import Mathlib.Tactic.Linarith

/-! # ADA-004 from the public library

Compare two scalar designs on the physical box [1,2]. The PACBF design
uses the same plant and timed box as the RACBF design. The original
PACBF certificate was for a different plant and is not used here.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison
open IntegralDemo.RelaxationAdaptive (S D certificate row aux_row)
open IntegralDemo.RelaxationQP (B box)

namespace IntegralDemo.AdaptiveProjection

noncomputable section

def P : PACBF.Design ℝ ParameterAdaptive.Z ℝ Unit ParameterAdaptive.D :=
  { AdaptiveQP.design with plant := S, bounds := box }

abbrev penalty (t x : ℝ) := penaltyCommands (P.point t (x, 0)) univ
abbrev relaxation (t x : ℝ) := relaxationCommands (B.point t (x, 1))

theorem same_commands {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    relaxation t x = penalty t x ∧ penalty t x = Icc 1 2 := by
  have hd : (P.point t (x, 0)).domain.Nonempty := by
    refine ⟨(1, 0), ⟨mem_univ _, mem_univ _, ?_⟩, fun _ ↦ ⟨le_rfl, one_le_two⟩⟩
    intro j hj
    change j + 1 < 1 at hj
    omega
  have hbox : penalty t x = Icc 1 2 := by
    rw [penalty, full_box P t x 0 hx hd]
    ext u
    exact ⟨fun h ↦ h.2 (), fun h ↦ ⟨mem_univ _, fun _ ↦ h⟩⟩
  have h := comparison P B t x 0 1 rfl rfl hx hd certificate ht rfl
  refine ⟨h.2.2.mpr ?_, hbox⟩
  intro u hu
  have hu1 : 1 ≤ u := (show u ∈ Icc (1 : ℝ) 2 from hbox ▸ hu).1
  change 0 ≤ RACBF.combined S S D t (x, 1) u
  rw [RACBF.combined, row, aux_row]
  dsimp
  linarith

end

end IntegralDemo.AdaptiveProjection
