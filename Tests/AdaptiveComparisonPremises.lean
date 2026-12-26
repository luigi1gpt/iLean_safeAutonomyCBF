module

import all Tests.Counterexamples.AdaptiveComparison
import all Tests.Counterexamples.PACBFContact
import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveComparison
import Mathlib.Tactic.NormNum

/-! # ADA-004: compare the frozen projections without a PACBF certificate

Repeat the strict comparison in Counterexample 127 using the scalar RACBF
certificate directly. Vary only the terminal gain to test which of its
properties the comparison needs at the specified point.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison
open Counterexamples.AdaptiveComparison (P R Pen plant domain)
open Counterexamples.PACBFContact (D Z)
open Tests.RACBFSelection (data scalar_certificate)

namespace Tests.AdaptiveComparisonPremises

noncomputable section

def params (g : ℝ → ℝ) : PACBF.Data ℝ Z := { D with α := fun _ ↦ g }

def design (g : ℝ → ℝ) : PACBF.Design ℝ Z ℝ Unit (params g) :=
  ⟨P.order, P.plant, P.aux, P.bounds, P.error, P.rate, P.rate_pos, P.objective⟩

theorem separating_row :
    RACBF.combined plant plant (data 1) 0 (2, 1) (-3) = -1 := by
  rw [RACBF.combined, RACBFSelection.row, Examples.SingleIntegrator.value]
  erw [RACBFSelection.aux_row]
  norm_num

/-- At order one the hard domain is independent of g. Use the same
witness for the domain and for the separating command. -/
theorem strict (g : ℝ → ℝ) (hg : 0 < g 2) :
    Counterexamples.AdaptiveComparison.Rel ⊂ penaltyCommands ((design g).point 0 (2, 0)) univ := by
  have hmem : ((-3 : ℝ), (0 : Z)) ∈ ((design g).point 0 (2, 0)).domain :=
    (domain 0 2 _).mpr (by change (-3 : ℝ) ∈ Icc (-4) 0; constructor <;> norm_num)
  have h := comparison (design g) R 0 2 0 1 rfl rfl hg ⟨_, hmem⟩
    (scalar_certificate zero_lt_one) le_rfl rfl
  apply h.2.1.mpr
  refine ⟨-3, (free_iff _ _).mpr ⟨0, hmem, Or.inr hg⟩, ?_⟩
  exact separating_row.trans_lt (by norm_num)

/-- Recover the original instance without using the paired certificates
or the prior strict inclusion. -/
theorem original : Counterexamples.AdaptiveComparison.Rel ⊂ Pen univ := strict id (by norm_num)

/-- The constant function is positive at 2 but fails the class K origin
condition. This only tests a projection, not trajectory safety. -/
theorem without_certificate :
    (∀ a, ¬ PACBF.IsPACBFWith plant P.aux (params (fun _ ↦ 2))
      (PACBF.value plant P.aux (params (fun _ ↦ 2))) a) ∧
    Counterexamples.AdaptiveComparison.Rel ⊂
      penaltyCommands ((design (fun _ ↦ 2)).point 0 (2, 0)) univ := by
  refine ⟨fun _ h ↦ ?_, strict _ (by norm_num)⟩
  have hzero : (2 : ℝ) = 0 := (h.gain 0 Nat.one_pos).zero
  norm_num at hzero

end

end Tests.AdaptiveComparisonPremises
