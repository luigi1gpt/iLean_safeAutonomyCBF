module

import Examples.PACBFSACCAlternative
import Mathlib.Tactic.NormNum

/-! # The distinction between fixed and existential gains in counterexample 129 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (sys gap)
open Examples.SingleIntegrator (integrator id_classKOn)
open Examples.PACBFSACCAlternative

example : IsPACBF (sys 2 (-1) 1) integrator (gap 1) (fun _ ↦ id) 2 0 :=
  existential_certificate 2 (-1) 1 1 (by norm_num) (by norm_num)

example : ¬IsPACBFWith (sys 2 (-1) 1) integrator (Examples.PACBFSACCDomain.D 1)
    (value (sys 2 (-1) 1) integrator (Examples.PACBFSACCDomain.D 1)) 0 := by
  have h : data 1 id = Examples.PACBFSACCDomain.D 1 := by
    simp [data, Examples.PACBFSACCDomain.D]
  rw [← h, certificate_iff 2 (-1) 1 1 id (by norm_num) (by norm_num) (id_classKOn _) contDiff_id]
  simp
