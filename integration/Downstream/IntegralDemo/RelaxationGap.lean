module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A downstream use of the two-chain projection and safety certificate -/

open Set SafeAutonomyCBF.RACBF.Gap

namespace IntegralDemo.RelaxationGap

noncomputable section

/-- Same relative speed and a one-metre reserve. At 0.3 the auxiliary
interval is a singleton. A command of 0.35 cannot be repaired. -/
theorem cutoff (a : ℝ) :
    (∃ ν, 0 ≤ aux (1/10) 1 1 3 0 ν ∧ 0 ≤ main (1/10) 1 0 0 4 0 3 0 a ν) ↔
      a ≤ 3/10 := by
  rw [exists_iff, matched]
  norm_num

example : ∃ ν ∈ Icc (-1 : ℝ) 1, 0 ≤ aux (1/10) 1 1 3 0 ν ∧
    0 ≤ main (1/10) 1 0 0 4 0 3 0 (3/10) ν := by
  rw [bounded_iff]
  norm_num [aux, SafeAutonomyCBF.RACBF.Gap.main, max_def, min_def]

example : ¬ ∃ ν, 0 ≤ aux (1/10) 1 1 3 0 ν ∧ 0 ≤ main (1/10) 1 0 0 4 0 3 0 (7/20) ν := by
  rw [cutoff]
  norm_num

/-- A nonconstant gap at a worst corner of the disturbance rectangle. -/
theorem reserve (t : ℝ) (ht : t ∈ Icc 0 30) : 3 ≤ 4 + t ∧ 1 ≤ 4 + t := by
  have h := safe_on (c := 0) (d := 30) (k₁ := 1/10) (k₂ := 1) (j₁ := 1/10) (j₂ := 1)
    (ρ := 1/10) (σ := 1/5) (ra := 1) (b := fun s ↦ 4 + s) (s := fun _ ↦ 11/10)
    (r := fun _ ↦ 3) (q := fun _ ↦ 0) (a := fun _ ↦ -(1/5)) (ν := fun _ ↦ 0)
    (w := fun _ ↦ -(1/10)) (e := fun _ ↦ 1/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [level]) (by norm_num) (by norm_num)
    (fun s _ ↦ by
      rw [show (11/10 : ℝ) + -(1/10) = 1 by norm_num]
      exact ((hasDerivAt_id' s).const_add 4).hasDerivWithinAt)
    (fun _ _ ↦ by rw [neg_neg, sub_self]; exact hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _) (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun s hs ↦ by unfold SafeAutonomyCBF.RACBF.Gap.main; linarith [hs.1])
    (fun _ _ ↦ by norm_num [aux]) t ht
  exact ⟨h.1, h.2.2.2.2.1⟩

end

end IntegralDemo.RelaxationGap
