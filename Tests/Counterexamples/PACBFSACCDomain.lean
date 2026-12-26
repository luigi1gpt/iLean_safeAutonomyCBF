module

import Examples.PACBFSACCDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 129. The domain in (6.7) admits negative penalties

At the boundary b = 0, the actual row for the fixed gains of Example 6.2
has maximum r − 2. Allowing all auxiliary inputs does not repair the
supremum at r = 0 or the row at r = 1. The witness is outside the
auxiliary-safe domain and makes no claim about different gains.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples.PACBFSACCDomain
open Examples.ACC (sys gap rel)
open Examples.ACC.PACBF (level)
open Examples.SingleIntegrator (integrator)

namespace Counterexamples.PACBFSACCDomain

noncomputable section

abbrev S := sys 2 (-1) 1
abbrev V := value S integrator (D 1)

def bad : State := ((1, 1), -3)

theorem main_only (t : ℝ) :
    bad ∈ region S integrator (D 1) ∧ bad ∉ safe S integrator (D 1) t := by
  rw [region_iff, safe_iff]
  norm_num [bad, gap, level, rel]

theorem admissible (t : ℝ) (w : ℝ × ℝ) :
    w ∈ decisions S integrator (D 1) t bad.2 ↔
      w.1 ∈ Icc (-1) 1 ∧ 3 ≤ w.2 := by
  rw [decisions_iff]
  refine and_congr_right fun _ ↦ ?_
  change 0 ≤ w.2 - 3 ↔ _
  exact sub_nonneg

theorem exact_sup (t r : ℝ) :
    (⨆ w : decisions S integrator (D 1) t bad.2, (V bad r w : EReal)) =
      ((r - 2 : ℝ) : EReal) := by
  rw [boundary_sup (by norm_num : (-1 : ℝ) ≤ 1) t bad (sub_self 1)]
  congr 1
  norm_num [bad, rel]
  ring

theorem feasible_iff (t r : ℝ) :
    (inputs S integrator (D 1) V t bad r).Nonempty ↔ 2 ≤ r := by
  rw [boundary_feasible_iff (by norm_num : (-1 : ℝ) ≤ 1) t bad (sub_self 1)]
  norm_num [bad, rel]

theorem threshold_witness (t : ℝ) :
    ((-1, 3) : ℝ × ℝ) ∈ inputs S integrator (D 1) V t bad 2 ∧ V bad 2 (-1, 3) = 0 := by
  have hv : V bad 2 (-1, 3) = 0 := by
    rw [V, boundary_value _ _ _ _ _ (sub_self 1)]
    norm_num [bad, rel]
  exact ⟨⟨(admissible t _).mpr (by norm_num), hv.ge⟩, hv⟩

theorem counterexample129 :
    bad ∈ region S integrator (D 1) ∧ bad ∉ safe S integrator (D 1) 0 ∧
    (∀ r : ℝ, (⨆ w : decisions S integrator (D 1) 0 bad.2, (V bad r w : EReal)) =
      ((r - 2 : ℝ) : EReal)) ∧
    (∀ r : ℝ, (inputs S integrator (D 1) V 0 bad r).Nonempty ↔ 2 ≤ r) ∧
    ¬(inputs S integrator (D 1) V 0 bad 0).Nonempty ∧
    ¬(inputs S integrator (D 1) V 0 bad 1).Nonempty ∧
    IsPACBFOnSafeWith S integrator (D 1) V 0 ∧
    ¬ IsPACBFWith S integrator (D 1) V 0 ∧
    ¬ IsBookPACBFWith S integrator (D 1) (O 2) 0 := by
  have h : ¬ IsPACBFWith S integrator (D 1) V 0 := by
    intro h
    have hs := h.sup_nonneg 0 le_rfl bad (main_only 0).1 0 le_rfl
    rw [exact_sup, EReal.coe_nonneg] at hs
    norm_num at hs
  refine ⟨(main_only 0).1, (main_only 0).2, exact_sup 0, feasible_iff 0,
    by rw [feasible_iff]; norm_num, by rw [feasible_iff]; norm_num,
    certificate 2 1 (by norm_num) (by norm_num), h, ?_⟩
  rw [IsBookPACBFWith, expansion]
  exact h

/-- The same physical initial state admits an actual augmented trajectory
with p(0) = 0, including the book's terminal weight and the zero test. -/
example (d : ℝ) :
    (path 0).1 = bad.1 ∧ (path 0).2 = 0 ∧
    IsSolution ((joint S integrator).closedLoop (fun _ ↦ (0, 1))) path ∧
    ∀ t ∈ Icc 0 d, path t ∈ safe S integrator (D 1) t ∧
      (0, 1) ∈ inputs S integrator (D 1) V t (path t) 0 ∧
      (0, 1) ∈ inputs S integrator (D 1) V t (path t) 1 := by
  refine ⟨by simp [path, bad], rfl, path_solution, fun t ht ↦ ?_⟩
  exact ⟨path_safe (r := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) t ht,
    path_inputs _ _ ht.1 le_rfl, path_inputs _ _ ht.1 zero_le_one⟩

end

end Counterexamples.PACBFSACCDomain
