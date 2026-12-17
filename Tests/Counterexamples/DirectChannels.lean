module

import Examples.DirectChannels
import Mathlib.Tactic.Ring

/-! # Counterexample 47. A missing direct channel in Definition 3.5

The plant has channel orders (2, 2, 1). The reconstruction
R(n₁,n₂) = (n₁,0,0) admits the original certificate but ignores n₂.
Failure belongs to this particular extension. On the same plant and
decision space, Examples.DirectChannels.standard gives a preserving one.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.IntegralBarrier Examples.DirectChannels

namespace DirectChannelChecks

noncomputable section

def dropSecond : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

theorem no_lift : ¬ ∃ n, (extn dropSecond).R n = dirs (.inl true) := by
  rintro ⟨n, hn⟩
  exact zero_ne_one (congrArg (fun u : Input ↦ u.1.2) hn)

theorem ignored_second (w : Point) (n₁ n₂ n₂' ν : ℝ) :
    (extn dropSecond).system.hocbfValue out gains 2 w ((n₁, n₂), ν) =
      (extn dropSecond).system.hocbfValue out gains 2 w ((n₁, n₂'), ν) := by
  rw [actual_value, actual_value]
  rfl

/-- The terminal input row is (1,0,1). Nonvanishing of the full row
does not imply that both direct columns are nonzero. -/
theorem missing_column (w : Point) :
    let row := (extn dropSecond).system.timeLieG
      ((extn dropSecond).system.hocbfPsi out gains 1) w
    row ≠ 0 ∧ row (axis false, 0) = 1 ∧ row (axis true, 0) = 0 ∧ row (0, 1) = 1 := by
  dsimp only
  have h : (extn dropSecond).system.timeLieG
      ((extn dropSecond).system.hocbfPsi out gains 1) w (axis false, 0) = 1 := by
    rw [terminal_row]
    change (1 : ℝ) + 0 + 0 = 1
    simp
  refine ⟨?_, h, ?_, ?_⟩
  · intro he
    rw [he] at h
    exact zero_ne_one h
  · rw [terminal_row]
    change (0 : ℝ) + 0 + 0 = 0
    simp
  · rw [terminal_row]
    simp

theorem loss (a : ℝ) :
    sys.IsIHOCBF ℝ Plane ℝ Prod.fst univ dirs 2 a ∧
    (extn dropSecond).IsIHOCBFWith Prod.fst gains 2 a ∧
    ¬ ∃ lift, (extn dropSecond).PreservesDirectChannels
      Prod.fst (fun j ↦ dirs (.inl j)) lift 2 := by
  have hA : ∃ n, dropSecond n = (1, 0) := ⟨(1, 0), rfl⟩
  refine ⟨original dropSecond hA a, cert dropSecond hA a, ?_⟩
  rintro ⟨lift, hp⟩
  exact no_lift ⟨lift true, hp.reconstruct true⟩

/-- The choice on page 16 meets every input condition with equality
in the main row, regardless of the discarded second component. -/
theorem exact_selection (w : Point) (n₂ : ℝ) :
    let u := (((feedback w).1, n₂), (feedback w).2)
    u ∈ (extn dropSecond).inputs Prod.fst gains 2 w ∧
      (extn dropSecond).system.hocbfValue out gains 2 w u = 0 := by
  intro u
  have hz : (extn dropSecond).system.hocbfValue out gains 2 w u = 0 := by
    rw [actual_value]
    change (feedback w).1 + 0 + (feedback w).2 + 2 * (w.2.1.2 + w.2.2) + w.2.1.1 = 0
    simp only [feedback]
    ring
  exact ⟨⟨⟨mem_univ _, (selection w).1.2⟩, hz.ge⟩, hz⟩

end
end DirectChannelChecks
