module

import all Tests.Piecewise
import all Tests.Counterexamples.Piecewise
import ILeanSafeAutonomyCBF.Feasibility.RowBridge

/-! # The state encoding does not change the solution concept at a switch -/

open Set SafeAutonomyCBF

namespace RowBridgeTests

noncomputable section

/-- No rows: there must still be an actual controlled solution. -/
example {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (P : OCP E U ι)
    (b : Empty → E → ℝ) (x : ℝ → E) (u : ℝ → U) :
    (P.withRows b (fun j ↦ j.elim)).Feasible x u ↔ P.Admissible x u := by
  constructor
  · exact fun h ↦ ⟨h.start, h.solution, h.inputs⟩
  · intro h
    exact ⟨⟨h.start, h.solution, h.inputs⟩,
      fun _ _ ↦ (OCP.conjunction_nonneg_iff _ _).mpr fun j ↦ j.elim⟩

/-- One row, at every initial state, recovers the original problem. -/
example {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (P : OCP E U ι) (z : E) :
    z ∈ P.feasibleStarts ↔ P.sys.RowsFeasible (fun _ : Unit ↦ P.b) P.T z := by
  let Q : OCP E U ι := { P with initial := z }
  exact exists_congr fun x ↦ exists_congr fun u ↦
    Q.feasible_iff_rowsPlan (b := fun _ : Unit ↦ P.b)
      (fun _ ↦ ⟨fun h _ ↦ h, fun h ↦ h ()⟩) x u

section
open VelocityMatch

/-- Different commands at the switch are allowed if the velocities agree. -/
theorem jump :
    u 0 1 ≠ u 1 1 ∧ P.sys.RowsPlan (fun j : Bool ↦ if j then id else Neg.neg)
      P.T P.initial (τ.prefixStitch 1 0) (τ.prefixStitch 1 u) := by
  refine ⟨classical_despite_jump.1, (pieces.toPiecewiseAdmissible.rowsPlan_iff ?_).mpr matched⟩
  intro t _ j
  cases j <;> simp [SampledData.Schedule.prefixStitch]

end

section
open PiecewiseCounterexample

/-- Counterexample 24 satisfies both rows. Its corner still prevents the
stitched pair from witnessing classical feasibility on the whole interval. -/
theorem corner :
    ¬ P.sys.RowsPlan (fun j : Bool ↦ if j then P.b else fun _ ↦ 1)
      P.T P.initial (τ.prefixStitch 1 x) (τ.prefixStitch 1 u) := by
  have hs : ∀ t ∈ Icc 0 P.T, ∀ j : Bool,
      0 ≤ (if j then P.b else fun _ ↦ 1) (τ.prefixStitch 1 x t) := by
    intro t ht j
    cases j
    · exact zero_le_one
    · exact piecewiseOCP.safe t ht
  intro h
  have ha := piecewiseOCP.toPiecewiseAdmissible
  exact piecewise_not_classical.2.2.1 _ (ha.admissible_iff.mpr ((ha.rowsPlan_iff hs).mp h))

end
end
end RowBridgeTests
