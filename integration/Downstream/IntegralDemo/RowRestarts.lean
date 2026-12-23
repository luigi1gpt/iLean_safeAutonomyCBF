module

import all IntegralDemo.SecondOrderRestarts
import IntegralDemo.PositivePlant
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Two physical rows on the second-order plant

For q' = exp(v) - q, v' = u, require q ≥ 0 and v ≥ 0 on every new
planning interval. Both rows share one state trajectory and one input.
Keep the old position classifier to prove position preservation. The
encoded scalar inequality has zero derivative throughout the quadrant.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning IntegralDemo.PositivePlant
open IntegralDemo.SecondOrderRestarts

namespace IntegralDemo.RowRestarts

noncomputable section

def rows : Bool → State → ℝ
  | false => Prod.fst
  | true => Prod.snd

theorem smooth_rows (j : Bool) : ContDiff ℝ 1 (rows j) := by
  cases j
  · exact contDiff_fst
  · exact contDiff_snd

def quadrant : Set State := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

theorem rows_iff (z : State) : (∀ j, 0 ≤ rows j z) ↔ z ∈ quadrant := by
  constructor
  · exact fun h ↦ ⟨h false, h true⟩
  · rintro ⟨hq, hv⟩ (_ | _)
    · exact hq
    · exact hv

variable (T : ℝ) (hT : 0 < T)

/-- Add the second physical inequality without changing the horizon or cost. -/
def jointProblem : OCP State ℝ Unit := (problem T hT).withRows rows smooth_rows

include hT in
theorem one_plan {z : State} (hz : z ∈ quadrant) :
    S.RowsPlan rows T z (path z) (fun _ ↦ 0) := by
  have hp := plan T hT (z := z) hz.1
  refine ⟨hp.start, hp.solution, fun t ht ↦ ⟨hp.inputs t ht, (rows_iff _).mpr ?_⟩⟩
  exact ⟨hp.safe t ht, hz.2⟩

include hT in
theorem rows_feasible_iff (z : State) :
    S.RowsFeasible rows T z ↔ z ∈ quadrant := by
  constructor
  · rintro ⟨x, u, hx⟩
    rw [← hx.1]
    exact (rows_iff _).mp (hx.2.2 0 (left_mem_Icc.mpr hT.le)).2
  · exact fun hz ↦ ⟨_, _, one_plan T hT hz⟩

theorem exact_starts : (jointProblem T hT).feasibleStarts = quadrant :=
  Set.ext fun z ↦ ((problem T hT).mem_withRows_iff rows smooth_rows z).trans
    (rows_feasible_iff T hT z)

/-- A continuous exact score exists for the joint physical labels. -/
theorem continuous_score :
    ∃ G, Continuous G ∧ FitsStates id G (· ∈ (jointProblem T hT).feasibleStarts) univ := by
  apply exists_continuous_fitsStates_id_iff.mpr
  rw [exact_starts]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)

/-- Scalar encoding preserves the physical constraints but flattens the derivative. -/
theorem flat {z : State} (hz : z ∈ (jointProblem T hT).feasibleStarts) :
    fderiv ℝ (jointProblem T hT).b z = 0 := by
  rw [exact_starts] at hz
  exact OCP.fderiv_conjunction_eq_zero smooth_rows ((rows_iff z).mpr hz)

/-- Zero feedback fixes the second coordinate of every solution. -/
theorem velocity {x : ℝ → State} (hx : IsSolution (S.closedLoop k) x)
    {t : ℝ} (ht : 0 ≤ t) : (x t).2 = (x 0).2 := by
  have he := ControlAffineSystem.constantInput_unique (S := S) (u := 0)
    (IsSolutionOn.mono (T := Ici 0) hx (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
    (path_on (x 0) _) (start (x 0)).symm
  rw [he (right_mem_Icc.mpr ht)]
  rfl

/-- The old position restart and velocity constancy imply membership in
the quadrant. At each time we construct a single new full-length plan. -/
theorem joint_invariant :
    IsFeasibilityForwardInvariant (S.closedLoop k) (jointProblem T hT).feasibleStarts := by
  apply ((problem T hT).withRows_invariant_iff rows smooth_rows k).mpr
  intro x hx h0 t ht
  have hz := (rows_feasible_iff T hT _).mp h0
  have hq := (feasible_iff T hT (x t)).mp (restarts T hT hx hz.1 t ht)
  have hv : 0 ≤ (x t).2 := (velocity hx ht).symm ▸ hz.2
  exact ⟨_, _, one_plan T hT (z := x t) ⟨hq, hv⟩⟩

include hT in
theorem rows_invariant :
    IsFeasibilityForwardInvariant (S.closedLoop k) {z | S.RowsFeasible rows T z} := by
  have he : (jointProblem T hT).feasibleStarts = {z | S.RowsFeasible rows T z} :=
    Set.ext ((problem T hT).mem_withRows_iff rows smooth_rows)
  rw [← he]
  exact joint_invariant T hT

/-- Choose a global execution first. Each restart uses the same pair
for both rows and for the scalar OCP, including at both endpoints. -/
theorem run_from_quadrant (z : State) (hz : z ∈ quadrant) :
    ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, ∃ y u, S.RowsPlan rows T (x t) y u ∧
        ({ jointProblem T hT with initial := x t } : OCP State ℝ Unit).Feasible y u := by
  obtain ⟨x, hx, h0, hr⟩ := (S.exists_rows_restarts_iff (rows_invariant T hT)).mpr
    (complete.onSet _) z ((rows_feasible_iff T hT z).mpr hz)
  refine ⟨x, hx, h0, ?_⟩
  intro t ht
  obtain ⟨y, u, hp⟩ := hr t ht
  exact ⟨y, u, hp, ((problem T hT).withRows_feasible_iff rows smooth_rows (x t) y u).mpr hp⟩

end
end IntegralDemo.RowRestarts
