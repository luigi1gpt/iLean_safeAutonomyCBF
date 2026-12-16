module

import Examples.IntegralBarrier
import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry

/-! # §3.5. Regression checks for the two pointwise constructors -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace HOCBFQPChecks

noncomputable section

variable (S : ControlAffineSystem ℝ ℝ) (p : ℝ × ℝ) (b : ℝ × ℝ → ℝ)
  (α : ℕ → ℝ → ℝ) (m : ℕ) (V : ℝ → ℝ) (ε : ℝ) (extra : Bool → AffineConstraint ℝ)

def ordinary := S.hocbfQP b α m p extra (S.relaxedCLFRow V ε p.2 0)
  (fun u ↦ ‖u‖ ^ 2) 1 zero_le_one

example (u δ : ℝ) :
    (ordinary S p b α m V ε extra).Feasible (u, δ) ↔
      u ∈ S.hocbfInputs b α m p ∧ (∀ i, u ∈ (extra i).inputs) ∧ S.clfValue V ε p.2 u ≤ δ := by
  rw [ordinary, hocbfQP_feasible_iff, relaxedCLFRow_residual]

example (l h : ℝ) (hd : S.inputs = (InputBox.scalar l h).inputs) :
    (ordinary S p b α m V ε extra).IsQuadraticProgram ((Unit × Bool) ⊕ Option (Option Bool)) := by
  unfold ordinary hocbfQP
  exact BarrierQP.isQP_box (InputBox.scalar l h) hd isQuadraticObjective_norm_sq

example (l h : ℝ) (hd : S.inputs = (InputBox.scalar l h).inputs) :
    Convex ℝ (ordinary S p b α m V ε extra).feasibleSet := by
  unfold ordinary hocbfQP
  exact BarrierQP.convex (hd.symm ▸ (InputBox.scalar l h).convex_inputs)

open Examples.IntegralBarrier

def integral (q : Point) (soft : AffineConstraint Plane) (effort : Plane → ℝ) :=
  W.ihocbfQP Prod.fst gains 2 q Empty.elim soft effort 1 zero_le_one

variable (q : Point) (soft : AffineConstraint Plane) (effort : Plane → ℝ)

example : (integral q soft effort).IsFeasible := by
  rw [integral, IntegralExtension.ihocbfQP_isFeasible_iff]
  exact ⟨feedback q, selection q, fun i ↦ i.elim⟩

example (d : Plane × ℝ) (hd : (integral q soft effort).Feasible d)
    (hz : q.2.2 ∈ W.bounds.box) :
    W.R d.1.1 + W.J q.2.2 ∈ plant.inputs :=
  IntegralExtension.ihocbfQP_admissible hd hz

example (he : IsQuadraticObjective effort) :
    (integral q soft effort).IsQuadraticProgram (Option (Option ((Unit × Bool) ⊕ Empty))) := by
  unfold integral IntegralExtension.ihocbfQP hocbfQP
  exact BarrierQP.isQP_univ univ_prod_univ he

end
end HOCBFQPChecks
