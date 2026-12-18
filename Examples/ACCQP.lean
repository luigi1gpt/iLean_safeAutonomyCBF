module

public import Examples.ACCComparison
public import Examples.ACCTracking
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 4.3: physical ACC point problem

The gain in the last row of (4.36) is one. The speed condition (4.35)
is a state predicate, distinct from this derivative inequality.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output tracking)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) (p q vd ε w : ℝ) (hw : 0 ≤ w)

/-- Shared physical input, high-order safety row and speed CBF row. -/
def Hard (x : ℝ × ℝ) (u : ℝ) : Prop :=
  u ∈ A.system.inputs ∧ u / A.mass ≤ A.cap p q x ∧
    ratio p q * (u / A.mass) ≤ ratio p q * (A.resistance x.1 / A.mass) + A.candidate p q x

/-- Lower endpoint of the free slack ray for the speed tracking output. -/
def soft (x : ℝ × ℝ) (u : ℝ) :=
  2 * (x.1 - vd) * A.acceleration x.1 u + ε * (x.1 - vd) ^ 2

/-- The corrected problem, with the squared acceleration cost. -/
def program (x : ℝ × ℝ) : PointProblem ℝ where
  hard := {u | A.Hard p q x u}
  residual := A.soft vd ε x
  effort := A.effort x.1
  weight := w
  weight_nonneg := hw

variable {x : ℝ × ℝ}

/-- The derivative and the state term of the speed CBF, not the speed cap alone. -/
theorem candidate_row (hv : 0 < x.1) (u : ℝ) :
    0 ≤ A.system.cbfValue (A.candidate p q) id x u ↔
      ratio p q * (u / A.mass) ≤ ratio p q * (A.resistance x.1 / A.mass) + A.candidate p q x := by
  rw [cbfValue, A.candidate_drift p q hv, A.candidate_parallel, smul_apply, smul_eq_mul,
    A.lieF_gap, A.lieG_rel, id_eq, mul_neg, ← sub_eq_add_neg, sub_add_eq_add_sub, sub_nonneg]

theorem tracking_row (hv : 0 < x.1) (u : ℝ) :
    A.system.clfValue (tracking vd) ε x u = A.soft vd ε x u := by
  unfold clfValue lieF lieG tracking
  rw [fderiv_fun_pow 2 (differentiableAt_fst.sub_const vd), fderiv_sub_const, fderiv_fst]
  simp [soft, system, A.moving_eq hv, acceleration, div_eq_mul_inv, two_smul]
  ring

/-- Equivalence for the full decision, including the same slack in both formulations. -/
theorem program_feasible_iff (hv : 0 < x.1) (t : ℝ) (z : ℝ × ℝ) :
    (A.program p q vd ε w hw x).Feasible z ↔
      (A.system.hocbfQP (output A.l₀) (gains p q) 2 (t, x)
        (fun _ : Unit ↦ A.system.cbfRow (A.candidate p q) id x)
        (A.system.relaxedCLFRow (tracking vd) ε x 0) (A.effort x.1) w hw).Feasible z := by
  rw [hocbfQP_feasible_iff, mem_hocbfInputs_iff, A.acceleration_iff p q t hv,
    relaxedCLFRow_residual, A.tracking_row vd ε hv]
  simp only [mem_cbfRow_iff, A.candidate_row p q hv, forall_const, PointProblem.Feasible,
    program, mem_ofPred_eq, Hard, and_assoc]

/-- On the speed-compatible branch the extra row preserves pointwise
feasibility, but does not supply the missing high-order margin. -/
theorem program_iff (hp : 0 < p) (hq : 0 < q) (hv : 0 < x.1) (hs : x.1 ≤ A.speedLimit p q) :
    (A.program p q vd ε w hw x).IsFeasible ↔ 0 ≤ A.margin p q x := by
  rw [PointProblem.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hh, _⟩
    exact (A.margin_iff p q 0 hv).mpr
      ⟨u, hu, (A.acceleration_iff p q 0 hv u).mpr hh⟩
  · intro h
    have hi : ClassKOn id (Ici (0 : ℝ)) :=
      ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
    obtain ⟨u, ⟨⟨hu, hh⟩, _, hc⟩, _⟩ := (A.joint_iff p q hp hq hv hs hi 0).mp h
    exact ⟨u, hu, (A.acceleration_iff p q 0 hv u).mp hh, (A.candidate_row p q hv u).mp hc⟩

end
end Examples.ACCResistance.Model
