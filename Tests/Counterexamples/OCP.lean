module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A feasible OCP for which the CBF replacement has no feasible trajectory

Equations (2.17)–(2.20), with x' = u, -2 ≤ u ≤ -1, and b(x) = x.
The original problem only asks for safety up to T = 1/4. The barrier row with
α = id already demands u(0) ≥ -1/2, independently of any CLF relaxation.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace OCPCounterexample

noncomputable section

def P : OCP ℝ ℝ Unit where
  sys := { integrator with
    inputs := (InputBox.scalar (-2) (-1)).inputs
    closed_inputs := (InputBox.scalar (-2) (-1)).isClosed_inputs }
  box := InputBox.scalar (-2) (-1)
  inputs_eq := rfl
  T := 1 / 4
  T_pos := by norm_num
  initial := 1 / 2
  target := 0
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

def path (t : ℝ) : ℝ := 1 / 2 - t

def signal (_ : ℝ) : ℝ := -1

theorem feasible : P.Feasible path signal := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change (1 / 2 : ℝ) - 0 = 1 / 2
    exact sub_zero _
  · intro t _
    change HasDerivWithinAt path (0 + -1) (Icc 0 P.T) t
    rw [zero_add]
    exact ((hasDerivAt_id' t).const_sub (1 / 2)).hasDerivWithinAt
  · intro t _
    change (-1 : ℝ) ∈ (InputBox.scalar (-2) (-1)).inputs
    norm_num [InputBox.mem_scalar]
  · intro t ht
    have ht' : t ≤ 1 / 4 := ht.2
    change 0 ≤ 1 / 2 - t
    linarith

theorem cost_integrable : P.CostIntegrable signal := by
  change IntervalIntegrable (fun _ ↦ ‖(-1 : ℝ)‖) MeasureTheory.volume 0 P.T
  exact intervalIntegrable_const

/-- The running term is 1/4 and the terminal penalty is (1/4)². -/
theorem cost_exact : P.cost path signal = 5 / 16 := by
  norm_num [OCP.cost, P, path, signal, intervalIntegral.integral_const, Real.norm_eq_abs]

private theorem upper {u : ℝ} (hu : u ∈ P.sys.inputs) : u ≤ -1 := by
  change u ∈ (InputBox.scalar (-2) (-1)).inputs at hu
  rw [InputBox.mem_scalar] at hu
  exact hu.2

/-- With this input box, even the supremum in Definition 2.3 is negative at x = 0.
This example does not assume a valid CBF certificate for the constrained system. -/
theorem not_cbf : ¬ P.sys.IsCBF P.b := by
  rintro ⟨α, h⟩
  have hbound (u : P.sys.inputs) : P.sys.cbfValue P.b α 0 u.val ≤ -1 := by
    change integrator.cbfValue id α 0 u.val ≤ -1
    simpa [cbfValue, lieF, lieG, integrator, h.classK.zero] using upper u.property
  have hs : (0 : EReal) ≤ ((-1 : ℝ) : EReal) :=
    (h.sup_nonneg 0 (show (0 : ℝ) ≤ 0 from le_rfl)).trans
      (iSup_le fun u ↦ EReal.coe_le_coe_iff.mpr (hbound u))
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (EReal.coe_nonneg.mp hs)

/-- The obstruction is at the fixed initial state, so it rules out every
candidate for (2.20), not just the original witness. -/
theorem ocp_not_ocp_cbf : P.IsFeasible ∧ ¬ D.IsFeasible := by
  refine ⟨⟨path, signal, feasible⟩, ?_⟩
  rintro ⟨x, u, δ, h⟩
  have ht : (0 : ℝ) ∈ Icc 0 P.T := ⟨le_rfl, P.T_pos.le⟩
  have hi := upper (h.inputs 0 ht)
  have hb := h.barrier 0 ht
  rw [h.start] at hb
  change 0 ≤ integrator.cbfValue id id (1 / 2) (u 0) at hb
  rw [value] at hb
  linarith

end

end OCPCounterexample
