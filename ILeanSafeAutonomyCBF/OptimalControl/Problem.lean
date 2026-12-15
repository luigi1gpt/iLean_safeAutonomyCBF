module

public import ILeanSafeAutonomyCBF.Constraints.InputBox
public import ILeanSafeAutonomyCBF.Dynamics.ControlAffine
public import ILeanSafeAutonomyCBF.Dynamics.Trajectory
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-! # Fixed-horizon optimal control (Equations (2.17)–(2.19))

Use Euclidean spaces and the standard coordinate box for the book's two-norm model.
Feasibility concerns constraints. Minimization ranges over feasible trajectories
with integrable running cost, since the Lean integral is a total function.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF

/-- The initial state is fixed. Both formulations below use the same box and dynamics. -/
structure OCP (E U ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  sys : ControlAffineSystem E U
  box : InputBox U ι
  inputs_eq : sys.inputs = box.inputs
  T : ℝ
  T_pos : 0 < T
  initial : E
  target : E
  running : ℝ → ℝ
  increasing : StrictMonoOn running (Ici 0)
  weight : ℝ
  weight_nonneg : 0 ≤ weight
  b : E → ℝ
  smooth : ContDiff ℝ 1 b

namespace OCP

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : OCP E U ι)

/-- Equation (2.17). Reaching the target exactly is not an endpoint constraint. -/
def cost (x : ℝ → E) (u : ℝ → U) : ℝ :=
  (∫ t in (0 : ℝ)..P.T, P.running ‖u t‖) + P.weight * ‖x P.T - P.target‖ ^ 2

/-- Domain of the running-cost integral in (2.17). -/
def CostIntegrable (u : ℝ → U) : Prop :=
  IntervalIntegrable (fun t ↦ P.running ‖u t‖) volume 0 P.T

/-- Common requirements for (2.17)–(2.20), using classical interval solutions. -/
structure Admissible (x : ℝ → E) (u : ℝ → U) : Prop where
  start : x 0 = P.initial
  solution : IsSolutionOn (P.sys.closedLoop fun p ↦ u p.1) x (Icc 0 P.T)
  inputs : ∀ t ∈ Icc 0 P.T, u t ∈ P.sys.inputs

/-- The additional state requirement (2.18) includes both endpoints. -/
structure Feasible (x : ℝ → E) (u : ℝ → U) : Prop extends P.Admissible x u where
  safe : ∀ t ∈ Icc 0 P.T, 0 ≤ P.b (x t)

/-- Existence of at least one feasible trajectory and control. -/
def IsFeasible : Prop := ∃ x u, P.Feasible x u

/-- Attainment of the minimum of (2.17) on its integrable feasible domain. -/
def IsOptimal (x : ℝ → E) (u : ℝ → U) : Prop :=
  P.Feasible x u ∧ P.CostIntegrable u ∧
    ∀ y v, P.Feasible y v → P.CostIntegrable v → P.cost x u ≤ P.cost y v

variable {P} {x : ℝ → E} {u : ℝ → U}

/-- Equation (2.19) for every coordinate of the actual input. -/
theorem Admissible.bounds (h : P.Admissible x u) {t : ℝ} (ht : t ∈ Icc 0 P.T) (i : ι) :
    P.box.lower i ≤ P.box.coord i (u t) ∧ P.box.coord i (u t) ≤ P.box.upper i := by
  have hin := h.inputs t ht
  rw [P.inputs_eq] at hin
  exact hin i

/-- Initial safety is necessary even when the terminal penalty vanishes. -/
theorem IsFeasible.initial_safe (h : P.IsFeasible) : 0 ≤ P.b P.initial := by
  obtain ⟨x, u, hx⟩ := h
  rw [← hx.start]
  exact hx.safe 0 (left_mem_Icc.mpr P.T_pos.le)

end OCP

end SafeAutonomyCBF
