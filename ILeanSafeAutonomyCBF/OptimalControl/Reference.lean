module

public import ILeanSafeAutonomyCBF.OptimalControl.Problem

set_option linter.style.header false

/-! # Free terminal time and reference planning (Section 8.1)

The decision includes its own terminal time. We consider positive durations and
classical trajectories on closed intervals. Hard safety, state bounds and target
attainment are distinct requirements. Integrability is checked before comparing
costs. Scale validity is separate so a zero denominator cannot certify (8.6).
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF

/-- A candidate process. Values outside the candidate's time interval are immaterial. -/
structure Plan (E U : Type*) where
  T : ℝ
  x : ℝ → E
  u : ℝ → U

/-- Data common to all choices of terminal time. The state domain X is also the
domain of the supremum in (8.5). Box constraints may further restrict the path. -/
structure FreeOCP (E U ι κ σ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  sys : ControlAffineSystem E U
  box : InputBox U ι
  inputs_eq : sys.inputs = box.inputs
  states : InputBox E κ
  X : Set E
  t₀ : ℝ
  initial : E
  target : E
  b : σ → E → ℝ
  smooth : ∀ j, ContDiff ℝ 1 (b j)
  C : E → U → ℝ → ℝ
  nonneg : ∀ x u t, 0 ≤ C x u t

namespace FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)

/-- Constraints common to the hard terminal model and the terminal penalty model. -/
structure Admissible (p : Plan E U) : Prop where
  time : P.t₀ < p.T
  start : p.x P.t₀ = P.initial
  solution : IsSolutionOn (P.sys.closedLoop fun q ↦ p.u q.1) p.x (Icc P.t₀ p.T)
  inputs : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.sys.inputs
  domain : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X
  state : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.states.inputs
  safe : ∀ j, ∀ t ∈ Icc P.t₀ p.T, 0 ≤ P.b j (p.x t)

/-- The hard equality (8.2) is in addition to (8.3), (8.4) and (2.19). -/
structure Feasible (p : Plan E U) : Prop extends P.Admissible p where
  terminal : p.x p.T = P.target

def IsFeasible : Prop := ∃ p, P.Feasible p

def CostIntegrable (p : Plan E U) : Prop :=
  IntervalIntegrable (fun t ↦ P.C (p.x t) (p.u t) t) volume P.t₀ p.T

def Valid (p : Plan E U) : Prop := P.Feasible p ∧ P.CostIntegrable p

def effort (p : Plan E U) : ℝ := ∫ t in P.t₀..p.T, P.C (p.x t) (p.u t) t

/-- Equation (8.1), with the constant part integrated out. -/
def cost (β : ℝ) (p : Plan E U) : ℝ := β * (p.T - P.t₀) + P.effort p

/-- Alternative after (8.2). Compare on admissible paths without a hard target. -/
def softCost (β w : ℝ) (p : Plan E U) : ℝ :=
  P.cost β p + w * ‖p.x p.T - P.target‖ ^ 2

def SoftOptimal (β w : ℝ) (p : Plan E U) : Prop :=
  P.Admissible p ∧ P.CostIntegrable p ∧
    ∀ q, P.Admissible q → P.CostIntegrable q → P.softCost β w p ≤ P.softCost β w q

/-- Comparison across the entire free-time domain. -/
def Minimizes (J : Plan E U → ℝ) (p : Plan E U) : Prop :=
  P.Valid p ∧ ∀ q, P.Valid q → J p ≤ J q

def IsOptimal (β : ℝ) (p : Plan E U) : Prop := P.Minimizes (P.cost β) p

def HasOptimum (β : ℝ) : Prop := ∃ p, P.IsOptimal β p

/-- An abstract necessary test can be used for elimination only after this implication
has been proved. No principle of optimal control is postulated here. -/
def Necessary (β : ℝ) (test : Plan E U → Prop) : Prop :=
  ∀ p, P.IsOptimal β p → test p

/-- The supremum in (8.5) ranges over independent states, inputs and times. -/
def values (T : ℝ) : Set ℝ :=
  {z | ∃ x ∈ P.X, ∃ u ∈ P.sys.inputs, ∃ t ∈ Icc P.t₀ T, P.C x u t = z}

/-- A positive finite least upper bound is required at every compared horizon. -/
def IsScale (M : ℝ → ℝ) : Prop :=
  ∀ p, P.Valid p → 0 < M p.T ∧ IsLUB (P.values p.T) (M p.T)

/-- Equation (8.5), interpreted for 0 ≤ α < 1 and m > 0. -/
def timeWeight (α m : ℝ) : ℝ := α * m / (1 - α)

/-- The original cost with the weight recomputed for each horizon. -/
def reweighted (α : ℝ) (M : ℝ → ℝ) (p : Plan E U) : ℝ :=
  P.cost (timeWeight α (M p.T)) p

/-- Equation (8.6) in separated form. A common engineering scale is also allowed. -/
def normalized (α : ℝ) (M : ℝ → ℝ) (p : Plan E U) : ℝ :=
  α * (p.T - P.t₀) + (1 - α) * P.effort p / M p.T

end FreeOCP
end SafeAutonomyCBF
