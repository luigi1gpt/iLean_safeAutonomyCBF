module

public import ILeanSafeAutonomyCBF.EventDriven.Envelope
public import ILeanSafeAutonomyCBF.CLF.Basic
public import ILeanSafeAutonomyCBF.Constraints.InputBox
public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# One event decision and the integral in (7.17)

Both representations use the same physical command, input box, and model
state at the event. The linear bounds add no term to the objective.
The integral comparison below fixes the duration and freezes the constraints.
It does not compare paths with decision-dependent event times or later states.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace SafeAutonomyCBF.EventDriven

/-- Data at one event. Certification of the numerical bounds against the
search domain and the use of a suitable coordinate system are separate tasks. -/
structure Program (E U κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  model : ControlAffineSystem E U
  y : E
  target : E
  ε : ℝ
  ε_pos : 0 < ε
  box : InputBox U κ
  inputs_eq : model.inputs = box.inputs
  dir : κ → U
  R : Envelope κ
  ordered : ∀ i, R.lo i ≤ R.hi i
  p : ℝ
  p_pos : 0 < p

namespace Program

variable {E U κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (Q : Program E U κ)

/-- Physical running cost integrated over the horizon of (7.17). -/
def integral (T : ℝ) (u : ℝ → U) (δ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 + Q.p * δ t ^ 2

/-- Integrability domain of (7.17). -/
def CostIntegrable (T : ℝ) (u : ℝ → U) (δ : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2 + Q.p * δ t ^ 2) volume 0 T

variable [Fintype κ]

/-- Decision coordinates and a free CLF slack. The effort uses the norm in U. -/
def point : PointProblem (κ → ℝ) where
  hard := {u | command Q.dir u ∈ Q.box.inputs ∧ 0 ≤ Q.R.row u}
  residual u := Q.model.clfValue (fun z ↦ ‖z - Q.target‖ ^ 2) Q.ε Q.y (command Q.dir u)
  effort u := ‖command Q.dir u‖ ^ 2
  weight := Q.p
  weight_nonneg := Q.p_pos.le

/-- Replace the sign choice by two inequalities per input channel. -/
def lifted : PointProblem ((κ → ℝ) × (κ → ℝ)) where
  hard := {w | command Q.dir w.1 ∈ Q.box.inputs ∧
    Robust.lift (Q.R.f + Q.R.k + Q.R.d) Q.R.lo Q.R.hi w.1 w.2}
  residual w := Q.point.residual w.1
  effort w := Q.point.effort w.1
  weight := Q.p
  weight_nonneg := Q.p_pos.le

/-- The hard row is (7.16). The relaxed row is (7.8) on the model state. -/
theorem feasible_iff (u : κ → ℝ) (δ : ℝ) :
    Q.point.Feasible (u, δ) ↔ command Q.dir u ∈ Q.model.inputs ∧ 0 ≤ Q.R.row u ∧
      Q.model.clfValue (fun z ↦ ‖z - Q.target‖ ^ 2) Q.ε Q.y (command Q.dir u) ≤ δ := by
  rw [Q.inputs_eq, ← and_assoc]
  rfl

/-- The CLF slack does not relax the input or robust constraint. -/
theorem isFeasible_iff :
    Q.point.IsFeasible ↔ ∃ u, command Q.dir u ∈ Q.box.inputs ∧ 0 ≤ Q.R.row u :=
  Q.point.isFeasible_iff

/-- Exact projection of the lifted feasible set onto the original decision. -/
theorem lifted_feasible_iff (u : κ → ℝ) (δ : ℝ) :
    (∃ r, Q.lifted.Feasible ((u, r), δ)) ↔ Q.point.Feasible (u, δ) := by
  constructor
  · rintro ⟨r, ⟨hbox, hr⟩, hclf⟩
    exact ⟨⟨hbox, (Robust.robustRow_nonneg_iff Q.ordered).mpr ⟨r, hr⟩⟩, hclf⟩
  · rintro ⟨⟨hbox, hrow⟩, hclf⟩
    obtain ⟨r, hr⟩ := (Robust.robustRow_nonneg_iff Q.ordered).mp hrow
    exact ⟨r, ⟨hbox, hr⟩, hclf⟩

/-- Every optimal lifted decision projects to an optimum, and every optimum
admits a lift. No existence or uniqueness assumption is needed. -/
theorem lifted_optimal_iff (u : κ → ℝ) (δ : ℝ) :
    (∃ r, Q.lifted.IsOptimal ((u, r), δ)) ↔ Q.point.IsOptimal (u, δ) := by
  constructor
  · rintro ⟨r, hr, hmin⟩
    refine ⟨(Q.lifted_feasible_iff u δ).mp ⟨r, hr⟩, ?_⟩
    rintro ⟨v, d⟩ hv
    obtain ⟨s, hs⟩ := (Q.lifted_feasible_iff v d).mpr hv
    exact hmin ((v, s), d) hs
  · rintro ⟨hu, hmin⟩
    obtain ⟨r, hr⟩ := (Q.lifted_feasible_iff u δ).mpr hu
    refine ⟨r, hr, ?_⟩
    rintro ⟨⟨v, s⟩, d⟩ hs
    exact hmin (v, d) ((Q.lifted_feasible_iff v d).mp ⟨s, hs⟩)

/-- A constant command and constant slack give an integrable cost. -/
theorem integral_const (T : ℝ) (u : κ → ℝ) (δ : ℝ) :
    Q.CostIntegrable T (fun _ ↦ command Q.dir u) (fun _ ↦ δ) ∧
    Q.integral T (fun _ ↦ command Q.dir u) (fun _ ↦ δ) = T * Q.point.cost (u, δ) := by
  refine ⟨intervalIntegrable_const, ?_⟩
  rw [integral, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rfl

/-- Pointwise optimization compares constant decisions over the same positive
duration with the same event constraints. -/
theorem optimal_iff_const_integral {T : ℝ} (hT : 0 < T) (u : κ → ℝ) (δ : ℝ) :
    Q.point.IsOptimal (u, δ) ↔ Q.point.Feasible (u, δ) ∧
      ∀ v d, Q.point.Feasible (v, d) →
        Q.integral T (fun _ ↦ command Q.dir u) (fun _ ↦ δ) ≤
          Q.integral T (fun _ ↦ command Q.dir v) (fun _ ↦ d) := by
  refine and_congr_right fun _ ↦ ?_
  simp only [(Q.integral_const T _ _).2, mul_le_mul_iff_right₀ hT, Prod.forall]

/-- A single constant physical input on [0,T] with a time-dependent slack.
The row uses the initial envelope throughout, but the CLF is evaluated at the
evolving model state. No safety or optimality is hidden in admissibility. -/
structure FeasibleOn (T : ℝ) (F : E → U → E) (x₀ : E) (x y : ℝ → E)
    (u : κ → ℝ) (δ : ℝ → ℝ) : Prop where
  duration : 0 < T
  plant_start : x 0 = x₀
  model_start : y 0 = Q.y
  run : ModelMatching.IsJointRunOn F Q.model (fun _ ↦ command Q.dir u) x y (Set.Icc 0 T)
  robust : 0 ≤ Q.R.row u
  relaxed : ∀ t ∈ Set.Icc 0 T,
    Q.model.clfValue (fun z ↦ ‖z - Q.target‖ ^ 2) Q.ε (y t) (command Q.dir u) ≤ δ t

/-- The minimum in (7.17) restricted to a fixed single hold. Competitors
have the same initial data and duration. Their trajectories may differ. -/
def IsOptimalOn (T : ℝ) (F : E → U → E) (x₀ : E) (x y : ℝ → E)
    (u : κ → ℝ) (δ : ℝ → ℝ) : Prop :=
  Q.FeasibleOn T F x₀ x y u δ ∧ Q.CostIntegrable T (fun _ ↦ command Q.dir u) δ ∧
    ∀ z w v η, Q.FeasibleOn T F x₀ z w v η →
      Q.CostIntegrable T (fun _ ↦ command Q.dir v) η →
      Q.integral T (fun _ ↦ command Q.dir u) δ ≤ Q.integral T (fun _ ↦ command Q.dir v) η

/-- The same auxiliary vector suffices at every time of a fixed hold.
The time-dependent CLF constraint must still be checked along the model. -/
theorem feasibleOn_iff {T : ℝ} {F : E → U → E} {x₀ : E} {x y : ℝ → E}
    {u : κ → ℝ} {δ : ℝ → ℝ} (hT : 0 < T) (hx : x 0 = x₀) (hy : y 0 = Q.y)
    (run : ModelMatching.IsJointRunOn F Q.model (fun _ ↦ command Q.dir u) x y (Set.Icc 0 T)) :
    Q.FeasibleOn T F x₀ x y u δ ↔
      ∃ r, ∀ t ∈ Set.Icc 0 T, ({ Q with y := y t } : Program E U κ).lifted.Feasible
        ((u, r), δ t) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (Robust.robustRow_nonneg_iff Q.ordered).mp h.robust
    refine ⟨r, fun t ht ↦ ⟨⟨?_, hr⟩, h.relaxed t ht⟩⟩
    change command Q.dir u ∈ Q.box.inputs
    rw [← Q.inputs_eq]
    exact run.admissible t ht
  · rintro ⟨r, hr⟩
    exact ⟨hT, hx, hy, run, (Robust.robustRow_nonneg_iff Q.ordered).mpr
      ⟨r, (hr 0 ⟨le_rfl, hT.le⟩).1.2⟩, fun t ht ↦ (hr t ht).2⟩

end Program

end SafeAutonomyCBF.EventDriven
