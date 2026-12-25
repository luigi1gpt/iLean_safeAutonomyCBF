module

public import ILeanSafeAutonomyCBF.Adaptive.Objective
public import ILeanSafeAutonomyCBF.Adaptive.Relaxation
public import ILeanSafeAutonomyCBF.Adaptive.RelaxationInput
public import ILeanSafeAutonomyCBF.CLF.Basic

set_option linter.style.header false

/-! # Section 6.3.1: a single decision for both barrier rows and the soft CLF

The scalar auxiliary input is physical, not a slack. Only δ can be freely
increased. The same data define the integrable horizon problem and each
frozen optimization. Quadraticity is a separate question.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.RACBF

variable {E Z U ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Parameters in (6.31)–(6.33). Instantiate error with the desired tracking
error. Strict increase of C is stated where it is used. -/
structure Design (E Z U ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (D : Data E Z) where
  plant : ControlAffineSystem E U
  aux : ControlAffineSystem Z ℝ
  bounds : PACBF.TimedBox U ι
  error : Z → ℝ
  rate : ℝ
  rate_pos : 0 < rate
  C : ℝ → ℝ
  weight : ℝ
  weight_pos : 0 < weight

namespace Design

variable {D : Data E Z} (B : Design E Z U ι D)

/-- Frozen form of (6.33) with both hard constraints, (6.17), and (6.32). -/
def point (t : ℝ) (y : E × Z) : PointProblem (U × ℝ) where
  hard := {w ∈ inputs B.plant B.aux D t y | w.1 ∈ (B.bounds.atTime t).inputs}
  residual := fun w ↦ B.aux.clfValue (fun z ↦ B.error z ^ 2) B.rate y.2 w.2
  effort := fun w ↦ B.C ‖w.1‖ + B.weight * w.2 ^ 2
  weight := B.weight
  weight_nonneg := B.weight_pos.le

/-- A fixed initial state, a classical solution of the joint plant and
actual decisions at every instant, including both endpoints. -/
structure FeasibleOn (x : E × Z) (T : ℝ) (y : ℝ → E × Z) (w : ℝ → (U × ℝ) × ℝ) : Prop where
  initial : y 0 = x
  trajectory : IsSolutionOn ((joint B.plant B.aux).closedLoop (fun p ↦ (w p.1).1)) y (Icc 0 T)
  rows : ∀ t ∈ Icc 0 T, (B.point t (y t)).Feasible (w t)

/-- Competitors with a genuine running integral. -/
def Admissible (x : E × Z) (T : ℝ) (y : ℝ → E × Z) (w : ℝ → (U × ℝ) × ℝ) : Prop :=
  B.FeasibleOn x T y w ∧
    IntervalIntegrable (fun t ↦ (B.point t (y t)).cost (w t)) volume 0 T

/-- Equation (6.33) uses the same positive Pᵣ twice. -/
def cost (T : ℝ) (w : ℝ → (U × ℝ) × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, B.C ‖(w t).1.1‖ + B.weight * (w t).1.2 ^ 2 + B.weight * (w t).2 ^ 2

/-- Minimization over complete processes, not a sequence of pointwise minima. -/
def IsOptimal (x : E × Z) (T : ℝ) (y : ℝ → E × Z) (w : ℝ → (U × ℝ) × ℝ) : Prop :=
  0 < T ∧ B.Admissible x T y w ∧
    ∀ z v, B.Admissible x T z v → B.cost T w ≤ B.cost T v

variable (t : ℝ) (y : E × Z)

/-- The unbounded slack eliminates only the tracking row. -/
theorem feasible_iff :
    (B.point t y).IsFeasible ↔
      ∃ w ∈ inputs B.plant B.aux D t y, w.1 ∈ (B.bounds.atTime t).inputs := by
  rw [PointProblem.isFeasible_iff]
  rfl

/-- Remark 6.5 at fixed time and state. Retargeting the CLF may still
change the selected optimizer and the next state. -/
theorem retarget_iff (e : Z → ℝ) :
    (({ B with error := e } : Design E Z U ι D).point t y).IsFeasible ↔
      (B.point t y).IsFeasible := by
  simp only [feasible_iff]

/-- Exact projection onto a proposed physical command, including the box. -/
theorem command_iff {a : ℝ} (h : IsRACBFWith B.plant B.aux D a) (ht : a ≤ t)
    (hf : B.aux.inputs = univ) (u : U) :
    (∃ ν δ, (B.point t y).Feasible ((u, ν), δ)) ↔
      u ∈ B.plant.inputs ∩ (B.bounds.atTime t).inputs ∧
        0 ≤ combined B.plant B.aux D t y u := by
  simp_rw [PointProblem.exists_slack_iff]
  change (∃ ν, (u, ν) ∈ inputs B.plant B.aux D t y ∧ u ∈ (B.bounds.atTime t).inputs) ↔ _
  rw [exists_and_right, h.exists_aux_iff ht hf, mem_inter_iff, and_right_comm]

/-- Under free auxiliary actuation it suffices to test the physical domain
and the sum H of the terminal rows. No supremum attainment is assumed. -/
theorem projected_iff {a : ℝ} (h : IsRACBFWith B.plant B.aux D a) (ht : a ≤ t)
    (hf : B.aux.inputs = univ) :
    (B.point t y).IsFeasible ↔
      ∃ u ∈ B.plant.inputs ∩ (B.bounds.atTime t).inputs, 0 ≤ combined B.plant B.aux D t y u := by
  simp_rw [← B.command_iff t y h ht hf]
  exact ⟨fun ⟨⟨⟨u, ν⟩, δ⟩, hz⟩ ↦ ⟨u, ν, δ, hz⟩,
    fun ⟨u, ν, δ, hz⟩ ↦ ⟨((u, ν), δ), hz⟩⟩

/-- Auxiliary and physical safety along a feasible process, independently
of the objective and without assuming existence of an optimizer. -/
theorem FeasibleOn.safe_on {B : Design E Z U ι D} {T : ℝ} {x : E × Z}
    {z : ℝ → E × Z} {w : ℝ → (U × ℝ) × ℝ} (p : B.FeasibleOn x T z w)
    (h : IsRACBFWith B.plant B.aux D 0) (hs : Signs D) (hx : x ∈ safe B.plant B.aux D 0) :
    ∀ s ∈ Icc 0 T, 0 ≤ D.r (z s).2 ∧ D.r (z s).2 ≤ D.b (z s).1 ∧ 0 ≤ D.b (z s).1 :=
  (h.project_on hs p.trajectory (p.initial.symm ▸ hx) (fun s hst ↦ (p.rows s hst).1.1)).2

end Design

end SafeAutonomyCBF.RACBF
