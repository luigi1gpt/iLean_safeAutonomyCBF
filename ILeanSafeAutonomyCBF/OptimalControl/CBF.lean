module

public import ILeanSafeAutonomyCBF.OptimalControl.Problem
public import ILeanSafeAutonomyCBF.Constraints.BarrierRows
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option linter.style.header false

/-! # The finite-horizon OCP-CBF (Equation (2.20))

Imposing the two inequalities on a trajectory does not assert the global
supremum or infimum conditions of Definitions 2.3 and 2.4. In particular the
chosen barrier may be incompatible with the input bounds.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.OCP

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The form represents the matrix in (x-K)ᵀP(x-K) without choosing a basis. -/
structure CBFData (P : OCP E U ι) where
  α : ℝ → ℝ
  classK : IsClassKFor α P.b
  ε : ℝ
  ε_pos : 0 < ε
  form : E →L[ℝ] E →L[ℝ] ℝ
  pos : ∀ e : E, e ≠ 0 → 0 < form e e

namespace CBFData

variable {P : OCP E U ι} (D : P.CBFData)

/-- Target-centered quadratic candidate in (2.20). -/
def V (z : E) : ℝ := D.form (z - P.target) (z - P.target)

/-- The state target is encoded by the CLF row. The terminal term is gone. -/
def cost (_D : P.CBFData) (u : ℝ → U) (δ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..P.T, P.running ‖u t‖ + P.weight * δ t ^ 2

/-- Integrability of the actual objective integrand in (2.20). -/
def CostIntegrable (_D : P.CBFData) (u : ℝ → U) (δ : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun t ↦ P.running ‖u t‖ + P.weight * δ t ^ 2) volume 0 P.T

/-- Both inequalities hold throughout the interval. The slack is real-valued.
State safety is a conclusion to prove, not a field. -/
structure Feasible (x : ℝ → E) (u : ℝ → U) (δ : ℝ → ℝ) : Prop
    extends P.Admissible x u where
  barrier : ∀ t ∈ Icc 0 P.T, 0 ≤ P.sys.cbfValue P.b D.α (x t) (u t)
  relaxed : ∀ t ∈ Icc 0 P.T, P.sys.clfValue D.V D.ε (x t) (u t) ≤ δ t

/-- Constraint feasibility of (2.20) for fixed data and initial state. -/
def IsFeasible : Prop := ∃ x u δ, D.Feasible x u δ

/-- Attainment of the minimum in (2.20). -/
def IsOptimal (x : ℝ → E) (u : ℝ → U) (δ : ℝ → ℝ) : Prop :=
  D.Feasible x u δ ∧ D.CostIntegrable u δ ∧
    ∀ y v η, D.Feasible y v η → D.CostIntegrable v η → D.cost u δ ≤ D.cost v η

/-- The positive definite form detects the target, including a nonzero target. -/
@[simp]
theorem V_eq_zero_iff {z : E} : D.V z = 0 ↔ z = P.target := by
  constructor
  · intro h
    by_contra hne
    exact (D.pos _ (sub_ne_zero.mpr hne)).ne' h
  · rintro rfl
    simp [V]

/-- The Lie derivatives of this quadratic candidate use a genuine derivative. -/
theorem contDiff_V : ContDiff ℝ 1 D.V := by
  have he : ContDiff ℝ 1 (fun z ↦ z - P.target) := contDiff_id.sub contDiff_const
  exact (D.form.contDiff.comp he).clm_apply he

variable {D} {x : ℝ → E} {u : ℝ → U} {δ : ℝ → ℝ}

/-- Connect the pathwise inequalities to a joint input set at each time. -/
theorem Feasible.mem_barrierInputs (h : D.Feasible x u δ) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    u t ∈ P.sys.barrierInputs P.b D.α D.V D.ε (x t) (δ t) :=
  ControlAffineSystem.mem_barrierInputs_iff.mpr
    ⟨h.inputs t ht, h.barrier t ht, h.relaxed t ht⟩

/-- For fixed state and control paths a free slack absorbs exactly the CLF row.
This does not minimize its penalty or establish integrability. -/
theorem exists_slack_iff :
    (∃ δ, D.Feasible x u δ) ↔
      P.Admissible x u ∧ ∀ t ∈ Icc 0 P.T, 0 ≤ P.sys.cbfValue P.b D.α (x t) (u t) := by
  constructor
  · rintro ⟨δ, h⟩
    exact ⟨h.toAdmissible, h.barrier⟩
  · rintro ⟨h, hb⟩
    exact ⟨fun t ↦ P.sys.clfValue D.V D.ε (x t) (u t), h, hb, fun _ _ ↦ le_rfl⟩

end CBFData

end SafeAutonomyCBF.OCP
