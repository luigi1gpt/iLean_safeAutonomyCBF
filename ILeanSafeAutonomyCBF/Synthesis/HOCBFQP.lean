module

public import ILeanSafeAutonomyCBF.HOCBF.Integral
public import ILeanSafeAutonomyCBF.Constraints.BarrierRows
public import ILeanSafeAutonomyCBF.Constraints.InputGeometry
public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram

set_option linter.style.header false

/-!
# Pointwise HOCBF and iHOCBF optimization (§3.5)

Fix the current time and state. The hard rows share one decision, and the
soft row alone may use the scalar slack. The effort is a parameter: after
augmentation the integrated force is a state, not the new decision ν.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace BarrierQP

/-- One fixed input domain, a family of hard rows, and one relaxable row.
Use a zero soft row for a problem without a tracking requirement. -/
def problem (D : Set U) (rows : κ → AffineConstraint U) (soft : AffineConstraint U)
    (effort : U → ℝ) (w : ℝ) (hw : 0 ≤ w) : PointProblem U where
  hard := jointInputs D fun i ↦ (rows i).inputs
  residual := fun u ↦ soft.linear u - soft.bound
  effort := effort
  weight := w
  weight_nonneg := hw

variable {D : Set U} {rows : κ → AffineConstraint U} {soft : AffineConstraint U}
  {effort : U → ℝ} {w : ℝ} {hw : 0 ≤ w} {z : U × ℝ}

/-- The same input must pass all rows. -/
theorem feasible_iff :
    (problem D rows soft effort w hw).Feasible z ↔
      z.1 ∈ D ∧ (∀ i, z.1 ∈ (rows i).inputs) ∧ soft.linear z.1 - soft.bound ≤ z.2 := by
  rw [PointProblem.Feasible, problem]
  exact (and_congr_left' mem_jointInputs).trans and_assoc

/-- Free slack never repairs a conflict between hard constraints. -/
theorem isFeasible_iff :
    (problem D rows soft effort w hw).IsFeasible ↔
      IsJointlyFeasible D (fun i ↦ (rows i).inputs) :=
  PointProblem.isFeasible_iff _

end BarrierQP

namespace ControlAffineSystem

/-- The full last derivative in upper-bound convention. -/
def hocbfRow (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E) : AffineConstraint U :=
  ⟨-S.timeLieG (S.hocbfPsi b α (m - 1)) p, S.hocbfPsi b α m p⟩

/-- Additional hard rows may encode other barriers or actuator limits. -/
def hocbfQP (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E) (extra : κ → AffineConstraint U) (soft : AffineConstraint U)
    (effort : U → ℝ) (w : ℝ) (hw : 0 ≤ w) : PointProblem U :=
  BarrierQP.problem S.inputs (fun i : Option κ ↦ i.elim (S.hocbfRow b α m p) extra)
    soft effort w hw

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {p : ℝ × E} {extra : κ → AffineConstraint U} {soft : AffineConstraint U}
  {effort : U → ℝ} {w : ℝ} {hw : 0 ≤ w} {z : U × ℝ} {u : U}

/-- This row tests the numerical inequality only. Admissibility is separate. -/
@[simp] theorem mem_hocbfRow_iff :
    u ∈ (S.hocbfRow b α m p).inputs ↔ 0 ≤ S.hocbfValue b α m p u := by
  change -S.timeLieG (S.hocbfPsi b α (m - 1)) p u ≤ S.hocbfPsi b α m p ↔ _
  rw [neg_le_iff_add_nonneg]
  rfl

/-- Passing this row to either constructor relaxes the CLF by δ exactly once. -/
@[simp] theorem relaxedCLFRow_residual {V : E → ℝ} {ε : ℝ} {x : E} :
    (S.relaxedCLFRow V ε x 0).linear u - (S.relaxedCLFRow V ε x 0).bound =
      S.clfValue V ε x u := by
  change S.lieG V x u - (0 - (S.lieF V x + ε * V x)) =
    S.lieF V x + S.lieG V x u + ε * V x
  rw [zero_sub, sub_neg_eq_add, add_comm, add_right_comm]

/-- HOCBF, additional hard constraints and a soft row with shared input. -/
theorem hocbfQP_feasible_iff :
    (S.hocbfQP b α m p extra soft effort w hw).Feasible z ↔
      z.1 ∈ S.hocbfInputs b α m p ∧ (∀ i, z.1 ∈ (extra i).inputs) ∧
      soft.linear z.1 - soft.bound ≤ z.2 := by
  rw [hocbfQP, BarrierQP.feasible_iff]
  constructor
  · rintro ⟨hu, h, hδ⟩
    exact ⟨⟨hu, mem_hocbfRow_iff.mp (h none)⟩, fun i ↦ h (some i), hδ⟩
  · rintro ⟨⟨hu, hb⟩, he, hδ⟩
    refine ⟨hu, ?_, hδ⟩
    rintro (_ | i)
    · exact mem_hocbfRow_iff.mpr hb
    · exact he i

/-- Feasibility of the point problem reduces to one common hard witness. -/
theorem hocbfQP_isFeasible_iff :
    (S.hocbfQP b α m p extra soft effort w hw).IsFeasible ↔
      ∃ u ∈ S.hocbfInputs b α m p, ∀ i, u ∈ (extra i).inputs := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hu, he, _⟩ := hocbfQP_feasible_iff.mp hd
    exact ⟨_, hu, he⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨(v, soft.linear v - soft.bound), hocbfQP_feasible_iff.mpr ⟨hv, he, le_rfl⟩⟩

end ControlAffineSystem

namespace IntegralExtension

variable {Z N V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ControlAffineSystem E U}

/-- Pull each auxiliary inequality (3.18) back to the ν component. -/
def auxiliaryRow (W : IntegralExtension S Z N V ι) (p : ℝ × E × Z)
    (js : ι × Bool) : AffineConstraint (N × V) :=
  let row := W.aux.hocbfRow (W.bounds.margin js.1 js.2) (W.bounds.gain js.1 js.2)
    (W.bounds.order js.1) (p.1, p.2.2)
  ⟨row.linear.comp (ContinuousLinearMap.snd ℝ N V), row.bound⟩

/-- The augmented decision is ((n,ν),δ). Both sides of every auxiliary
bound are hard rows, regardless of the size of the slack penalty. -/
def ihocbfQP (W : IntegralExtension S Z N V ι) (b : E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E × Z) (extra : κ → AffineConstraint (N × V))
    (soft : AffineConstraint (N × V)) (effort : N × V → ℝ) (w : ℝ) (hw : 0 ≤ w) :
    PointProblem (N × V) :=
  W.system.hocbfQP (integralOutput b) α m p (Sum.elim (W.auxiliaryRow p) extra)
    soft effort w hw

variable {W : IntegralExtension S Z N V ι} {b : E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {p : ℝ × E × Z} {extra : κ → AffineConstraint (N × V)}
  {soft : AffineConstraint (N × V)} {effort : N × V → ℝ} {w : ℝ} {hw : 0 ≤ w}
  {z : (N × V) × ℝ} {u : N × V} {j : ι} {s : Bool}

/-- A lifted auxiliary row depends only on the auxiliary control. -/
@[simp] theorem mem_auxiliaryRow_iff :
    u ∈ (W.auxiliaryRow p (j, s)).inputs ↔
      0 ≤ W.aux.hocbfValue (W.bounds.margin j s) (W.bounds.gain j s)
        (W.bounds.order j) (p.1, p.2.2) u.2 :=
  ControlAffineSystem.mem_hocbfRow_iff

/-- Exact decision test including the state-dependent actuator rows. -/
theorem ihocbfQP_feasible_iff :
    (W.ihocbfQP b α m p extra soft effort w hw).Feasible z ↔
      z.1 ∈ W.inputs b α m p ∧ (∀ i, z.1 ∈ (extra i).inputs) ∧
      soft.linear z.1 - soft.bound ≤ z.2 := by
  rw [ihocbfQP, ControlAffineSystem.hocbfQP_feasible_iff]
  constructor
  · rintro ⟨⟨⟨hn, hv⟩, hb⟩, h, hδ⟩
    refine ⟨⟨⟨hn, hv, ?_⟩, hb⟩, fun i ↦ h (.inr i), hδ⟩
    intro j s
    exact (mem_auxiliaryRow_iff (W := W) (p := p) (u := z.1) (j := j) (s := s)).mp
      (h (.inl (j, s)))
  · rintro ⟨⟨⟨hn, hv, ha⟩, hb⟩, he, hδ⟩
    refine ⟨⟨⟨hn, hv⟩, hb⟩, ?_, hδ⟩
    rintro (⟨j, s⟩ | i)
    · exact (mem_auxiliaryRow_iff (W := W) (p := p) (u := z.1) (j := j) (s := s)).mpr
        (ha j s)
    · exact he i

/-- A single pair (n,ν) must satisfy (3.16), (3.18) and every extra row. -/
theorem ihocbfQP_isFeasible_iff :
    (W.ihocbfQP b α m p extra soft effort w hw).IsFeasible ↔
      ∃ u ∈ W.inputs b α m p, ∀ i, u ∈ (extra i).inputs := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨hu, he, _⟩ := ihocbfQP_feasible_iff.mp hd
    exact ⟨_, hu, he⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨(v, soft.linear v - soft.bound), ihocbfQP_feasible_iff.mpr ⟨hv, he, le_rfl⟩⟩

/-- At an admissible auxiliary state the recovered input is allowed by
the original actuator. The integrated state is not the new control ν. -/
theorem ihocbfQP_admissible
    (hz : (W.ihocbfQP b α m p extra soft effort w hw).Feasible z)
    (hbox : p.2.2 ∈ W.bounds.box) : W.R z.1.1 + W.J p.2.2 ∈ S.inputs :=
  W.admissible _ (ihocbfQP_feasible_iff.mp hz).1.1.1 _ hbox

end IntegralExtension

end SafeAutonomyCBF
