module

public import ILeanSafeAutonomyCBF.Feasibility.Candidate
public import ILeanSafeAutonomyCBF.Feasibility.Recursive
public import ILeanSafeAutonomyCBF.Synthesis.CBFQP
public import ILeanSafeAutonomyCBF.CBF.ForwardInvariance
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # From feasibility rows to point problems, successors and (4.17)

The extra row is (4.15) for direct dependence or the CBF row of the
state-only candidate for (4.16). Both operate on the same input as (4.7).
The finite-horizon problem retains the relaxed CLF and classical dynamics.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace ControlAffineSystem

/-- The direct residual inequality (4.15) as a single affine row. -/
def residualRow (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (lo : U) (αf : ℝ → ℝ) (x : E) : AffineConstraint U :=
  let B := S.feasibilityBarrier b α lo
  ⟨S.lieG b x - S.lieG B x, (S.lieF B x + αf (B x)) - (S.lieF b x + α (b x))⟩

/-- The direction of the subtraction is fixed by (4.14). -/
theorem mem_residualRow_iff {S : ControlAffineSystem E U} {b : E → ℝ}
    {α αf : ℝ → ℝ} {lo u : U} {x : E} :
    u ∈ (S.residualRow b α lo αf x).inputs ↔
      0 ≤ S.feasibilityResidual b α lo αf x u := by
  simp only [residualRow, AffineConstraint.inputs, mem_ofPred_eq, sub_apply,
    feasibilityResidual, cbfValue]
  constructor <;> intro h <;> linarith

end ControlAffineSystem

open ControlAffineSystem

namespace OCP.CBFData

variable {P : OCP E U ι} (D : P.CBFData) (R : E → AffineConstraint U)

/-- Pointwise problem with the additional affine constraint. -/
def pointwiseWithRow (x : E) : PointProblem U :=
  { D.pointwise x with hard := P.sys.safeInputs P.b D.α x ∩ (R x).inputs
                       effort := fun u ↦ ‖u‖ ^ 2 }

/-- Joint feasibility, with a free CLF slack as in (2.21). -/
theorem pointwiseWithRow_isFeasible_iff (x : E) :
    (D.pointwiseWithRow R x).IsFeasible ↔
      (P.sys.safeInputs P.b D.α x ∩ (R x).inputs).Nonempty :=
  (D.pointwiseWithRow R x).isFeasible_iff

/-- The trajectory constraints of (4.17). -/
def FeasibleWithRow (y : ℝ → E) (u : ℝ → U) (δ : ℝ → ℝ) : Prop :=
  D.Feasible y u δ ∧ ∀ t ∈ Icc 0 P.T, u t ∈ (R (y t)).inputs

/-- Attainment for (4.17), specializing (2.20) to quadratic effort.
Integrability is required of the minimizer and every competitor. -/
def IsOptimalWithRow (y : ℝ → E) (u : ℝ → U) (δ : ℝ → ℝ) : Prop :=
  (∀ v : U, P.running ‖v‖ = ‖v‖ ^ 2) ∧
  D.FeasibleWithRow R y u δ ∧ D.CostIntegrable u δ ∧
    ∀ z v η, D.FeasibleWithRow R z v η → D.CostIntegrable v η → D.cost u δ ≤ D.cost v η

/-- Free slack removal on a given path still leaves both hard rows. -/
theorem exists_slack_withRow_iff {y : ℝ → E} {u : ℝ → U} :
    (∃ δ, D.FeasibleWithRow R y u δ) ↔ P.Admissible y u ∧
      ∀ t ∈ Icc 0 P.T, u t ∈ P.sys.safeInputs P.b D.α (y t) ∩ (R (y t)).inputs := by
  constructor
  · rintro ⟨δ, hd, hr⟩
    exact ⟨hd.toAdmissible, fun t ht ↦ ⟨⟨hd.inputs t ht, hd.barrier t ht⟩, hr t ht⟩⟩
  · rintro ⟨ha, hr⟩
    obtain ⟨δ, hd⟩ := (exists_slack_iff (D := D)).mpr ⟨ha, fun t ht ↦ (hr t ht).1.2⟩
    exact ⟨δ, hd, fun t ht ↦ (hr t ht).2⟩

variable {D} {R} {lo : U} {αf αu : ℝ → ℝ} {X : Set E} {ψ : E → ℝ} {γ : ℝ}

/-- Definition 4.1 at the actual QPs. Each allowed step must be realized
by a certified hold. The progress hypothesis precludes an empty relation. -/
theorem isFeasibilityConstraintOn_of_holds
    (hc : P.sys.IsFeasibilityCorner P.b X lo)
    (hs : ContDiff ℝ 1 (P.sys.feasibilityBarrier P.b D.α lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) {step : E → E → Prop}
    (hlive : ∀ x ∈ X, (D.pointwise x).IsFeasible → ∃ z, step x z)
    (hhold : ∀ x ∈ X, (D.pointwise x).IsFeasible → ∀ z, step x z →
      P.sys.HasCertifiedHold (P.sys.feasibilityBarrier P.b D.α lo) αf X x z) :
    IsFeasibilityConstraintOn X (fun x ↦ (D.pointwise x).IsFeasible) step
      (P.sys.feasibilityBarrier P.b D.α lo) := by
  apply isFeasibilityConstraintOn_of_preserved
  · exact fun x hx hb ↦ (D.pointwise_isFeasible_iff x).mpr ((hc.feasible_iff hx).mpr hb)
  · exact fun x hx hf _ ↦ hlive x hx hf
  · exact fun x hx hf hb z hz ↦ (hhold x hx hf z hz).endpoint hs hn hb

/-- Theorem 4.2 for the augmented point problem along an actual solution.
On the feasible portion of X, the two rows must have a common input in U. -/
theorem pointwiseWithRow_on_of_feasibilityBarrier {k : ℝ × E → U} {y : ℝ → E}
    (hc : P.sys.IsFeasibilityCorner P.b X lo)
    (hy : IsSolutionOn (P.sys.closedLoop k) y (Icc 0 P.T))
    (hX : ∀ t ∈ Icc 0 P.T, y t ∈ X) (hi : (D.pointwise (y 0)).IsFeasible)
    (hs : ContDiff ℝ 1 (P.sys.feasibilityBarrier P.b D.α lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hrow : ∀ t ∈ Icc 0 P.T,
      0 ≤ P.sys.cbfValue (P.sys.feasibilityBarrier P.b D.α lo) αf (y t) (k (t, y t)))
    (hj : ∀ x ∈ X, (P.sys.safeInputs P.b D.α x).Nonempty →
      (P.sys.safeInputs P.b D.α x ∩ (R x).inputs).Nonempty) :
    ∀ t ∈ Icc 0 P.T, (D.pointwiseWithRow R (y t)).IsFeasible := by
  have h := safeInputs_nonempty_on_of_feasibilityBarrier hc hy hX
    ((D.pointwise_isFeasible_iff _).mp hi) hs hn hrow
  exact fun t ht ↦ (D.pointwiseWithRow_isFeasible_iff _ _).mpr (hj _ (hX t ht) (h t ht))

/-- Theorem 4.2 at the trajectory level. Supply a genuine feasibility CBF,
a complete closed loop and a common feedback, rather than a family of
pointwise witnesses. Invariance produces a solution of (2.20). -/
theorem isFeasible_of_common_feedback {B : E → ℝ} {k : ℝ × E → U}
    (hb : P.sys.IsCBFWith B αf) (hi : 0 ≤ B P.initial) (hk : LocallyLipschitz k)
    (hcomp : IsForwardComplete (P.sys.closedLoop k))
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet B,
      k (t, z) ∈ P.sys.safeInputs P.b D.α z ∩ P.sys.safeInputs B αf z) :
    D.IsFeasible := by
  have inv := hb.forwardInvariant hk (fun t ht x hx ↦ (hsel t ht x hx).2)
  obtain ⟨y, hy, he, hB⟩ := inv.exists_safe_solution hcomp (z := P.initial) hi
  let u := fun t ↦ k (t, y t)
  have hr (t : ℝ) (ht : t ∈ Icc 0 P.T) := (hsel t ht.1 _ (hB t ht.1)).1
  refine ⟨y, u, (exists_slack_iff (D := D)).mpr ⟨⟨he, ?_, fun t ht ↦ (hr t ht).1⟩,
    fun t ht ↦ (hr t ht).2⟩⟩
  exact fun t ht ↦ (hy t ht.1).mono Icc_subset_Ici_self

/-- Constructive Theorem 4.3 for (4.17), hence also for (2.20). No
assumption that the original row already holds along the chosen path. -/
theorem exists_slack_of_candidate {y : ℝ → E}
    (h : P.sys.CandidateConditions P.b D.α lo αf X ψ γ)
    (hc : P.sys.IsFeasibilityCorner P.b X lo)
    (he : y 0 = P.initial)
    (hy : IsSolutionOn (P.sys.closedLoop fun _ ↦ lo) y (Icc 0 P.T))
    (hX : ∀ t ∈ Icc 0 P.T, y t ∈ X)
    (hi : 0 ≤ P.sys.feasibilityBarrier P.b D.α lo P.initial) (hp : 0 ≤ ψ P.initial)
    (hs : ∀ x ∈ X, DifferentiableAt ℝ (P.sys.feasibilityBarrier P.b D.α lo) x)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ClassKOn αu (Ici 0)) :
    ∃ δ, D.FeasibleWithRow (P.sys.cbfRow ψ αu) y (fun _ ↦ lo) δ := by
  rw [D.exists_slack_withRow_iff]
  refine ⟨⟨he, hy, fun _ _ ↦ hc.1⟩, fun t ht ↦ ?_⟩
  rw [← he] at hi hp
  have hr := (h.corner_solution hc hy hX hi hp hs hn hu t ht).2.1
  exact ⟨hr.1, mem_cbfRow_iff.mpr hr.2.2⟩

end OCP.CBFData

namespace ControlAffineSystem

/-- On a nontrivial solution interval, the direct row (4.15) compares
the two actual derivative margins in (4.14), also at the endpoints.
This does not replace the separate state-candidate row (4.16). -/
theorem IsClassicalCandidateOn.mem_residualRow_iff
    {S : ControlAffineSystem E U} {b : E → ℝ} {α αf : ℝ → ℝ} {lo : U}
    {X : Set E} {φ : E → U → ℝ} {a c t : ℝ} {k : ℝ × E → U} {y : ℝ → E}
    (h : S.IsClassicalCandidateOn b α lo αf X φ)
    (hy : IsSolutionOn (S.closedLoop k) y (Icc a c))
    (hx : y t ∈ X) (hac : a < c) (ht : t ∈ Icc a c) :
    k (t, y t) ∈ (S.residualRow b α lo αf (y t)).inputs ↔
      derivWithin (b ∘ y) (Icc a c) t + α (b (y t)) ≤
      derivWithin (S.feasibilityBarrier b α lo ∘ y) (Icc a c) t +
        αf (S.feasibilityBarrier b α lo (y t)) := by
  obtain ⟨hb, hf⟩ := h.along hy hx ht
  have hu := uniqueDiffOn_Icc hac t ht
  rw [ControlAffineSystem.mem_residualRow_iff, hb.derivWithin hu, hf.derivWithin hu,
    h.algebraic.1 _ hx]
  simp only [sub_add_cancel, le_add_iff_nonneg_right]

end ControlAffineSystem

namespace OCP.CBFData

variable {P : OCP E U ι} (D : P.CBFData) (R : E → AffineConstraint U)

/-- Feasibility of (4.17) for the prescribed initial state and horizon.
All hard constraints use the very same trajectory and control. -/
def IsFeasibleWithRow : Prop := ∃ y u δ, D.FeasibleWithRow R y u δ

/-- Forgetting the extra row keeps the solution, input and slack of (2.20). -/
theorem IsFeasibleWithRow.isFeasible {D : P.CBFData} {R : E → AffineConstraint U}
    (h : D.IsFeasibleWithRow R) : D.IsFeasible := by
  obtain ⟨y, u, δ, hd, _⟩ := h
  exact ⟨y, u, δ, hd⟩

/-- A joint input must be realized by a solution from the prescribed state.
No regularity of the selector is implicit: an open-loop signal is allowed.
Only its values along this solution enter either constraint. -/
theorem isFeasibleWithRow_iff_realized :
    D.IsFeasibleWithRow R ↔ ∃ (k : ℝ × E → U) (y : ℝ → E), y 0 = P.initial ∧
      IsSolutionOn (P.sys.closedLoop k) y (Icc 0 P.T) ∧
      ∀ t ∈ Icc 0 P.T,
        k (t, y t) ∈ P.sys.safeInputs P.b D.α (y t) ∩ (R (y t)).inputs := by
  constructor
  · rintro ⟨y, u, hδ⟩
    obtain ⟨ha, hr⟩ := (D.exists_slack_withRow_iff R).mp hδ
    exact ⟨fun p ↦ u p.1, y, ha.start, ha.solution, hr⟩
  · rintro ⟨k, y, he, hy, hr⟩
    refine ⟨y, fun t ↦ k (t, y t), (D.exists_slack_withRow_iff R).mpr
      ⟨⟨he, ?_, fun t ht ↦ (hr t ht).1.1⟩, hr⟩⟩
    exact fun t ht ↦ hy t ht

/-- If the extra row follows from the original one on the safe set, both
trajectory problems have the same feasibility status. Safety is derived
on the original path, so no implication outside that set is required. -/
theorem isFeasibleWithRow_iff_of_redundant
    (h₀ : 0 ≤ P.b P.initial) (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0)
    (incl : ∀ z ∈ safeSet P.b, P.sys.safeInputs P.b D.α z ⊆ (R z).inputs) :
    D.IsFeasibleWithRow R ↔ D.IsFeasible := by
  refine ⟨fun h ↦ h.isFeasible, ?_⟩
  rintro ⟨y, u, δ, hd⟩
  have hi : y 0 ∈ safeSet P.b := hd.start.symm ▸ h₀
  have hs := hd.solution.safe_of_cbf P.smooth hα hi hd.barrier
  exact ⟨y, u, δ, hd, fun t ht ↦ incl _ (hs t ht) ⟨hd.inputs t ht, hd.barrier t ht⟩⟩

/-- A sufficient condition for (4.17). Completeness supplies existence,
the auxiliary CBF keeps the solution in the selection domain, and the
same locally Lipschitz feedback enforces both hard rows there. -/
theorem isFeasibleWithRow_of_common_feedback {D : P.CBFData} {R : E → AffineConstraint U}
    {B : E → ℝ} {αf : ℝ → ℝ} {k : ℝ × E → U}
    (hb : P.sys.IsCBFWith B αf) (hi : 0 ≤ B P.initial) (hk : LocallyLipschitz k)
    (hcomp : IsForwardComplete (P.sys.closedLoop k))
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet B, k (t, z) ∈ P.sys.safeInputs B αf z ∧
      k (t, z) ∈ P.sys.safeInputs P.b D.α z ∩ (R z).inputs) :
    D.IsFeasibleWithRow R := by
  have inv := hb.forwardInvariant hk (fun t ht z hz ↦ (hsel t ht z hz).1)
  obtain ⟨y, hy, he, hB⟩ := inv.exists_safe_solution hcomp (z := P.initial) hi
  exact (D.isFeasibleWithRow_iff_realized R).mpr
    ⟨k, y, he, fun t ht ↦ (hy t ht.1).mono Icc_subset_Ici_self,
      fun t ht ↦ (hsel t ht.1 _ (hB t ht.1)).2⟩

end OCP.CBFData

end SafeAutonomyCBF
