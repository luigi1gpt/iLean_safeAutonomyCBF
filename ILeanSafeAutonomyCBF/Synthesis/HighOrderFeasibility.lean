module

public import ILeanSafeAutonomyCBF.OptimalControl.HighOrder
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry
public import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
public import ILeanSafeAutonomyCBF.Feasibility.Recursive

set_option linter.style.header false

/-! # High-order feasible control, (4.25)–(4.27) and Remark 4.1

The order is n + 1. For (4.27) take a singleton family with the residual
row of the previous level or the ordinary CBF row of a state candidate.
For multiple safety constraints the controls must agree.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

namespace ControlAffineSystem

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}

/-- Direct branch of (4.27), with the precise dependence on u. -/
theorem mem_highResidualRow_iff {b : E → ℝ} {α : ℕ → ℝ → ℝ} {n : ℕ}
    {lo u : U} {αf : ℝ → ℝ} {x : E} :
    u ∈ (S.residualRow (S.autonomousPsi b α n) (α n) lo αf x).inputs ↔
      0 ≤ S.highFeasibilityResidual b α n lo αf x u :=
  mem_residualRow_iff

/-- Remark 4.1: separate margin tests are sufficient if the safety
constraints, possibly of different orders, share a maximizing input.
Keep admissibility explicit to cover an empty family as well. -/
theorem jointlyFeasible_highRows_iff_of_common_corner
    {b : ι → E → ℝ} {α : ι → ℕ → ℝ → ℝ} {n : ι → ℕ} {lo : U} {X : Set E}
    (hl : lo ∈ S.inputs)
    (hc : ∀ i, S.IsFeasibilityCorner (S.autonomousPsi (b i) (α i) (n i)) X lo)
    {x : E} (hx : x ∈ X) (t : ℝ) :
    IsJointlyFeasible S.inputs
        (fun i ↦ (S.hocbfRow (b i ∘ Prod.snd) (α i) (n i + 1) (t, x)).inputs) ↔
      ∀ i, 0 ≤ S.highFeasibilityBarrier (b i) (α i) (n i) lo x := by
  rw [isJointlyFeasible_iff]
  constructor
  · rintro ⟨u, hu, hr⟩ i
    exact ((hc i).high_iff hx t).mp ⟨u, hu, mem_hocbfRow_iff.mp (hr i)⟩
  · intro h
    refine ⟨lo, hl, fun i ↦ mem_hocbfRow_iff.mpr ?_⟩
    rw [hocbfValue_eq_cbfValue_last]
    exact h i

end ControlAffineSystem

open ControlAffineSystem

namespace OCP.CBFData

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι}
  (D : P.CBFData) (α : ℕ → ℝ → ℝ) (n : ℕ) (R : E → κ → AffineConstraint U)

/-- The point problem from (4.27) at an autonomous state. -/
def highPointwise (x : E) : PointProblem U :=
  P.sys.hocbfQP (P.b ∘ Prod.snd) α (n + 1) (0, x) (R x)
    (P.sys.relaxedCLFRow D.V D.ε x 0) (fun u ↦ ‖u‖ ^ 2) P.weight P.weight_nonneg

/-- At any time the very same hard witness must work for every extra row. -/
theorem highPointwise_isFeasible_iff (t : ℝ) (x : E) :
    (D.highPointwise α n R x).IsFeasible ↔
      ∃ u ∈ P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (t, x),
        ∀ i, u ∈ (R x i).inputs := by
  rw [highPointwise, hocbfQP_isFeasible_iff, hocbfInputs_eq_safeInputs_last,
    hocbfInputs_eq_safeInputs_last]

/-- The actual lifted point problem is a finite QP for finite row and
box indices and a finite-dimensional real inner product input space. -/
theorem highPointwise_isQP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Finite κ] [Finite ι] {Q : OCP E H ι} (A : Q.CBFData)
    (rows : E → κ → AffineConstraint H) (x : E) :
    (A.highPointwise α n rows x).IsQuadraticProgram ((ι × Bool) ⊕ Option (Option κ)) :=
  BarrierQP.isQP_box Q.box Q.inputs_eq isQuadraticObjective_norm_sq

variable {D α n R} {X : Set E} {lo : U} {αf αu : ℝ → ℝ} {γ : ℝ}
  {φ : E → ℝ} {k : ℝ × E → U} {y : ℝ → E}

/-- A feasible trajectory gives feasible point decisions. Their optimality
does not follow from trajectory feasibility, or vice versa. -/
theorem HighFeasible.pointwise {u : ℝ → U} {δ : ℝ → ℝ} (h : D.HighFeasible α n R y u δ)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    (D.highPointwise α n R (y t)).Feasible (u t, δ t) := by
  rw [highPointwise, hocbfQP_feasible_iff, relaxedCLFRow_residual]
  refine ⟨?_, h.extra t ht, h.relaxed t ht⟩
  simpa only [hocbfInputs_eq_safeInputs_last] using h.high t ht

/-- Theorem 4.4, augmented pointwise conclusion. Compatibility is checked
only where the base high-order row admits an input. The family may, for
example, consist of the single row (4.25). -/
theorem highPointwise_on_of_highBarrier
    (hc : P.sys.IsFeasibilityCorner (P.sys.autonomousPsi P.b α n) X lo)
    (hy : IsSolutionOn (P.sys.closedLoop k) y (Icc 0 P.T))
    (hX : ∀ t ∈ Icc 0 P.T, y t ∈ X)
    (hi : (P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (0, y 0)).Nonempty)
    (hs : ContDiff ℝ 1 (P.sys.highFeasibilityBarrier P.b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0)
    (hr : ∀ t ∈ Icc 0 P.T,
      0 ≤ P.sys.cbfValue (P.sys.highFeasibilityBarrier P.b α n lo) αf (y t) (k (t, y t)))
    (hj : IsConflictFreeOn (X ∩ safeSet (P.sys.highFeasibilityBarrier P.b α n lo))
      (fun x ↦ P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (0, x))
      (fun x i ↦ (R x i).inputs)) :
    ∀ t ∈ Icc 0 P.T, (D.highPointwise α n R (y t)).IsFeasible := by
  have hw := hocbfInputs_nonempty_on_of_highBarrier hc hy hX hi hs hn hr
  intro t ht
  rw [D.highPointwise_isFeasible_iff _ _ _ 0]
  exact isConflictFreeOn_iff.mp hj _ ⟨hX t ht, (hc.high_iff (hX t ht) t).mp (hw t ht)⟩

/-- Definition 4.1 with (4.25) checked on each allowed held segment.
Extra rows at the next state require an independent compatibility proof. -/
theorem highPointwise_successor_of_holds
    (hc : P.sys.IsFeasibilityCorner (P.sys.autonomousPsi P.b α n) X lo)
    (hs : ContDiff ℝ 1 (P.sys.highFeasibilityBarrier P.b α n lo))
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) {step : E → E → Prop}
    (hj : IsConflictFreeOn (X ∩ safeSet (P.sys.highFeasibilityBarrier P.b α n lo))
      (fun x ↦ P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (0, x))
      (fun x i ↦ (R x i).inputs))
    (hlive : ∀ x ∈ X, (D.highPointwise α n R x).IsFeasible → ∃ z, step x z)
    (hhold : ∀ x ∈ X, (D.highPointwise α n R x).IsFeasible → ∀ z, step x z →
      P.sys.HasCertifiedHold (P.sys.highFeasibilityBarrier P.b α n lo) αf X x z) :
    IsFeasibilityConstraintOn X (fun x ↦ (D.highPointwise α n R x).IsFeasible)
      step (P.sys.highFeasibilityBarrier P.b α n lo) := by
  intro x hx hf _
  refine ⟨hlive x hx hf, fun z hz ↦ ?_⟩
  obtain ⟨u, hu, _⟩ := (D.highPointwise_isFeasible_iff α n R 0 x).mp hf
  have hb := (hc.high_iff hx 0).mp ⟨u, hu⟩
  exact (D.highPointwise_isFeasible_iff α n R 0 z).mpr
    (isConflictFreeOn_iff.mp hj z ((hhold x hx hf z hz).endpoint hs hn hb))

/-- Theorem 4.4 at the trajectory level. A complete common selector
and a certified auxiliary barrier produce a feasible high-order trajectory. -/
theorem exists_highFeasible_of_common_feedback {B : E → ℝ}
    (hb : P.sys.IsCBFWith B αf) (hi : 0 ≤ B P.initial) (hk : LocallyLipschitz k)
    (hcomp : IsForwardComplete (P.sys.closedLoop k))
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet B, k (t, z) ∈ P.sys.safeInputs B αf z ∧
      k (t, z) ∈ P.sys.hocbfInputs (P.b ∘ Prod.snd) α (n + 1) (t, z) ∧
      ∀ i, k (t, z) ∈ (R z i).inputs) :
    ∃ y u δ, D.HighFeasible α n R y u δ := by
  have inv := hb.forwardInvariant hk (fun t ht z hz ↦ (hsel t ht z hz).1)
  obtain ⟨y, hy, he, hB⟩ := inv.exists_safe_solution hcomp (z := P.initial) hi
  have hr (t) (ht : t ∈ Icc 0 P.T) := (hsel t ht.1 _ (hB t ht.1)).2
  refine ⟨y, fun t ↦ k (t, y t), (D.exists_highSlack_iff α n R).mpr
    ⟨⟨he, ?_, fun t ht ↦ (hr t ht).1.1⟩, hr⟩⟩
  exact fun t ht ↦ (hy t ht.1).mono Icc_subset_Ici_self

/-- State-only branch of Theorem 4.5 for (4.27). This supplies an
actual common signal without assuming the high-order row along its path. -/
theorem exists_highSlack_of_candidate
    (h : P.sys.CandidateConditions (P.sys.autonomousPsi P.b α n) (α n) lo αf X φ γ)
    (hc : P.sys.IsFeasibilityCorner (P.sys.autonomousPsi P.b α n) X lo)
    (he : y 0 = P.initial)
    (hy : IsSolutionOn (P.sys.closedLoop fun _ ↦ lo) y (Icc 0 P.T))
    (hX : ∀ t ∈ Icc 0 P.T, y t ∈ X)
    (hi : 0 ≤ P.sys.highFeasibilityBarrier P.b α n lo P.initial) (hp : 0 ≤ φ P.initial)
    (hs : ∀ x ∈ X, DifferentiableAt ℝ (P.sys.highFeasibilityBarrier P.b α n lo) x)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hu : ClassKOn αu (Ici 0)) :
    ∃ δ, D.HighFeasible α n (fun x (_ : Unit) ↦ P.sys.cbfRow φ αu x) y (fun _ ↦ lo) δ := by
  rw [D.exists_highSlack_iff]
  refine ⟨⟨he, hy, fun _ _ ↦ hc.1⟩, fun t ht ↦ ?_⟩
  rw [← he] at hi hp
  have hh := (h.high_corner_solution hc hy hX hi hp hs hn hu t ht).2.1
  exact ⟨hh.1, fun _ ↦ mem_cbfRow_iff.mpr hh.2.2⟩

end OCP.CBFData

end SafeAutonomyCBF
