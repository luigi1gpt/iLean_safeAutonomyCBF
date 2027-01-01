module

public import ILeanSafeAutonomyCBF.Synthesis.OCBF
import ILeanSafeAutonomyCBF.Constraints.InputGeometry
import ILeanSafeAutonomyCBF.Optimization.QuadraticCost
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Decision rows, slack elimination and attainment for (8.28)

The row index distinguishes input coordinates from state coordinates. Finiteness
is used for the QP classification, not for the equivalence with the rows.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP.Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (t : ℝ) (x : E)

/-- Box rows act on the input only. The right summand stacks the soft row
(none), safety, upper state and lower state rows, in that order. -/
def ocbfDecisionRow (P : FreeOCP E U ι κ σ) (C : OCBFSpec E σ κ) (t : ℝ) (x : E) :
    (ι × Bool) ⊕ Option (HardRow σ κ) → AffineConstraint (U × ℝ)
  | .inl (i, false) =>
      ⟨-(P.box.coord i).comp (ContinuousLinearMap.fst ℝ U ℝ), -P.box.lower i⟩
  | .inl (i, true) =>
      ⟨(P.box.coord i).comp (ContinuousLinearMap.fst ℝ U ℝ), P.box.upper i⟩
  | .inr j => BarrierQP.decisionRow (hardRow P C t x) (softRow P C t x) j

theorem ocbf_matrix_iff (z : U × ℝ) :
    (D.ocbf C t x).Feasible z ↔ ∀ i, z ∈ (ocbfDecisionRow P C t x i).inputs := by
  change z ∈ (D.ocbf C t x).feasibleSet ↔ _
  rw [ocbf, BarrierQP.feasibleSet_eq, mem_jointInputs, P.inputs_eq]
  constructor
  · rintro ⟨h, r⟩ (⟨i, _ | _⟩ | j)
    · exact neg_le_neg (h i).1
    · exact (h i).2
    · exact r j
  · intro h
    exact ⟨fun i ↦ ⟨neg_le_neg_iff.mp (h (.inl (i, false))), h (.inl (i, true))⟩,
      fun j ↦ h (.inr j)⟩

theorem ocbf_printed_iff (hz : C.hardBudget t = 0)
    (he : ∀ j, P.ExpansionAt C.rows j t x) (u : U) :
    (∃ δ, (D.ocbf C t x).Feasible (u, δ)) ↔
      u ∈ P.box.inputs ∧ ∀ j, 0 ≤ P.printedValue C.rows j x u := by
  rw [PointProblem.exists_slack_iff, ocbf_hard, hz, P.mem_hardInputs_zero_iff C.rows t x u he]

theorem ocbf_optimal_iff (hp : 0 < C.weight) (u : U) (δ : ℝ) :
    (D.ocbf C t x).IsOptimal (u, δ) ↔
      δ = (D.ocbf C t x).bestSlack u ∧ u ∈ P.hardInputs C.rows (C.hardBudget t) t x ∧
        IsMinOn (D.ocbf C t x).reducedCost (P.hardInputs C.rows (C.hardBudget t) t x) u := by
  rw [← D.ocbf_hard C t x, ← PointProblem.isOptimal_bestSlack_iff]
  constructor
  · intro h
    have he : δ = (D.ocbf C t x).bestSlack u := h.slack hp
    exact ⟨he, he ▸ h⟩
  · rintro ⟨rfl, h⟩
    exact h

theorem ocbf_not_unique_of_zero (hz : C.weight = 0) :
    ¬ (D.ocbf C t x).HasUniqueOptimum := by
  rintro ⟨⟨u, d⟩, h, hu⟩
  have he : (D.ocbf C t x).cost (u, d + 1) = (D.ocbf C t x).cost (u, d) := by
    simp [ocbf_cost, hz]
  have hn : (D.ocbf C t x).IsOptimal (u, d + 1) :=
    ⟨⟨h.1.1, h.1.2.trans (le_add_of_nonneg_right zero_le_one)⟩, fun y hy ↦ he.le.trans (h.2 y hy)⟩
  exact (lt_add_one d).ne' (congrArg Prod.snd (hu _ hn))

theorem ocbf_hasOptimum (hc : IsCompact P.sys.inputs) (hf : (D.ocbf C t x).IsFeasible) :
    (D.ocbf C t x).HasOptimum :=
  BarrierQP.hasOptimum hc hf ((continuous_id.sub continuous_const).norm.pow 2)

/-- Remark 8.1: increasing only the final positive weights weakly enlarges
the common hard input set when the corresponding unweighted gains are
nonnegative. No sign rule for changing the lower recursions is used. -/
theorem ocbf_terminal_mono (R : HardSpec σ κ)
    (hm : ∀ j, C.rows.order j = R.order j)
    (hl : ∀ j i, i < R.order j - 1 → C.rows.α j i = R.α j i)
    (hg : ∀ j, C.rows.gain j (R.order j - 1) = R.gain j (R.order j - 1))
    (hw : ∀ j, C.rows.weight j (R.order j - 1) ≤ R.weight j (R.order j - 1))
    (hn : ∀ j, 0 ≤ R.gain j (R.order j - 1)
      (P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd) (R.α j) (R.order j - 1) (t, x))) :
    (D.ocbf C t x).hard ⊆ (D.ocbf { C with rows := R } t x).hard := by
  rw [ocbf_hard, ocbf_hard]
  rintro u ⟨hu, h⟩
  refine ⟨hu, fun j ↦ ?_⟩
  have he (n : ℕ) (hL : n ≤ R.order j - 1) :
      P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd) (C.rows.α j) n =
      P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd) (R.α j) n := by
    induction n with
    | zero => rfl
    | succ i ih =>
      rw [ControlAffineSystem.hocbfPsi_succ, ControlAffineSystem.hocbfPsi_succ,
        ih (Nat.le_of_succ_le hL), hl j i hL]
  have hj := h j
  change ‖P.hardGradient R j t x‖ * C.hardBudget t ≤ P.hardValue R j t x u
  have hk := R.order_pos j
  unfold hardGradient hardValue ControlAffineSystem.hocbfValue at hj ⊢
  rw [hm j] at hj
  generalize hk0 : R.order j - 1 = k at he hj ⊢
  specialize hw j
  specialize hg j
  specialize hn j
  rw [hk0] at hw hg hn
  have hk' : R.order j = k + 1 := by omega
  rw [hk', ControlAffineSystem.hocbfPsi_succ, he k le_rfl] at hj
  rw [hk', ControlAffineSystem.hocbfPsi_succ]
  apply hj.trans
  refine add_le_add_left (add_le_add_right ?_ _) _
  simp only [HardSpec.α, penaltyGain, hg]
  exact mul_le_mul_of_nonneg_right hw hn

section Inner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : FreeOCP E H ι κ σ} (B : A.Tracking)

private theorem shifted_quadratic (r : H) : IsQuadraticObjective (fun u ↦ ‖u - r‖ ^ 2) := by
  refine ⟨innerSL ℝ, (-2 : ℝ) • innerSL ℝ r, ‖r‖ ^ 2, fun u ↦ ?_⟩
  change ‖u - r‖ ^ 2 = inner ℝ u u + -2 * inner ℝ r u + ‖r‖ ^ 2
  rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm r u]
  ring

theorem ocbf_isQP [FiniteDimensional ℝ H] [Finite ι] [Finite κ] [Finite σ] :
    (B.ocbf C t x).IsQuadraticProgram ((ι × Bool) ⊕ Option (HardRow σ κ)) :=
  BarrierQP.isQP_box A.box A.inputs_eq (shifted_quadratic _)

private theorem shifted_strict (r : H) {S : Set H} (hs : Convex ℝ S) :
    StrictConvexOn ℝ S (fun u ↦ ‖u - r‖ ^ 2) := by
  refine ⟨hs, ?_⟩
  intro u _ v _ hn a b ha hb hab
  have hne : (u - r, (0 : ℝ)) ≠ (v - r, (0 : ℝ)) :=
    fun he ↦ hn (sub_left_inj.mp (congrArg Prod.fst he))
  have h := (strictConvexOn_quadraticCost zero_lt_one).2
    (mem_univ _) (mem_univ _) hne ha hb hab
  have he : a • (u - r) + b • (v - r) = a • u + b • v - r := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  simpa [he] using h

theorem ocbf_hasUniqueOptimum (hc : IsCompact A.sys.inputs)
    (hf : (B.ocbf C t x).IsFeasible) (hp : 0 < C.weight) :
    (B.ocbf C t x).HasUniqueOptimum :=
  BarrierQP.hasUniqueOptimum hc hf ((continuous_id.sub continuous_const).norm.pow 2)
    (shifted_strict _ (A.inputs_eq.symm ▸ A.box.convex_inputs)) hp

end Inner

end SafeAutonomyCBF.FreeOCP.Tracking
