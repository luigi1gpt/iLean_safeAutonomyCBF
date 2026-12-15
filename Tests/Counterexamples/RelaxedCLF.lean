module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bounded positive slack can leave a permanent tracking error

For x' = -a x + u use the feedback u = a x on [0,1]. The target zero is safe.
When a = 0 this feedback is the unique pointwise optimizer. When a = 1 the
system even has a hard CLF certificate, but the feasible feedback ignores it.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace RelaxedCLFCounterexample

noncomputable section

def P (a : ℝ) : OCP ℝ ℝ Unit where
  box := InputBox.scalar 0 1
  sys := { integrator with
    f := fun z ↦ -(a * z)
    drift_lip := (a • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.neg.locallyLipschitz
    inputs := (InputBox.scalar 0 1).inputs
    closed_inputs := (InputBox.scalar 0 1).isClosed_inputs }
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := fun z ↦ z * (1 - z)
  smooth := contDiff_id.mul (contDiff_const.sub contDiff_id)

def D (a : ℝ) : (P a).CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

def k (a : ℝ) (p : ℝ × ℝ) : ℝ := a * p.2
def slack (p : ℝ × ℝ) : ℝ := 2 * p.2 ^ 2
def x (_ : ℝ) : ℝ := 1

variable {a : ℝ}

theorem safe_iff {z : ℝ} : z ∈ safeSet (P a).b ↔ z ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ z * (1 - z) ↔ 0 ≤ z ∧ z ≤ 1
  rw [mul_nonneg_iff, sub_nonneg]
  exact ⟨fun h ↦ h.elim id (fun h' ↦ by linarith [h'.1, h'.2]), Or.inl⟩

theorem V_eq : (D a).V = quadratic := by
  funext z
  change (z - 0) * (z - 0) = z ^ 2
  rw [sub_zero, sq]

private theorem clf_row (z u : ℝ) :
    (P a).sys.clfValue (D a).V (D a).ε z u = (z + z) * (-(a * z) + u) + 2 * z ^ 2 := by
  rw [V_eq, ← quadratic_value]
  change fderiv ℝ quadratic z (-(a * z)) + fderiv ℝ quadratic z u + 2 * quadratic z =
    fderiv ℝ quadratic z 0 + fderiv ℝ quadratic z (-(a * z) + u) + 2 * quadratic z
  rw [map_zero, zero_add, map_add]

theorem regular : LocallyLipschitz (k a) :=
  ((a • ContinuousLinearMap.id ℝ ℝ).lipschitzWith.comp LipschitzWith.prod_snd).locallyLipschitz

theorem bounded (t z : ℝ) (hz : z ∈ safeSet (P a).b) :
    0 ≤ slack (t, z) ∧ slack (t, z) ≤ 2 := by
  obtain ⟨hl, hu⟩ := safe_iff.mp hz
  refine ⟨mul_nonneg zero_le_two (sq_nonneg _), ?_⟩
  exact mul_le_of_le_one_right zero_le_two (by simpa using (sq_le_sq₀ hl zero_le_one).mpr hu)

theorem feasible (ha : a ∈ Icc (0 : ℝ) 1) :
    (D a).FeasibleFeedback (k a) slack := by
  intro t _ z hz
  apply ((D a).pointwise_feasible_iff z).mpr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hl, hu⟩ := safe_iff.mp hz
    exact InputBox.mem_scalar.mpr
      ⟨mul_nonneg ha.1 hl, (mul_le_of_le_one_left hl ha.2).trans hu⟩
  · change 0 ≤ fderiv ℝ (P a).b z (-(a * z)) + fderiv ℝ (P a).b z (a * z) + (P a).b z
    rw [map_neg, neg_add_cancel, zero_add]
    exact hz
  · rw [clf_row]
    simp [k, slack]

private theorem derivative_b (z : ℝ) : HasDerivAt (P a).b ((1 - z) - z) z := by
  simpa [P, Pi.mul_def, sub_eq_add_neg] using
    (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)

theorem certificate (ha : a ∈ Icc (0 : ℝ) 1) :
    (P a).sys.IsCBFWith (P a).b (D a).α := by
  refine ⟨(P a).smooth, (D a).classK, ?_, ?_⟩
  · intro z hz
    have hu := (feasible ha 0 le_rfl z hz).1
    exact le_iSup_of_le (⟨k a (0, z), hu.1⟩ : (P a).sys.inputs) (EReal.coe_nonneg.mpr hu.2)
  · intro z hz h
    have hg := DFunLike.congr_fun h 1
    change fderiv ℝ (P a).b z 1 = 0 at hg
    rw [(derivative_b (a := a) z).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hg
    change z * (1 - z) = 0 at hz
    rcases mul_eq_zero.mp hz with h₁ | h₁ <;> linarith

theorem stationary : IsSolution ((P a).sys.closedLoop (k a)) x := by
  intro t _
  change HasDerivWithinAt x (-(a * 1) + a * 1) (Ici 0) t
  rw [neg_add_cancel]
  exact hasDerivWithinAt_const _ _ _

/-- At z = 1 the error attains the radius √(D/(εc₁)), for D = 2 and c₁ = 1. -/
theorem persistent_error :
    (∀ t ≥ 0, slack (t, x t) = 2 ∧
      ‖x t - (P a).target‖ = Real.sqrt (2 / ((D a).ε * 1))) ∧
    ¬ Tendsto x atTop (nhds (P a).target) := by
  constructor
  · intro t _
    change 2 * (1 : ℝ) ^ 2 = 2 ∧ ‖(1 : ℝ) - 0‖ = Real.sqrt (2 / (2 * 1))
    norm_num
  · intro h
    exact one_ne_zero (tendsto_nhds_unique (show Tendsto x atTop (nhds 1) from
      tendsto_const_nhds) h)

/-- All initial values admit global constant solutions. -/
theorem complete : IsForwardComplete ((P a).sys.closedLoop (k a)) := by
  intro z
  refine ⟨fun _ ↦ z, ?_, rfl⟩
  intro t _
  change HasDerivWithinAt (fun _ : ℝ ↦ z) (-(a * z) + a * z) (Ici 0) t
  rw [neg_add_cancel]
  exact hasDerivWithinAt_const _ _ _

theorem target_safe : (P a).target ∈ safeSet (P a).b :=
  safe_iff.mpr ⟨le_rfl, zero_le_one⟩

/-- A constant global solution is safe but fails to approach the safe target. -/
theorem bounded_not_convergent (ha : a ∈ Icc (0 : ℝ) 1) :
    (D a).FeasibleFeedback (k a) slack ∧
    (∀ t ≥ 0, ∀ z ∈ safeSet (P a).b, 0 ≤ slack (t, z) ∧ slack (t, z) ≤ 2) ∧
    IsForwardInvariant ((P a).sys.closedLoop (k a)) (safeSet (P a).b) ∧
    IsSolution ((P a).sys.closedLoop (k a)) x ∧ x 0 ∈ safeSet (P a).b ∧
    ¬ Tendsto x atTop (nhds (P a).target) :=
  ⟨feasible ha, fun t _ ↦ bounded t, (feasible ha).forwardInvariant (certificate ha) regular,
    stationary, safe_iff.mpr ⟨zero_le_one, le_rfl⟩, persistent_error.2⟩

private theorem cost (z u δ : ℝ) :
    ((D a).pointwise z).cost (u, δ) = u ^ 2 + δ ^ 2 := by
  change ‖u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

/-- With one-sided actuation and no drift, the controller actually minimizes
the pointwise objective everywhere on the safe set. -/
theorem optimal : (D 0).OptimalFeedback (k 0) slack := by
  intro t ht z hz
  refine ⟨feasible ⟨le_rfl, zero_le_one⟩ t ht z hz, ?_⟩
  rintro ⟨u, δ⟩ hu
  have hu₀ := (InputBox.mem_scalar.mp hu.1.1).1
  have hz₀ := (safe_iff.mp hz).1
  have hl : (P 0).sys.clfValue (D 0).V (D 0).ε z u ≤ δ := hu.2
  rw [clf_row, zero_mul, neg_zero, zero_add] at hl
  have hd : slack (t, z) ≤ δ :=
    le_trans (le_add_of_nonneg_left (mul_nonneg (add_nonneg hz₀ hz₀) hu₀)) hl
  rw [cost, cost, k, zero_mul, zero_pow (by decide : 2 ≠ 0), zero_add]
  have hn := (bounded t z hz).1
  exact le_add_of_nonneg_of_le (sq_nonneg u) ((sq_le_sq₀ hn (hn.trans hd)).mpr hd)

theorem unique (t : ℝ) (ht : 0 ≤ t) (z : ℝ) (hz : z ∈ safeSet (P 0).b)
    {y : ℝ × ℝ} (hy : ((D 0).pointwise z).IsOptimal y) : y = (k 0 (t, z), slack (t, z)) := by
  have ho := optimal t ht z hz
  have hu := (D 0).pointwise_hasUniqueOptimum z (InputBox.isCompact_scalar 0 1) ⟨_, ho.1⟩
    zero_lt_one (fun _ ↦ rfl)
  exact ExistsUnique.unique hu hy ho

/-- The integrator with nonnegative inputs has no hard CLF certificate for V. -/
theorem no_hard_clf : ¬ (P 0).sys.IsCLF (D 0).V := by
  rintro ⟨c₁, c₂, c₃, h⟩
  have hu (u : (P 0).sys.inputs) :
      c₃ ≤ (P 0).sys.clfValue (D 0).V c₃ 1 u := by
    have hu₀ := (InputBox.mem_scalar.mp u.property).1
    have he := clf_row (a := 0) 1 u
    change (P 0).sys.clfValue (D 0).V 2 1 u = _ at he
    unfold clfValue at he ⊢
    rw [V_eq] at he ⊢
    unfold quadratic at he ⊢
    linarith
  have hle : (c₃ : EReal) ≤ 0 :=
    (le_iInf fun u ↦ EReal.coe_le_coe_iff.mpr (hu u)).trans (h.inf_nonpos 1)
  exact h.c₃_pos.not_ge (EReal.coe_nonpos.mp hle)

theorem optimal_not_convergent :
    (D 0).OptimalFeedback (k 0) slack ∧ IsSolution ((P 0).sys.closedLoop (k 0)) x ∧
    ¬ Tendsto x atTop (nhds (P 0).target) :=
  ⟨optimal, stationary, persistent_error.2⟩

/-- With drift -x the zero input witnesses the hard CLF condition. -/
theorem hard_clf : (P 1).sys.IsCLFWith (D 1).V 1 1 2 := by
  refine ⟨(D 1).contDiff_V, zero_lt_one, zero_lt_one, zero_lt_two, ?_, ?_, ?_⟩
  · intro z
    simp [V_eq, quadratic, Real.norm_eq_abs, sq_abs]
  · intro z
    simp [V_eq, quadratic, Real.norm_eq_abs, sq_abs]
  · intro z
    have hu : (0 : ℝ) ∈ (P 1).sys.inputs := InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩
    refine iInf_le_of_le (⟨0, hu⟩ : (P 1).sys.inputs) (EReal.coe_nonpos.mpr ?_)
    change (P 1).sys.clfValue (D 1).V (D 1).ε z 0 ≤ 0
    rw [clf_row]
    linarith

/-- In this second system the feasible feedback is not optimal at the initial state. -/
theorem not_optimal : ¬ (D 1).OptimalFeedback (k 1) slack := by
  intro h
  have ho := h 0 le_rfl 1 (safe_iff.mpr ⟨zero_le_one, le_rfl⟩)
  have hf : ((D 1).pointwise 1).Feasible (0, 0) := by
    apply ((D 1).pointwise_feasible_iff 1).mpr
    refine ⟨InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · change 0 ≤ fderiv ℝ (P 1).b 1 (-(1 * 1)) + fderiv ℝ (P 1).b 1 0 + 1 * (1 - 1)
      rw [(derivative_b (a := 1) 1).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, map_zero]
      norm_num
    · rw [clf_row]
      norm_num
  have hl := ho.2 _ hf
  norm_num [cost, k, slack] at hl

/-- Even with a CLF certificate, a feasible controller need not use a hard CLF input. -/
theorem hard_clf_not_convergent :
    (P 1).sys.IsCLFWith (D 1).V 1 1 2 ∧ (D 1).FeasibleFeedback (k 1) slack ∧
    IsSolution ((P 1).sys.closedLoop (k 1)) x ∧ ¬ Tendsto x atTop (nhds (P 1).target) :=
  ⟨hard_clf, feasible ⟨zero_le_one, le_rfl⟩, stationary, persistent_error.2⟩

end

end RelaxedCLFCounterexample
