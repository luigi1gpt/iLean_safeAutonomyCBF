module

import ILeanSafeAutonomyCBF.Synthesis.OCBFContinuous
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 174. A zero-cost moving reference versus its first held input

There is no disturbance. Exact tracking stays strictly inside every hard
bound. Holding the first command loses the safety row after time 1/2 and
physical safety after time 1. The endpoint of the horizon is 3/2.
-/

open SafeAutonomyCBF SafeAutonomyCBF.FreeOCP Set

namespace Counterexamples.OCBFHold

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-2) 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar (-2) 2
  inputs_eq := rfl
  states := InputBox.scalar (-2) 2
  X := univ
  t₀ := 0
  initial := 1
  target := 5 / 8
  b _ := id
  smooth _ := contDiff_id
  C _ u t := (u - (t - 1)) ^ 2
  nonneg _ _ _ := sq_nonneg _

def rows : HardSpec Unit Unit where
  safetyOrder _ := 1
  stateOrder _ := 1
  safety_pos _ := one_pos
  state_pos _ := one_pos
  weight j _ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1) j
  positive j _ := by rcases j with _ | _ <;> norm_num
  gain _ _ := id

def plan : Plan ℝ ℝ :=
  ⟨3 / 2, fun t ↦ 1 - t + t ^ 2 / 2, fun t ↦ t - 1⟩

def D : P.Tracking where
  plan := plan
  time := by norm_num [P, plan]
  high _ := P.hardInputs rows 0

def C : OCBFSpec ℝ Unit Unit where
  rows := rows
  output := ContinuousLinearMap.id ℝ ℝ
  target q := plan.x q.1
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one

def held : Plan ℝ ℝ := ⟨3 / 2, fun t ↦ 1 - t, fun _ ↦ -1⟩

theorem derivative (t : ℝ) : HasDerivAt plan.x (plan.u t) t := by
  have h := ((hasDerivAt_id' t).const_sub 1).add (((hasDerivAt_id' t).pow 2).div_const 2)
  convert h using 1
  · rfl
  · norm_num [plan]
    ring

theorem bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (3 / 2)) :
    1 / 2 ≤ plan.x t ∧ plan.x t ≤ 1 ∧ -2 < plan.u t ∧ plan.u t < 2 := by
  simp only [plan]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [sq_nonneg (t - 1)]
  · linarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2), ht.1]
  · linarith [ht.1]
  · linarith [ht.2]

theorem planning : P.Feasible plan := by
  refine ⟨⟨D.time, by norm_num [P, plan], ?_, ?_, fun _ _ ↦ mem_univ _, ?_, ?_⟩,
    by norm_num [plan, P]⟩
  · intro t ht
    simpa only [P, model, ControlAffineSystem.closedLoop, ContinuousLinearMap.id_apply, zero_add]
      using! (derivative t).hasDerivWithinAt (s := Icc P.t₀ plan.T)
  · intro t ht
    exact InputBox.mem_scalar.mpr ⟨(bounds t ht).2.2.1.le, (bounds t ht).2.2.2.le⟩
  · intro t ht
    obtain ⟨hl, hu, _⟩ := bounds t ht
    apply InputBox.mem_scalar.mpr
    constructor <;> linarith
  · intro _ t ht
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (bounds t ht).1

/-- The reference is optimal even in the underlying free-time problem
for the nonnegative running cost (u − (t − 1))² and zero time charge. -/
theorem planning_optimal : P.IsOptimal 0 plan := by
  refine ⟨⟨planning, ?_⟩, fun q hq ↦ ?_⟩
  · simp only [CostIntegrable, P, plan, sub_self]
    exact intervalIntegrable_const
  · have hz : P.cost 0 plan = 0 := by simp [cost, effort, P, plan]
    rw [hz, cost, zero_mul, zero_add]
    exact intervalIntegral.integral_nonneg_of_forall hq.1.time.le fun t ↦ P.nonneg _ _ t

theorem target_regular : Differentiable ℝ C.target :=
  fun q ↦ (derivative q.1).differentiableAt.comp q differentiableAt_fst

theorem execution : D.Execution plan := by
  refine ⟨rfl, planning.start, ?_⟩
  intro t ht
  simpa only [Tracking.field, D, Pi.zero_apply, add_zero] using planning.solution t ht

theorem held_execution : D.Execution held := by
  refine ⟨rfl, by norm_num [P, held], ?_⟩
  intro t _
  simpa [Tracking.field, D, P, model, ControlAffineSystem.closedLoop, held] using!
    ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt (s := Icc 0 (3 / 2))

theorem held_boxes (t : ℝ) (ht : t ∈ Icc (0 : ℝ) held.T) :
    held.u t ∈ P.sys.inputs ∧ held.x t ∈ P.states.inputs := by
  change t ∈ Icc (0 : ℝ) (3 / 2) at ht
  refine ⟨InputBox.mem_scalar.mpr (by norm_num [held]), InputBox.mem_scalar.mpr ?_⟩
  simp only [held]
  constructor <;> linarith [ht.1, ht.2]

theorem order (j : HardRow Unit Unit) : rows.order j = 1 := by
  rcases j with _ | _ | _ <;> rfl

theorem expansion (t x : ℝ) (j : HardRow Unit Unit) : P.ExpansionAt rows j t x := by
  constructor
  · intro i hi
    rw [order] at hi
    obtain rfl : i = 0 := by omega
    exact P.hardBarrier_differentiable j
  · intro i k hi
    rw [order] at hi
    omega
  · rw [order]
    rfl

def signedRow (j : HardRow Unit Unit) (x u : ℝ) : ℝ :=
  match j with
  | .inl _ => u + 2 * x
  | .inr (.inl _) => 2 - x - u
  | .inr (.inr _) => 2 + x + u

theorem computed (t x u : ℝ) (j : HardRow Unit Unit) :
    P.hardValue rows j t x u = signedRow j x u := by
  rw [P.hardValue_eq_printed _ _ _ _ _ (expansion ..), printedValue, order,
    ControlAffineSystem.autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero]
  have h := hasFDerivAt_id (𝕜 := ℝ) x
  rcases j with _ | _ | _
  · change fderiv ℝ id x 0 + fderiv ℝ id x u + 2 * x = u + 2 * x
    simp
  · change fderiv ℝ (fun y : ℝ ↦ 2 - y) x 0 + fderiv ℝ (fun y : ℝ ↦ 2 - y) x u +
      1 * (2 - x) = 2 - x - u
    erw [(h.const_sub 2).fderiv]
    simp
    ring
  · change fderiv ℝ (fun y : ℝ ↦ y - -2) x 0 + fderiv ℝ (fun y : ℝ ↦ y - -2) x u +
      1 * (x - -2) = 2 + x + u
    erw [(h.sub_const (-2)).fderiv]
    simp
    ring

/-- All three declared orders are genuine relative degrees. -/
theorem degree (j : HardRow Unit Unit) :
    P.sys.HasRelativeDegreeOn (P.hardBarrier j) P.X (rows.order j) := by
  rw [order]
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun x _ ↦ P.hardBarrier_differentiable j x, ?_⟩
  intro x _ h
  have hs : P.hardSlope rows j 0 x = 0 := by
    have he := (expansion 0 x j).leading
    rw [order] at he
    unfold hardSlope hardGradient
    rw [order]
    exact he.trans h
  have hu := P.hardValue_affine rows j 0 x 1
  rw [hs, zero_apply, zero_add, computed, computed] at hu
  rcases j with _ | _ | _ <;> simp only [signedRow] at hu <;> linarith

theorem strict (t : ℝ) (ht : t ∈ Icc (0 : ℝ) plan.T) (j : HardRow Unit Unit) :
    0 < P.hardValue rows j t (plan.x t) (plan.u t) := by
  rw [computed]
  change t ∈ Icc (0 : ℝ) (3 / 2) at ht
  rcases j with _ | _ | _ <;> simp only [signedRow, plan]
  · linarith [sq_nonneg (t - 1 / 2)]
  · linarith [mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg ht.1
      (by norm_num : (0 : ℝ) ≤ 3 / 2))]
  · linarith [sq_nonneg t]

theorem reference_rows (t : ℝ) (ht : t ∈ Icc P.t₀ plan.T) :
    plan.u t ∈ P.hardInputs rows 0 t (plan.x t) := by
  refine ⟨planning.inputs t ht, fun j ↦ ?_⟩
  rw [mul_zero]
  exact (strict t ht j).le

theorem point_feasible (t : ℝ) (ht : t ∈ Icc P.t₀ plan.T) :
    (D.ocbf C t (plan.x t)).Feasible (plan.u t, 0) := by
  refine (D.ocbf_feasible_iff ..).mpr ⟨reference_rows t ht, ?_⟩
  simp [Tracking.softInputs, C, MovingTarget.error]

theorem point_unique (t : ℝ) (ht : t ∈ Icc P.t₀ plan.T) :
    ∀ z, (D.ocbf C t (plan.x t)).IsOptimal z ↔ z = (plan.u t, 0) :=
  D.ocbf_exact_unique C t (plan.x t) one_pos (point_feasible t ht)

theorem first_unique : ∀ z, (D.ocbf C 0 1).IsOptimal z ↔ z = (-1, 0) := by
  have h := point_unique 0 (by norm_num [P, plan])
  rw [show plan.x 0 = 1 by norm_num [plan], show plan.u 0 = -1 by norm_num [plan]] at h
  exact h

theorem joint : D.JointOptimal C plan 0 ∧ D.jointCost C plan 0 = 0 :=
  D.jointOptimal_exact C plan execution planning.domain (fun _ _ ↦ rfl) point_feasible

theorem physical_optimal : D.PhysicalOptimum plan := by
  obtain ⟨hz, ho⟩ := D.optimal_replay planning.toAdmissible (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ reference_rows) (fun _ _ ↦ mem_univ _)
  exact ⟨⟨execution, planning.inputs, planning.domain, planning.state, planning.safe⟩, ho.2.1,
    fun q _ _ ↦ hz.le.trans (D.cost_nonneg q)⟩

theorem row_limit {h : ℝ} (hh : 0 ≤ h) :
    (∀ t ∈ Icc 0 h, held.u t ∈ P.hardInputs rows 0 t (held.x t)) ↔ h ≤ 1 / 2 := by
  constructor
  · intro hu
    have hs := (hu h (right_mem_Icc.mpr hh)).2 (.inl ())
    rw [mul_zero, computed] at hs
    simp only [signedRow, held] at hs
    linarith
  · intro hm t ht
    refine ⟨InputBox.mem_scalar.mpr (by norm_num [held]), fun j ↦ ?_⟩
    rw [mul_zero, computed]
    rcases j with _ | _ | _ <;> simp only [signedRow, held] <;> linarith [ht.1, ht.2]

/-- At every instant there exists a slack for the fixed command exactly up to
this threshold. This does not say the initial slack can be held. -/
theorem fixed_command_limit {h : ℝ} (hh : 0 ≤ h) :
    (∀ t ∈ Icc 0 h, ∃ δ, (D.ocbf C t (held.x t)).Feasible (held.u t, δ)) ↔ h ≤ 1 / 2 := by
  simp only [PointProblem.exists_slack_iff, Tracking.ocbf_hard]
  exact row_limit hh

/-- The first optimizer's zero slack fails immediately under replay, even
before the hard row is lost. Retaining the time derivative is essential. -/
theorem held_residual (t : ℝ) :
    (D.ocbf C t (held.x t)).residual (held.u t) = t ^ 3 + t ^ 4 / 4 := by
  have ht := (derivative t).hasFDerivAt.comp (t, held.x t) (hasFDerivAt_fst (𝕜 := ℝ))
  have he : fderiv ℝ C.target (t, held.x t) (1, -1) = plan.u t := by
    simpa [Function.comp_def, C] using
      congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, -1)) ht.fderiv
  have hn : MovingTarget.nominal P.sys C.output C.target (t, held.x t) (held.u t) =
      -1 - plan.u t := by
    simp only [MovingTarget.nominal, P, model, ContinuousLinearMap.id_apply, zero_add]
    rw [show held.u t = -1 by rfl, he]
    rfl
  rw [Tracking.ocbf_residual, hn]
  simp only [MovingTarget.error, C, ContinuousLinearMap.id_apply, plan, held,
    Pi.zero_apply, mul_zero, add_zero]
  ring

theorem zero_slack_fails {t : ℝ} (ht : 0 < t) :
    ¬ (D.ocbf C t (held.x t)).Feasible (held.u t, 0) := by
  intro hf
  have hpos : 0 < (D.ocbf C t (held.x t)).residual (held.u t) := by
    rw [held_residual]
    exact add_pos (pow_pos ht _) (div_pos (pow_pos ht _) (by norm_num))
  exact hpos.not_ge hf.2

/-- The QP could be solved again even at the unsafe terminal state.
A different command, u = 1, works everywhere on the replayed path. -/
theorem reoptimization_possible (t : ℝ) (ht : t ∈ Icc P.t₀ held.T) :
    (D.ocbf C t (held.x t)).IsFeasible := by
  rw [Tracking.ocbf_isFeasible_iff]
  change (P.hardInputs rows 0 t (held.x t)).Nonempty
  change t ∈ Icc (0 : ℝ) (3 / 2) at ht
  refine ⟨1, InputBox.mem_scalar.mpr (by norm_num), fun j ↦ ?_⟩
  rw [mul_zero, computed]
  rcases j with _ | _ | _ <;> simp only [signedRow, held] <;> linarith [ht.1, ht.2]

theorem physical_limit {h : ℝ} (hh : 0 ≤ h) :
    (∀ t ∈ Icc 0 h, 0 ≤ P.b () (held.x t)) ↔ h ≤ 1 := by
  change (∀ t ∈ Icc 0 h, 0 ≤ 1 - t) ↔ h ≤ 1
  exact ⟨fun ha ↦ sub_nonneg.mp (ha h (right_mem_Icc.mpr hh)),
    fun h1 t ht ↦ sub_nonneg.mpr (ht.2.trans h1)⟩

theorem held_fails : ¬ D.Physical held := by
  intro h
  exact (by norm_num [held] : held.T ≤ 1 → False)
    ((physical_limit D.time.le).mp (h.safe ()))

/-- Strict feasibility of all hard rows along a zero-cost global optimizer,
with a unique point optimizer at every time, does not certify the first hold. -/
theorem counterexample174 :
    P.IsOptimal 0 plan ∧ D.PhysicalOptimum plan ∧
    (∀ j, P.sys.HasRelativeDegreeOn (P.hardBarrier j) P.X (rows.order j)) ∧
    Differentiable ℝ C.target ∧ D.w = 0 ∧
    D.JointOptimal C plan 0 ∧ D.jointCost C plan 0 = 0 ∧
    (∀ t ∈ Icc P.t₀ plan.T, ∀ j, 0 < P.hardValue rows j t (plan.x t) (plan.u t)) ∧
    (∀ t ∈ Icc P.t₀ plan.T, ∀ z, (D.ocbf C t (plan.x t)).IsOptimal z ↔ z = (plan.u t, 0)) ∧
    (∀ z, (D.ocbf C 0 1).IsOptimal z ↔ z = (-1, 0)) ∧ D.Execution held ∧
    (∀ t ∈ Icc P.t₀ held.T, held.u t = -1 ∧ held.u t ∈ P.sys.inputs ∧
      held.x t ∈ P.states.inputs) ∧
    (∀ t ∈ Icc P.t₀ held.T, (D.ocbf C t (held.x t)).IsFeasible) ∧
    (5 / 4 : ℝ) ∈ Ioo P.t₀ held.T ∧ P.b () (held.x (5 / 4)) = -1 / 4 ∧
    P.b () (held.x held.T) = -1 / 2 ∧ ¬ D.Physical held :=
  ⟨planning_optimal, physical_optimal, degree, target_regular, rfl, joint.1, joint.2,
    strict, point_unique, first_unique, held_execution,
    fun t ht ↦ ⟨rfl, held_boxes t ht⟩, reoptimization_possible,
    by norm_num [P, held], by norm_num [P, held], by norm_num [P, held], held_fails⟩

/-- Direct (8.33)–(8.34) sign check against the three scalar inequalities. -/
theorem row_check (t x u : ℝ) (j : HardRow Unit Unit) :
    u ∈ (Tracking.hardRow P C t x j).inputs ↔ 0 ≤ signedRow j x u := by
  rw [Tracking.hardRow_iff]
  change _ * 0 ≤ P.hardValue rows j t x u ↔ _
  rw [mul_zero, computed]

/-- Every competitor meets the physical rows, even without assuming
state-box membership a priori. -/
theorem every_physical (p : Plan ℝ ℝ) (δ : ℝ → ℝ) (hp : D.ValidJoint C p δ) :
    D.Physical p := by
  have hc : P.HardChainOn rows p := by
    constructor
    · intro j
      apply ControlAffineSystem.mem_hocbfRegion_iff.mpr
      rw [order]
      intro i hi
      obtain rfl : i = 0 := by omega
      exact (P.hardBarrier_iff _).mpr ⟨fun _ ↦ by norm_num [P],
        InputBox.mem_scalar.mpr (by norm_num [P])⟩ j
    · intro j i hi t _
      rw [order] at hi
      obtain rfl : i = 0 := by omega
      exact ((P.hardBarrier_differentiable j).comp differentiable_snd) _
    · intro j i hi
      rw [order] at hi
      omega
    · intro j i _ r hr
      exact mul_nonpos_of_nonneg_of_nonpos (rows.positive j i).le hr.le
  refine hp.1.physical hc ?_ (fun _ _ ↦ (norm_zero : ‖(0 : ℝ)‖ = 0).le)
  intro j i hi
  change i + 1 < rows.order j at hi
  rw [order] at hi
  omega

theorem reference_valid : D.ValidJoint C plan 0 :=
  ⟨⟨execution, planning.domain, point_feasible⟩, physical_optimal.2.1,
    intervalIntegrable_const (c := (0 : ℝ) ^ 2)⟩

theorem physical_transfer : D.JointOptimal C plan 0 :=
  physical_optimal.joint_of_zero reference_valid.1 every_physical

/-- Point minima also transfer by direct comparison because they are zero. -/
theorem point_transfer : D.JointOptimal C plan 0 := by
  apply reference_valid.optimal_of_pointwise (fun t ht ↦ (point_unique t ht _).mpr rfl)
  intro q η _ t ht
  refine ⟨(plan.u t, 0), point_feasible t ht, ?_⟩
  rw [Tracking.ocbf_cost, Tracking.ocbf_cost, show D.reference t (plan.x t) = plan.u t by rfl]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero]
  exact add_nonneg (sq_nonneg _) (mul_nonneg C.nonneg (sq_nonneg _))

/-- A cost comparison alone says nothing about feasibility of the held plan. -/
theorem cost_without_feasibility (η : ℝ → ℝ) :
    ¬ D.ValidJoint C held η ∧ D.jointCost C plan 0 ≤ D.jointCost C held η := by
  refine ⟨fun hv ↦ held_fails (every_physical _ _ hv), ?_⟩
  rw [joint.2]
  exact D.jointCost_nonneg C held η

end

end Counterexamples.OCBFHold
