module

import ILeanSafeAutonomyCBF.Synthesis.OCBFContinuous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 175. Instantaneous optimality can lose over the horizon

The supplied plan is x* = −t, u* = −1. With w = 1, exact input tracking
keeps x = 0. The feedback reference agrees at x = x*, but the error
x² − t² has zero input coefficient along x = 0. This example permits
such cancellation, even though the physical output has degree one.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP

namespace Counterexamples.OCBFCost

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-3) 3).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar (-3) 3
  inputs_eq := rfl
  states := InputBox.scalar (-4) 4
  X := univ
  t₀ := 0
  initial := 0
  target := -1
  b _ x := x + 4
  smooth _ := contDiff_id.add contDiff_const
  C _ u _ := (u + 1) ^ 2
  nonneg _ _ _ := sq_nonneg _

def plan : Plan ℝ ℝ := ⟨1, fun t ↦ -t, fun _ ↦ -1⟩
def exactInput : Plan ℝ ℝ := ⟨1, fun _ ↦ 0, fun _ ↦ -1⟩
def exactState : Plan ℝ ℝ := ⟨1, fun t ↦ -t, fun _ ↦ -2⟩

def D : P.Tracking where
  plan := plan
  time := zero_lt_one
  w _ := 1
  high _ := P.hardInputs HardSpec.unitLinear 1

def F (z x : ℝ) : ℝ := x - x ^ 2 + z ^ 2
def R := D.stateTarget F
def L := ContinuousLinearMap.id ℝ ℝ

theorem consistent (x : ℝ) : F x x = x := by unfold F; ring

theorem degree : model.HasRelativeDegreeOn L univ 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun x _ ↦ L.differentiable x, ?_⟩
  intro x _ h
  have := DFunLike.congr_fun h 1
  norm_num [model, L, ControlAffineSystem.lieG] at this

theorem plan_ok : P.Feasible plan := by
  refine ⟨⟨zero_lt_one, by norm_num [P, plan], ?_, fun _ _ ↦
    InputBox.mem_scalar.mpr (by norm_num [plan]), fun _ _ ↦ mem_univ _, ?_, ?_⟩, rfl⟩
  · intro t _
    simpa [P, plan, ControlAffineSystem.closedLoop, model] using!
      (hasDerivAt_id' t).neg.hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    apply InputBox.mem_scalar.mpr
    change -4 ≤ -t ∧ -t ≤ 4
    constructor <;> linarith [ht.1, ht.2]
  · intro _ t ht
    change 0 ≤ -t + 4
    linarith [show t ≤ 1 from ht.2]

/-- The nominal reference also minimizes (8.1) at zero time price. -/
theorem plan_opt : P.IsOptimal 0 plan := by
  refine ⟨⟨plan_ok, intervalIntegrable_const (c := ((-1 : ℝ) + 1) ^ 2)⟩, fun q hq ↦ ?_⟩
  have hl : 0 ≤ P.effort q := intervalIntegral.integral_nonneg_of_forall hq.1.time.le
    (fun t ↦ P.nonneg (q.x t) (q.u t) t)
  have h0 : P.effort plan = 0 := by norm_num [FreeOCP.effort, P, plan]
  simpa only [FreeOCP.cost, h0, zero_mul, zero_add] using hl

theorem input_exec : D.Execution exactInput := by
  refine ⟨rfl, rfl, ?_⟩
  intro t _
  simpa [P, D, plan, model, exactInput, ControlAffineSystem.closedLoop, Tracking.field] using!
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ))

theorem state_exec : D.Execution exactState := by
  refine ⟨rfl, by norm_num [P, exactState], ?_⟩
  intro t _
  convert (hasDerivAt_id' t).neg.hasDerivWithinAt (s := Icc 0 1) using 1 <;>
    norm_num [P, D, model, exactState, ControlAffineSystem.closedLoop, Tracking.field]
  rfl

theorem hard (t x u : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) (hu : u ∈ Icc (-2 : ℝ) (-1)) :
    u ∈ P.hardInputs HardSpec.unitLinear 1 t x := by
  refine ⟨InputBox.mem_scalar.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun j ↦ ?_⟩
  rw [P.hardGradient_unitLinear, P.hardValue_unitLinear]
  have hid := hasFDerivAt_id (𝕜 := ℝ) x
  rcases j with _ | _ | _
  · change ‖fderiv ℝ (fun y : ℝ ↦ y + 4) x‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ y + 4) x (0 + u) + (x + 4)
    erw [(hid.add_const 4).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [hx.1, hu.1]
  · change ‖fderiv ℝ (fun y : ℝ ↦ 4 - y) x‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ 4 - y) x (0 + u) + (4 - x)
    erw [(hid.const_sub 4).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [hx.2, hu.2]
  · change ‖fderiv ℝ (fun y : ℝ ↦ y - -4) x‖ * 1 ≤
      fderiv ℝ (fun y : ℝ ↦ y - -4) x (0 + u) + (x - -4)
    erw [(hid.sub_const (-4)).fderiv]
    simp [ContinuousLinearMap.norm_id]
    linarith [hx.1, hu.1]

theorem input_hard (t : ℝ) : exactInput.u t ∈ P.hardInputs HardSpec.unitLinear 1 t
    (exactInput.x t) :=
  hard t 0 (-1) (by norm_num) (by norm_num)

theorem state_hard (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    exactState.u t ∈ P.hardInputs HardSpec.unitLinear 1 t (exactState.x t) :=
  hard t (-t) (-2) ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩ (by norm_num)

theorem input_safe : D.Physical exactInput :=
  input_exec.physical_of_unitLinear (M := fun _ ↦ 1) (fun _ ↦ by norm_num [P])
    (InputBox.mem_scalar.mpr (by norm_num [P])) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ by norm_num [D]) (fun t _ ↦ input_hard t)

theorem state_safe : D.Physical exactState :=
  state_exec.physical_of_unitLinear (M := fun _ ↦ 1) (fun _ ↦ by norm_num [P])
    (InputBox.mem_scalar.mpr (by norm_num [P])) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ by norm_num [D]) state_hard

theorem input_cost : D.cost exactInput = 0 := by
  norm_num [Tracking.cost, Tracking.error, Tracking.reference, P, D, plan, exactInput]

theorem state_cost : D.cost exactState = 1 := by
  norm_num [Tracking.cost, Tracking.error, Tracking.reference, P, D, plan, exactState,
    intervalIntegral.integral_const]

theorem physical_min : D.PhysicalOptimum exactInput :=
  ⟨input_safe, intervalIntegrable_const (c := ‖(-1 : ℝ) - -1‖ ^ 2),
    fun q _ _ ↦ input_cost.le.trans (D.cost_nonneg q)⟩

theorem smooth : Differentiable ℝ R := by
  change Differentiable ℝ (fun z : ℝ × ℝ ↦ z.2 - z.2 ^ 2 + (-z.1) ^ 2)
  fun_prop

theorem jet (t x v : ℝ) :
    fderiv ℝ R (t, x) (1, v) = v - 2 * x * v + 2 * t := by
  have hx := hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))
  have hd := (hx.sub (hx.pow 2)).add (ht.neg.pow 2)
  unfold R Tracking.stateTarget F
  change fderiv ℝ (fun z : ℝ × ℝ ↦ z.2 - z.2 ^ 2 + (-z.1) ^ 2) (t, x) (1, v) = _
  erw [hd.fderiv]
  simp

theorem nominal (t x u : ℝ) :
    MovingTarget.nominal model L R (t, x) u = 2 * x * u - 2 * t := by
  unfold MovingTarget.nominal
  rw [jet]
  simp [L, model]
  ring

theorem err (t x : ℝ) : MovingTarget.error L R (t, x) = x ^ 2 - t ^ 2 := by
  change x - (x - x ^ 2 + (-t) ^ 2) = _
  ring

theorem cancellation (t : ℝ) : MovingTarget.inputRow model L R (t, 0) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  have h := MovingTarget.nominal_affine model L R (t, 0) u
  rw [nominal, nominal] at h
  simpa using h.symm

def slack (t : ℝ) : ℝ := t ^ 4 + 4 * t ^ 3

theorem slack_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ slack t :=
  add_nonneg (pow_nonneg ht _) (mul_nonneg (by norm_num) (pow_nonneg ht _))

theorem slack_integrable : IntervalIntegrable (fun t ↦ slack t ^ 2) MeasureTheory.volume 0 1 := by
  have hc : Continuous slack := by unfold slack; fun_prop
  exact (hc.pow 2).intervalIntegrable _ _

theorem penalty : (∫ t in (0 : ℝ)..1, slack t ^ 2) = 214 / 63 := by
  let G : ℝ → ℝ := fun t ↦ t ^ 9 / 9 + t ^ 8 + 16 * t ^ 7 / 7
  have hd (t : ℝ) : HasDerivAt G (slack t ^ 2) t := by
    have he := hasDerivAt_id' t
    convert ((((he.pow 9).div_const 9).add (he.pow 8)).add
      (((he.pow 7).const_mul 16).div_const 7)) using 1
    unfold slack
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) slack_integrable]
  norm_num [G]

def C (M : ℝ) : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := L
  target := R
  rate := 1
  rate_pos := zero_lt_one
  weight := 1
  nonneg := zero_le_one
  hardBudget _ := M

theorem residual (M t u : ℝ) :
    (D.ocbf (C M) t 0).residual u = slack t := by
  rw [Tracking.ocbf_residual]
  change 2 * MovingTarget.error L R (t, 0) * MovingTarget.nominal model L R (t, 0) u +
    1 * MovingTarget.error L R (t, 0) ^ 2 + 2 * |MovingTarget.error L R (t, 0)| * 0 = _
  rw [nominal, err]
  unfold slack
  ring

theorem input_rows {M : ℝ} (hM : M ≤ 1) (t : ℝ) :
    (D.ocbf (C M) t (exactInput.x t)).Feasible (exactInput.u t, slack t) := by
  refine ⟨?_, (residual M t (-1)).le⟩
  rw [Tracking.ocbf_hard]
  exact P.hardInputs_antitone HardSpec.unitLinear t _ hM (input_hard t)

theorem state_rows {M : ℝ} (hM : M ≤ 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (D.ocbf (C M) t (exactState.x t)).Feasible (exactState.u t, 0) := by
  rw [Tracking.ocbf_feasible_iff]
  refine ⟨P.hardInputs_antitone HardSpec.unitLinear t _ hM (state_hard t ht), ?_⟩
  have hy : MovingTarget.error L R (t, -t) = 0 := by rw [err]; ring
  simp [C, exactState, Tracking.softInputs, hy]

theorem point_cost (M t u δ : ℝ) :
    (D.ocbf (C M) t 0).cost (u, δ) = (u + 1) ^ 2 + δ ^ 2 := by
  rw [Tracking.ocbf_cost]
  change ‖u - -1‖ ^ 2 + 1 * δ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, sub_neg_eq_add, one_mul]

theorem unique {M : ℝ} (hM : M ≤ 1) (t : ℝ) (ht : 0 ≤ t) (z : ℝ × ℝ) :
    (D.ocbf (C M) t (exactInput.x t)).IsOptimal z ↔ z = (exactInput.u t, slack t) := by
  have h0 := slack_nonneg t ht
  have hc := input_rows hM t
  change (D.ocbf (C M) t 0).Feasible (-1, slack t) at hc
  change (D.ocbf (C M) t 0).IsOptimal z ↔ z = (-1, slack t)
  have bound (u d : ℝ) (h : (D.ocbf (C M) t 0).Feasible (u, d)) : slack t ≤ d :=
    (residual M t u).ge.trans h.2
  rcases z with ⟨u, d⟩
  constructor
  · intro h
    have hle := h.2 _ hc
    rw [point_cost, point_cost] at hle
    have hd := bound _ _ h.1
    have hs := pow_le_pow_left₀ h0 hd 2
    have hu : (u + 1) ^ 2 = 0 := by nlinarith
    have he : d ^ 2 ≤ slack t ^ 2 := by nlinarith
    exact Prod.ext (by linarith [sq_eq_zero_iff.mp hu])
      (le_antisymm ((sq_le_sq₀ (h0.trans hd) h0).mp he) hd)
  · rintro h
    rw [h]
    refine ⟨hc, ?_⟩
    rintro ⟨v, e⟩ hv
    rw [point_cost, point_cost]
    nlinarith [pow_le_pow_left₀ h0 (bound v e hv) 2]

theorem input_valid {M : ℝ} (hM : M ≤ 1) : D.ValidJoint (C M) exactInput slack :=
  ⟨⟨input_exec, input_safe.domain, fun t _ ↦ input_rows hM t⟩,
    physical_min.2.1, slack_integrable⟩

theorem state_valid {M : ℝ} (hM : M ≤ 1) : D.ValidJoint (C M) exactState 0 :=
  ⟨⟨state_exec, state_safe.domain, state_rows hM⟩,
    intervalIntegrable_const (c := ‖(-2 : ℝ) - -1‖ ^ 2),
    intervalIntegrable_const (c := (0 : ℝ) ^ 2)⟩

theorem input_joint {M : ℝ} (hM : M ≤ 1) :
    D.jointCost (C M) exactInput slack = 214 / 63 := by
  rw [(input_valid hM).cost_split, input_cost, zero_add]
  exact (one_mul _).trans penalty

theorem state_joint {M : ℝ} (hM : M ≤ 1) : D.jointCost (C M) exactState 0 = 1 := by
  rw [(state_valid hM).cost_split, state_cost]
  simp

/-- Every admissible slack has at least the same penalty along x = 0. -/
theorem lower_bound {M : ℝ} {δ : ℝ → ℝ} (h : D.ValidJoint (C M) exactInput δ) :
    214 / 63 ≤ D.jointCost (C M) exactInput δ := by
  rw [h.cost_split, input_cost, zero_add]
  change 214 / 63 ≤ 1 * ∫ t in (0 : ℝ)..1, δ t ^ 2
  rw [one_mul, ← penalty]
  refine intervalIntegral.integral_mono_on zero_le_one slack_integrable h.2.2 ?_
  intro t ht
  have hd : slack t ≤ δ t := (residual M t (-1)).ge.trans (h.1.rows t ht).2
  exact pow_le_pow_left₀ (slack_nonneg t ht.1) hd 2

theorem no_joint_optimum {M : ℝ} (hM : M ≤ 1) (δ : ℝ → ℝ) :
    ¬ D.JointOptimal (C M) exactInput δ := by
  intro h
  have he := (h.1.optimal_iff.mp h) exactState 0 (state_valid hM)
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, sub_zero, input_cost, state_cost] at he
  have hl := lower_bound h.1
  rw [h.1.cost_split, input_cost, zero_add] at hl
  exact (by norm_num : ¬ (214 : ℝ) / 63 ≤ 1) (hl.trans he)

/-- Counterexample 175 covers both nominal hard rows and the full disturbance
margin. It uses nominal soft rows. The input-perfect physical minimizer and
the state-perfect competitor meet all rows. The first solves every QP on
its own trajectory, but the second has the strictly lower joint cost. -/
theorem counterexample175 :
    P.IsOptimal 0 plan ∧ (∀ x, F x x = x) ∧ Differentiable ℝ R ∧
    model.HasRelativeDegreeOn L univ 1 ∧ (∀ t, MovingTarget.inputRow model L R (t, 0) = 0) ∧
    D.PhysicalOptimum exactInput ∧ D.Physical exactState ∧
    D.cost exactInput = 0 ∧ D.cost exactState = 1 ∧
    ∀ M ∈ Icc (0 : ℝ) 1,
      D.ValidJoint (C M) exactInput slack ∧ D.ValidJoint (C M) exactState 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, (D.ocbf (C M) t (exactInput.x t)).IsOptimal z ↔
        z = (exactInput.u t, slack t)) ∧
      D.jointCost (C M) exactInput slack = 214 / 63 ∧ D.jointCost (C M) exactState 0 = 1 ∧
      ∀ δ, ¬ D.JointOptimal (C M) exactInput δ :=
  ⟨plan_opt, consistent, smooth, degree, cancellation, physical_min, state_safe, input_cost,
    state_cost, fun _ hM ↦ ⟨input_valid hM.2, state_valid hM.2, fun t ht ↦ unique hM.2 t ht.1,
      input_joint hM.2, state_joint hM.2, no_joint_optimum hM.2⟩⟩

end

end Counterexamples.OCBFCost
