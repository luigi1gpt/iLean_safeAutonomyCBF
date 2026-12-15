module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A unique optimal feedback can sustain the full residual tracking error

The system has both CBF and CLF certificates on the same input box. A zero-slack
decision satisfies both hard inequalities at every safe state. The optimal
decision nevertheless cancels the drift at every such state.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace OptimalRelaxationCounterexample

noncomputable section

/-- Clip the cubic outside the safe set so the hard CLF input stays admissible. -/
def r (z : ℝ) := max 0 (min z 1)
def offset (z : ℝ) := r z + 4 * r z ^ 3
def drift (z : ℝ) := -z + offset z

theorem drift_regular : LocallyLipschitz drift := by
  have hr : LocallyLipschitz r :=
    ((LipschitzWith.id.min_const 1).const_max 0).locallyLipschitz
  have hp : ContDiff ℝ 1 (fun z : ℝ ↦ z + 4 * z ^ 3) :=
    contDiff_id.add (contDiff_const.mul (contDiff_id.pow 3))
  exact LipschitzWith.id.neg.locallyLipschitz.add (hp.locallyLipschitz.comp hr)

def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-5) 5
  sys := { integrator with
    f := drift
    drift_lip := drift_regular
    inputs := (InputBox.scalar (-5) 5).inputs
    closed_inputs := (InputBox.scalar (-5) 5).isClosed_inputs }
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 0
  running := fun s ↦ s ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := fun z ↦ z * (1 - z)
  smooth := contDiff_id.mul (contDiff_const.sub contDiff_id)

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

def k (p : ℝ × ℝ) := -drift p.2
def slack (p : ℝ × ℝ) := 2 * p.2 ^ 2
def x (_ : ℝ) : ℝ := 1

theorem regular : LocallyLipschitz k :=
  drift_regular.neg.comp LipschitzWith.prod_snd.locallyLipschitz

theorem compact : IsCompact P.box.inputs := InputBox.isCompact_scalar (-5) 5

theorem safe_iff {z : ℝ} : z ∈ safeSet P.b ↔ z ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ z * (1 - z) ↔ 0 ≤ z ∧ z ≤ 1
  rw [mul_nonneg_iff, sub_nonneg]
  exact ⟨fun h ↦ h.elim id (fun h' ↦ by linarith [h'.1, h'.2]), Or.inl⟩

theorem safe_drift {z : ℝ} (hz : z ∈ safeSet P.b) : drift z = 4 * z ^ 3 := by
  obtain ⟨hl, hu⟩ := safe_iff.mp hz
  rw [drift, offset, r, min_eq_left hu, max_eq_right hl, ← add_assoc, neg_add_cancel, zero_add]

theorem V_eq : D.V = quadratic := by
  funext z
  change (z - 0) * (z - 0) = z ^ 2
  rw [sub_zero, sq]

theorem clf_row (z u : ℝ) :
    P.sys.clfValue D.V D.ε z u = (z + z) * (drift z + u) + 2 * z ^ 2 := by
  rw [V_eq, ← quadratic_value]
  change fderiv ℝ quadratic z (drift z) + fderiv ℝ quadratic z u + 2 * quadratic z =
    fderiv ℝ quadratic z 0 + fderiv ℝ quadratic z (drift z + u) + 2 * quadratic z
  rw [map_zero, zero_add, map_add]

private theorem derivative_b (z : ℝ) : HasDerivAt P.b ((1 - z) - z) z := by
  simpa [P, Pi.mul_def, sub_eq_add_neg] using
    (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)

theorem cbf_row (z u : ℝ) :
    P.sys.cbfValue P.b D.α z u = (drift z + u) * ((1 - z) - z) + z * (1 - z) := by
  change fderiv ℝ P.b z (drift z) + fderiv ℝ P.b z u + z * (1 - z) = _
  rw [← map_add, (derivative_b z).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
  rfl

theorem hard_input (z : ℝ) : -offset z ∈ P.sys.inputs := by
  have hl : 0 ≤ r z := le_max_left _ _
  have hu : r z ≤ 1 := max_le zero_le_one (min_le_right _ _)
  apply InputBox.mem_scalar.mpr
  unfold offset
  constructor <;> linarith [pow_nonneg hl 3, pow_le_one₀ (n := 3) hl hu]

/-- This input gives the velocity -z at every state. -/
theorem hard_residual (z : ℝ) : P.sys.clfValue D.V D.ε z (-offset z) = 0 := by
  rw [clf_row, drift]
  linarith

theorem clf : P.sys.IsCLFWith D.V 1 1 2 := by
  refine ⟨D.contDiff_V, zero_lt_one, zero_lt_one, zero_lt_two, ?_, ?_, ?_⟩
  · intro z
    simp [V_eq, quadratic, Real.norm_eq_abs, sq_abs]
  · intro z
    simp [V_eq, quadratic, Real.norm_eq_abs, sq_abs]
  · intro z
    exact iInf_le_of_le (⟨_, hard_input z⟩ : P.sys.inputs)
      (EReal.coe_nonpos.mpr (hard_residual z).le)

/-- Even the unrelaxed constraints are simultaneously feasible. -/
theorem hard_feasible (z : ℝ) : (D.pointwise z).Feasible (-offset z, 0) := by
  refine ⟨⟨hard_input z, ?_⟩, (hard_residual z).le⟩
  rw [cbf_row, drift]
  linarith [sq_nonneg z]

theorem cbf : P.sys.IsCBFWith P.b D.α := by
  refine ⟨P.smooth, D.classK, ?_, ?_⟩
  · intro z _
    have hu := (hard_feasible z).1
    exact le_iSup_of_le (⟨_, hu.1⟩ : P.sys.inputs) (EReal.coe_nonneg.mpr hu.2)
  · intro z hz h
    have hg := DFunLike.congr_fun h 1
    change fderiv ℝ P.b z 1 = 0 at hg
    rw [(derivative_b z).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hg
    change z * (1 - z) = 0 at hz
    rcases mul_eq_zero.mp hz with h₁ | h₁ <;> linarith

theorem bounded (t z : ℝ) (hz : z ∈ safeSet P.b) :
    0 ≤ slack (t, z) ∧ slack (t, z) ≤ 2 := by
  obtain ⟨hl, hu⟩ := safe_iff.mp hz
  refine ⟨mul_nonneg zero_le_two (sq_nonneg _), ?_⟩
  exact mul_le_of_le_one_right zero_le_two (by simpa using (sq_le_sq₀ hl zero_le_one).mpr hu)

theorem feasible : D.FeasibleFeedback k slack := by
  intro t _ z hz
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply InputBox.mem_scalar.mpr
    change -5 ≤ -drift z ∧ -drift z ≤ 5
    rw [safe_drift hz]
    obtain ⟨hl, hu⟩ := safe_iff.mp hz
    constructor <;> linarith [pow_nonneg hl 3, pow_le_one₀ (n := 3) hl hu]
  · change 0 ≤ P.sys.cbfValue P.b D.α z (-drift z)
    rw [cbf_row, add_neg_cancel, zero_mul, zero_add]
    exact hz
  · change P.sys.clfValue D.V D.ε z (-drift z) ≤ 2 * z ^ 2
    rw [clf_row, add_neg_cancel, mul_zero, zero_add]

private theorem cost (z u δ : ℝ) :
    (D.pointwise z).cost (u, δ) = u ^ 2 + δ ^ 2 := by
  change ‖u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

/-- The cost gap is the sum of two squares and 4z² times the CLF row margin. -/
theorem optimal : D.OptimalFeedback k slack := by
  intro t ht z hz
  refine ⟨feasible t ht z hz, ?_⟩
  rintro ⟨u, d⟩ hu
  have hl : P.sys.clfValue D.V D.ε z u ≤ d := hu.2
  rw [clf_row, safe_drift hz] at hl
  rw [cost, cost, k, slack]
  change (-drift z) ^ 2 + (2 * z ^ 2) ^ 2 ≤ u ^ 2 + d ^ 2
  rw [safe_drift hz]
  linarith [sq_nonneg (u + 4 * z ^ 3), sq_nonneg (d - 2 * z ^ 2),
    mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hl)]

theorem unique (t : ℝ) (ht : 0 ≤ t) (z : ℝ) (hz : z ∈ safeSet P.b)
    {y : ℝ × ℝ} (hy : (D.pointwise z).IsOptimal y) : y = (k (t, z), slack (t, z)) := by
  have hu := D.pointwise_hasUniqueOptimum z compact ⟨_, (optimal t ht z hz).1⟩
    zero_lt_one (fun _ ↦ rfl)
  exact ExistsUnique.unique hu hy (optimal t ht z hz)

theorem complete : IsForwardComplete (P.sys.closedLoop k) := by
  intro z
  refine ⟨fun _ ↦ z, ?_, rfl⟩
  intro t _
  change HasDerivWithinAt (fun _ : ℝ ↦ z) (drift z + -drift z) (Ici 0) t
  rw [add_neg_cancel]
  exact hasDerivWithinAt_const _ _ _

theorem stationary : IsSolution (P.sys.closedLoop k) x := by
  intro t _
  change HasDerivWithinAt x (drift 1 + -drift 1) (Ici 0) t
  rw [add_neg_cancel]
  exact hasDerivWithinAt_const _ _ _

theorem persistent_error :
    (∀ t ≥ 0, slack (t, x t) = 2 ∧
      ‖x t - P.target‖ = Real.sqrt (2 / (D.ε * 1))) ∧
    ¬ Tendsto x atTop (nhds P.target) := by
  constructor
  · intro t _
    change 2 * (1 : ℝ) ^ 2 = 2 ∧ ‖(1 : ℝ) - 0‖ = Real.sqrt (2 / (2 * 1))
    norm_num
  · intro h
    exact one_ne_zero (tendsto_nhds_unique (show Tendsto x atTop (nhds 1) from
      tendsto_const_nhds) h)

/-- At the same initial point, the optimizer prefers positive slack. -/
theorem initial_comparison :
    (D.pointwise 1).Feasible (-5, 0) ∧ (D.pointwise 1).cost (-5, 0) = 25 ∧
    (D.pointwise 1).IsOptimal (-4, 2) ∧ (D.pointwise 1).cost (-4, 2) = 20 := by
  have hs : (1 : ℝ) ∈ safeSet P.b := safe_iff.mpr ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hard_feasible 1 using 2
    norm_num [offset, r]
  · norm_num [cost]
  · convert optimal 0 le_rfl 1 hs using 2 <;> norm_num [k, slack, drift, offset, r]
  · norm_num [cost]

/-- A different admissible feedback starts at the same point and converges safely. -/
theorem hard_solution :
    IsSolution (P.sys.closedLoop (fun p ↦ -offset p.2)) (fun t ↦ Real.exp (-t)) ∧
    Real.exp (-0) = P.initial ∧ (∀ t ≥ 0, Real.exp (-t) ∈ safeSet P.b) ∧
    Tendsto (fun t ↦ Real.exp (-t)) atTop (nhds P.target) := by
  have hx : IsSolution (P.sys.closedLoop (fun p ↦ -offset p.2)) (fun t ↦ Real.exp (-t)) := by
    intro t _
    change HasDerivWithinAt (fun t ↦ Real.exp (-t))
      (-Real.exp (-t) + offset (Real.exp (-t)) + -offset (Real.exp (-t))) (Ici 0) t
    rw [add_assoc, add_neg_cancel, add_zero]
    simpa using ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt (s := Ici 0)
  refine ⟨hx, ?_, ?_, ?_⟩
  · change Real.exp (-0) = 1
    simp
  · intro t ht
    exact safe_iff.mpr ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  · have hs := clf.exponentiallyStable (t₀ := 0) (k := fun p ↦ -offset p.2)
      (fun _ _ z ↦ ⟨hard_input z, (hard_residual z).le⟩)
    exact hs.tendsto_zero hx

theorem optimal_not_convergent :
    P.sys.IsCBFWith P.b D.α ∧ P.sys.IsCLFWith D.V 1 1 2 ∧ P.target ∈ safeSet P.b ∧
    LocallyLipschitz k ∧ D.OptimalFeedback k slack ∧
    (∀ t ≥ 0, ∀ z ∈ safeSet P.b, 0 ≤ slack (t, z) ∧ slack (t, z) ≤ 2) ∧
    IsForwardInvariant (P.sys.closedLoop k) (safeSet P.b) ∧ IsForwardComplete (P.sys.closedLoop k) ∧
    IsSolution (P.sys.closedLoop k) x ∧ x 0 ∈ safeSet P.b ∧ ¬ Tendsto x atTop (nhds P.target) :=
  ⟨cbf, clf, safe_iff.mpr ⟨le_rfl, zero_le_one⟩, regular, optimal, fun t _ ↦ bounded t,
    optimal.feasible.forwardInvariant cbf regular, complete, stationary,
    safe_iff.mpr ⟨zero_le_one, le_rfl⟩, persistent_error.2⟩

/-! ## Comparing the same two paths on the horizon [0, 1] -/

/-- Actual time signals of the unique pointwise optimizer along its solution. -/
def u (t : ℝ) := k (t, x t)
def δ (t : ℝ) := slack (t, x t)

/-- Actual time signals of the competing zero-slack feedback. -/
def y (t : ℝ) := Real.exp (-t)
def v (t : ℝ) := -offset (y t)

private theorem feasible_on_horizon {z w d : ℝ → ℝ}
    (h₀ : z 0 = P.initial) (hs : IsSolution (P.sys.closedLoop fun p ↦ w p.1) z)
    (h : ∀ t ≥ 0, (D.pointwise (z t)).Feasible (w t, d t)) :
    P.Feasible z w ∧ D.Feasible z w d := by
  have hd : D.Feasible z w d :=
    ⟨⟨h₀, IsSolutionOn.mono (T := Ici 0) hs Icc_subset_Ici_self,
      fun t ht ↦ (h t ht.1).1.1⟩, fun t ht ↦ (h t ht.1).1.2, fun t ht ↦ (h t ht.1).2⟩
  exact ⟨hd.toOCP (safe_iff.mpr ⟨zero_le_one, le_rfl⟩) (fun _ hr ↦ hr.le), hd⟩

theorem stationary_feasible : P.Feasible x u ∧ D.Feasible x u δ :=
  feasible_on_horizon rfl stationary fun t ht ↦
    feasible t ht (x t) (safe_iff.mpr ⟨zero_le_one, le_rfl⟩)

theorem decaying_feasible : P.Feasible y v ∧ D.Feasible y v 0 :=
  feasible_on_horizon hard_solution.2.1 hard_solution.1 fun t _ ↦ hard_feasible (y t)

theorem stationary_integrable : P.CostIntegrable u ∧ D.CostIntegrable u δ := by
  constructor
  · change IntervalIntegrable (fun _ ↦ P.running ‖u 0‖) MeasureTheory.volume 0 P.T
    exact intervalIntegrable_const
  · change IntervalIntegrable (fun _ ↦ P.running ‖u 0‖ + P.weight * δ 0 ^ 2)
      MeasureTheory.volume 0 P.T
    exact intervalIntegrable_const

theorem stationary_costs : P.cost x u = 17 ∧ D.cost u δ = 20 := by
  norm_num [OCP.cost, OCP.CBFData.cost, P, x, u, δ, k, slack, drift, offset, r,
    Real.norm_eq_abs, intervalIntegral.integral_const]

def effort (t : ℝ) := (Real.exp (-t) + 4 * Real.exp (-t) ^ 3) ^ 2

def A : ℝ := ∫ t in (0 : ℝ)..1, effort t

theorem effort_continuous : Continuous effort := by
  have h := continuous_id'.neg.rexp
  exact (h.add (continuous_const.mul (h.pow 3))).pow 2

theorem A_eq :
    A = (1 - Real.exp (-2)) / 2 + 2 * (1 - Real.exp (-4)) + (8 / 3) * (1 - Real.exp (-6)) := by
  let F := fun t : ℝ ↦ (-1 / 2) * Real.exp (2 * -t) - 2 * Real.exp (4 * -t) -
    (8 / 3) * Real.exp (6 * -t)
  have hF (t : ℝ) : HasDerivAt F (effort t) t := by
    have he (n : ℝ) := ((hasDerivAt_id' t).neg.const_mul n).exp
    convert (((he 2).const_mul (-1 / 2)).sub ((he 4).const_mul 2)).sub
      ((he 6).const_mul (8 / 3)) using 1
    have he₂ := Real.exp_natCast_mul 2 (-t)
    have he₄ := Real.exp_natCast_mul 4 (-t)
    have he₆ := Real.exp_natCast_mul 6 (-t)
    norm_num only [Nat.cast_ofNat] at he₂ he₄ he₆
    simp only [effort, Pi.neg_apply, he₂, he₄, he₆]
    ring
  suffices A = F 1 - F 0 by
    rw [this]
    norm_num only [F, neg_zero, mul_zero, Real.exp_zero, mul_neg_one]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (effort_continuous.intervalIntegrable _ _)

theorem A_lt : A < 31 / 6 := by
  rw [A_eq]
  linarith [Real.exp_pos (-2), Real.exp_pos (-4), Real.exp_pos (-6)]

/-- Clipping is inactive on the integration interval, including both endpoints. -/
theorem running_eq : EqOn (fun t ↦ P.running ‖v t‖) effort (uIcc 0 P.T) := by
  rw [uIcc_of_le P.T_pos.le]
  intro t ht
  have hz : y t ∈ Icc (0 : ℝ) 1 := safe_iff.mp (hard_solution.2.2.1 t ht.1)
  change ‖-offset (y t)‖ ^ 2 = (y t + 4 * y t ^ 3) ^ 2
  rw [norm_neg, Real.norm_eq_abs, sq_abs, offset, r, min_eq_left hz.2, max_eq_right hz.1]

theorem decaying_integrable : P.CostIntegrable v ∧ D.CostIntegrable v 0 := by
  have hv : P.CostIntegrable v :=
    (effort_continuous.intervalIntegrable 0 P.T).congr (running_eq.symm.mono uIoc_subset_uIcc)
  exact ⟨hv, by simpa [OCP.CBFData.CostIntegrable, OCP.CostIntegrable] using hv⟩

theorem decaying_costs : P.cost y v = A + Real.exp (-2) ∧ D.cost v 0 = A := by
  have hA : (∫ t in (0 : ℝ)..P.T, P.running ‖v t‖) = A :=
    intervalIntegral.integral_congr running_eq
  constructor
  · rw [OCP.cost, hA]
    change A + 1 * ‖Real.exp (-1) - 0‖ ^ 2 = _
    rw [sub_zero, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add]
    norm_num
  · simpa [OCP.CBFData.cost] using hA

/-- The terminal penalty in (2.17) contributes exp(-2) on the competing path. -/
theorem ocp_cost_gap : P.cost y v < 37 / 6 ∧ P.cost y v < P.cost x u := by
  rw [stationary_costs.1, decaying_costs.1]
  have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  constructor <;> linarith [A_lt]

/-- In (2.20) the competing slack is zero and there is no terminal penalty. -/
theorem cbf_cost_gap : D.cost v 0 < 31 / 6 ∧ D.cost v 0 < D.cost u δ := by
  rw [stationary_costs.2, decaying_costs.2]
  exact ⟨A_lt, A_lt.trans (by norm_num)⟩

/-- The unique pointwise minimizer generates an admissible, integrable pair of
signals. Neither finite-horizon objective is minimized along that solution. -/
theorem pointwise_not_horizon_optimal :
    D.OptimalFeedback k slack ∧
    (∀ t ≥ 0, ∀ w, (D.pointwise (x t)).IsOptimal w → w = (u t, δ t)) ∧
    P.Feasible x u ∧ P.CostIntegrable u ∧ ¬ P.IsOptimal x u ∧
    D.Feasible x u δ ∧ D.CostIntegrable u δ ∧ ¬ D.IsOptimal x u δ := by
  refine ⟨optimal, ?_, stationary_feasible.1, stationary_integrable.1, ?_,
    stationary_feasible.2, stationary_integrable.2, ?_⟩
  · exact fun t ht _ hw ↦ unique t ht (x t) (safe_iff.mpr ⟨zero_le_one, le_rfl⟩) hw
  · exact fun h ↦ ocp_cost_gap.2.not_ge (h.2.2 y v decaying_feasible.1 decaying_integrable.1)
  · exact fun h ↦ cbf_cost_gap.2.not_ge (h.2.2 y v 0 decaying_feasible.2 decaying_integrable.2)

end

end OptimalRelaxationCounterexample
