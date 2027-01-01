module

import ILeanSafeAutonomyCBF.Synthesis.RecoveryCost
import ILeanSafeAutonomyCBF.Recovery.Deadline
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 176. The fastest admissible recovery never reaches zero

After a violation, restart x' = −x − 1 + u at −1 with u ∈ [0,1].
There is no further disturbance. Even the maximal command gives x = −exp(−t).
The supplied safe reference starts at 0, unlike the recovery execution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP MeasureTheory

namespace Counterexamples.Recovery

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f x := -x - 1
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.id.neg.sub (LipschitzWith.const (1 : ℝ))).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def planner : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  states := InputBox.scalar (-2) 2
  X := univ
  t₀ := 0
  initial := 0
  target := 0
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - 1) ^ 2
  nonneg _ _ _ := sq_nonneg _

def P : FreeOCP ℝ ℝ Unit Unit Unit := { planner with initial := -1 }

def j : HardRow Unit Unit := .inl ()
def refPlan (T : ℝ) : Plan ℝ ℝ := ⟨T, fun _ ↦ 0, fun _ ↦ 1⟩
def growth (t : ℝ) : ℝ := Real.exp (-t)
def path (T : ℝ) : Plan ℝ ℝ := ⟨T, fun t ↦ -growth t, fun _ ↦ 1⟩

def D {T : ℝ} (hT : 0 < T) : P.Tracking where
  plan := refPlan T
  time := hT
  high _ := P.hardInputs HardSpec.unitLinear 0

def C : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := ContinuousLinearMap.id ℝ ℝ
  target _ := 0
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one

theorem degree : P.sys.HasRelativeDegreeOn (P.b ()) P.X 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun x _ ↦ differentiableAt_id, ?_⟩
  intro x _ h
  have := DFunLike.congr_fun h 1
  norm_num [P, planner, model, ControlAffineSystem.lieG] at this

variable {T : ℝ}

theorem reference_feasible (hT : 0 < T) : planner.Feasible (refPlan T) := by
  refine ⟨⟨hT, rfl, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩,
    fun _ _ ↦ mem_univ _, fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [refPlan]),
    fun _ _ _ ↦ le_rfl⟩, rfl⟩
  intro t _
  simpa [planner, model, refPlan, ControlAffineSystem.closedLoop] using!
    (hasDerivWithinAt_const t (Icc (0 : ℝ) T) (0 : ℝ))

theorem reference_optimal (hT : 0 < T) : planner.IsOptimal 0 (refPlan T) := by
  refine ⟨⟨reference_feasible hT, intervalIntegrable_const (c := ((1 : ℝ) - 1) ^ 2)⟩,
    fun q hq ↦ ?_⟩
  have hz : planner.cost 0 (refPlan T) = 0 := by simp [cost, effort, planner, refPlan]
  rw [hz, cost, zero_mul, zero_add]
  exact intervalIntegral.integral_nonneg_of_forall hq.1.time.le fun t ↦ planner.nonneg _ _ t

theorem deriv (T t : ℝ) : HasDerivAt (path T).x (growth t) t := by
  simpa [path, growth] using! ((hasDerivAt_id' t).neg.exp.neg)

theorem strict (T : ℝ) : StrictMono (path T).x := by
  intro s t hst
  exact neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hst))

theorem negative (T t : ℝ) : (path T).x t < 0 := neg_lt_zero.mpr (Real.exp_pos _)

theorem solution (hT : 0 < T) : (D hT).Execution (path T) := by
  refine ⟨rfl, by norm_num [path, growth, P, planner], ?_⟩
  intro t _
  simpa [P, planner, model, path, D, Tracking.field, ControlAffineSystem.closedLoop] using!
    (deriv T t).hasDerivWithinAt (s := Icc 0 T)

/-- The entire reachable set is strictly below zero, even for competitors
not subject to the recovery, tracking or state constraints. -/
theorem envelope {hT : 0 < T} {q : Plan ℝ ℝ} (hq : (D hT).Execution q)
    (hu : ∀ t ∈ Icc 0 T, q.u t ∈ P.sys.inputs) {t : ℝ} (ht : t ∈ Icc 0 T) :
    q.x t ≤ (path T).x t := by
  have hqT : q.T = T := hq.horizon
  let w := fun s ↦ Real.exp s * q.x s
  let g := fun s ↦ Real.exp s * (q.u s - 1)
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt w (g s) (Icc 0 T) s := by
    have hx := hq.solution
    rw [hqT] at hx
    have he : HasDerivWithinAt q.x (-q.x s - 1 + q.u s) (Icc 0 T) s := by
      simpa [P, planner, model, D, Tracking.field, ControlAffineSystem.closedLoop] using! hx s hs
    convert (Real.hasDerivAt_exp s).hasDerivWithinAt.mul he using 1
    unfold g
    ring
  have hanti : AntitoneOn w (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
      (fun s hs ↦ (hd s hs).continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (InputBox.mem_scalar.mp (hu s (interior_subset hs))).2))
  have h := hanti (left_mem_Icc.mpr hT.le) ht ht.1
  have h0 : q.x 0 = -1 := hq.start
  have hp : Real.exp t * (path T).x t = -1 := by simp [path, growth, Real.exp_neg]
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  rw [hp]
  simpa [w, h0] using h

theorem cannot_reach {hT : 0 < T} {q : Plan ℝ ℝ} (hq : (D hT).Execution q)
    (hu : ∀ t ∈ Icc 0 T, q.u t ∈ P.sys.inputs) :
    ¬ ∃ t ∈ Icc 0 T, 0 ≤ P.b () (q.x t) := by
  rintro ⟨t, ht, h⟩
  exact (lt_of_le_of_lt (envelope hq hu ht) (negative T t)).not_ge h

theorem state_box (T t : ℝ) (ht : 0 ≤ t) : (path T).x t ∈ P.states.inputs := by
  have h : growth t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  apply InputBox.mem_scalar.mpr
  change -2 ≤ -growth t ∧ -growth t ≤ 2
  constructor <;> linarith [show 0 < growth t from Real.exp_pos _]

theorem remaining (t x : ℝ) (i : HardRow Unit Unit) (hi : i ≠ j) :
    (1 : ℝ) ∈ (Tracking.hardRow P C t x i).inputs := by
  rw [Tracking.hardRow_iff]
  change _ * 0 ≤ P.hardValue HardSpec.unitLinear i t x 1
  rw [mul_zero, hardValue_unitLinear]
  have hd := hasFDerivAt_id (𝕜 := ℝ) x
  rcases i with ⟨⟩ | _ | _
  · exact (hi rfl).elim
  · change 0 ≤ fderiv ℝ (fun y : ℝ ↦ 2 - y) x (-x - 1 + 1) + (2 - x)
    erw [(hd.const_sub 2).fderiv]
    simp
  · change 0 ≤ fderiv ℝ (fun y : ℝ ↦ y - -2) x (-x - 1 + 1) + (x - -2)
    erw [(hd.sub_const (-2)).fderiv]
    simp

theorem residual (hT : 0 < T) (t x : ℝ) :
    ((D hT).ocbf C t x).residual 1 = -(x ^ 2) := by
  rw [Tracking.ocbf_residual]
  simp [MovingTarget.error, MovingTarget.nominal, C, P, planner, model]
  ring

theorem rate_eq (hT : 0 < T) (K t x u : ℝ) :
    ((D hT).recoveryQP C j K t x).rate u = -x - 1 + u := by
  change fderiv ℝ id x (-x - 1 + u) = _
  simp

theorem rate_path (hT : 0 < T) (K t : ℝ) :
    ((D hT).recoveryQP C j K t ((path T).x t)).rate 1 = growth t := by
  rw [rate_eq]
  simp [path]

theorem decision (hT : 0 < T) (K t : ℝ) :
    ((D hT).recoveryQP C j K t ((path T).x t)).Feasible ((1, 0), growth t) := by
  rw [Tracking.recovery_feasible_iff, residual, rate_path]
  exact ⟨⟨InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩, remaining t _⟩,
    neg_nonpos.mpr (sq_nonneg _), Real.exp_pos _, le_rfl⟩

theorem maximal {hT : 0 < T} {K t u δ c : ℝ}
    (hf : ((D hT).recoveryQP C j K t ((path T).x t)).Feasible ((u, δ), c)) :
    c ≤ growth t := by
  rw [Tracking.recovery_feasible_iff, rate_eq] at hf
  have hu : u ≤ 1 := (InputBox.mem_scalar.mp hf.1.1).2
  have he := hf.2.2.2
  simp only [path] at he
  linarith

theorem stage (hT : 0 < T) (K t x u δ c : ℝ) :
    ((D hT).recoveryQP C j K t x).cost ((u, δ), c) = (u - 1) ^ 2 + δ ^ 2 - K * c := by
  change ‖u - 1‖ ^ 2 + 1 * δ ^ 2 - K * c = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

theorem pointwise (hT : 0 < T) {K : ℝ} (hK : 0 < K) (t : ℝ) (z : (ℝ × ℝ) × ℝ) :
    ((D hT).recoveryQP C j K t ((path T).x t)).IsOptimal z ↔
      z = ((1, 0), growth t) := by
  rcases z with ⟨⟨u, δ⟩, c⟩
  constructor
  · intro ho
    have h := ho.2 _ (decision hT K t)
    rw [stage, stage] at h
    have hle := maximal ho.1
    have hk := mul_le_mul_of_nonneg_left hle hK.le
    have hs : (u - 1) ^ 2 = 0 := by linarith [sq_nonneg δ, sq_nonneg (u - 1)]
    have hd : δ ^ 2 = 0 := by linarith [sq_nonneg δ]
    have hc : c = growth t := mul_left_cancel₀ hK.ne' (by linarith)
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hs), sq_eq_zero_iff.mp hd, hc]
  · intro he
    rw [he]
    refine ⟨decision hT K t, ?_⟩
    rintro ⟨⟨v, d⟩, r⟩ hf
    rw [stage, stage]
    linarith [sq_nonneg (v - 1), sq_nonneg d, mul_le_mul_of_nonneg_left (maximal hf) hK.le]

theorem growth_integrable (T : ℝ) : IntervalIntegrable growth volume 0 T :=
  (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T

theorem accumulated (T : ℝ) : (∫ t in (0 : ℝ)..T, growth t) = 1 - growth T := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ deriv T t) (growth_integrable T)]
  simp [growth, path, sub_eq_add_neg, add_comm]

theorem valid (hT : 0 < T) (K : ℝ) : (D hT).ValidRecovery C j K (path T) 0 growth := by
  refine ⟨solution hT, fun _ _ ↦ mem_univ _, fun t _ ↦ decision hT K t,
    intervalIntegrable_const (c := ‖(1 : ℝ) - 1‖ ^ 2),
    intervalIntegrable_const (c := (0 : ℝ) ^ 2), growth_integrable T, ?_⟩
  change IntervalIntegrable (fun t ↦ ((D hT).recoveryQP C j K t ((path T).x t)).rate 1)
    volume 0 T
  simpa only [rate_path] using! (growth_integrable T)

theorem exact_cost (hT : 0 < T) : (D hT).jointCost C (path T) 0 = 0 := by
  simp [Tracking.jointCost, Tracking.reference, D, refPlan, path]

variable {hT : 0 < T} {K : ℝ} {q : Plan ℝ ℝ} {η r : ℝ → ℝ}

theorem evolution (h : (D hT).Execution q) :
    SafeAutonomyCBF.Recovery.Evolves q.x
      (fun t ↦ ((D hT).recoveryQP C j K t (q.x t)).rate (q.u t)) 0 T := by
  intro t ht
  simp only [rate_eq]
  have hqT : q.T = T := h.horizon
  have hx := h.solution
  rw [hqT] at hx
  simpa [P, planner, model, D, Tracking.field, ControlAffineSystem.closedLoop] using! hx t ht

theorem admissible (h : (D hT).ValidRecovery C j K q η r) :
    ∀ t ∈ Icc 0 T, q.u t ∈ P.sys.inputs := by
  intro t ht
  have hqT : q.T = T := h.execution.horizon
  have hr := h.rows
  rw [hqT] at hr
  exact (hr t ht).1.1.1

/-- Any reward integral is bounded by the displacement, and the maximum
displacement by the trajectory generated by the saturated command. -/
theorem budget (h : (D hT).ValidRecovery C j K q η r) :
    (∫ t in (0 : ℝ)..T, r t) ≤ ∫ t in (0 : ℝ)..T, growth t := by
  have h0 : q.x 0 = -1 := h.execution.start
  have hbound := envelope h.execution (admissible h) (right_mem_Icc.mpr hT.le)
  apply h.nominal_upper.trans
  change (∫ t in (0 : ℝ)..T, ((D hT).recoveryQP C j K t (q.x t)).rate (q.u t)) ≤ _
  rw [(evolution (K := K) h.execution).balance h.nominal (right_mem_Icc.mpr hT.le),
    accumulated, h0]
  change q.x T ≤ -growth T at hbound
  linarith

theorem deficit (h : (D hT).ValidRecovery C j K q η r) :
    (∫ t in (0 : ℝ)..T, r t) < 1 := by
  apply (budget h).trans_lt
  rw [accumulated]
  exact sub_lt_self _ (Real.exp_pos _)

theorem no_uniform_rate (h : (D hT).ValidRecovery C j K q η r) {ε : ℝ}
    (hε : 0 < ε) (hd : 1 / ε ≤ T) :
    ¬ ∀ t ∈ Icc 0 T, ε ≤ r t := by
  intro hr
  have hi := intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_const (c := ε)) h.growth hr
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  exact (deficit h).not_ge (((div_le_iff₀ hε).mp hd).trans hi)

theorem global (hT : 0 < T) (hK : 0 < K) :
    (D hT).RecoveryOptimal C j K (path T) 0 growth :=
  (valid hT K).optimal_of_max_growth hK (exact_cost hT) fun _ _ _ h ↦ budget h

theorem price (hT : 0 < T) (K : ℝ) :
    (D hT).recoveryCost C K (path T) 0 growth = -K * (1 - growth T) := by
  rw [Tracking.recoveryCost, exact_cost]
  change 0 - K * (∫ t in (0 : ℝ)..T, growth t) = _
  rw [accumulated]
  ring

theorem stage_integral (hT : 0 < T) (K : ℝ) :
    (∫ t in (0 : ℝ)..T,
      ((D hT).recoveryQP C j K t ((path T).x t)).cost ((1, 0), growth t)) =
        -K * (1 - growth T) :=
  (valid hT K).integral.symm.trans (price hT K)

theorem comparison (hK : 0 < K) (h : (D hT).ValidRecovery C j K q η r) :
    K * ((∫ t in (0 : ℝ)..T, r t) - (1 - growth T)) ≤ (D hT).jointCost C q η := by
  have hc := (valid hT K).optimal_iff_cost_gap.mp (global hT hK) q η r h
  rw [exact_cost, sub_zero] at hc
  rw [← accumulated]
  exact hc

/-- For every finite positive horizon and every positive reward coefficient,
the fastest decision is the unique point optimizer and its execution attains
the integral minimum. No admissible command can eliminate the violation. -/
theorem counterexample176 (hT : 0 < T) (hK : 0 < K) :
    planner.IsOptimal 0 (refPlan T) ∧
    P.sys.HasRelativeDegreeOn (P.b ()) P.X 1 ∧ P.initial = -1 ∧ (D hT).w = 0 ∧
    (D hT).ValidRecovery C j K (path T) 0 growth ∧
    StrictMono (path T).x ∧
    (∀ t ∈ Icc 0 T, (path T).x t ∈ P.states.inputs ∧ (path T).x t < 0 ∧
      HasDerivAt (path T).x (growth t) t ∧ 0 < growth t ∧
      (∀ u δ c, ((D hT).recoveryQP C j K t ((path T).x t)).Feasible ((u, δ), c) →
        c ≤ growth t) ∧
      ∀ z, ((D hT).recoveryQP C j K t ((path T).x t)).IsOptimal z ↔
        z = ((1, 0), growth t)) ∧
    (D hT).RecoveryOptimal C j K (path T) 0 growth ∧
    (D hT).recoveryCost C K (path T) 0 growth = -K * (1 - growth T) ∧
    (∫ t in (0 : ℝ)..T, growth t) = 1 - Real.exp (-T) ∧
    (∀ q η r, (D hT).ValidRecovery C j K q η r →
      (∫ t in (0 : ℝ)..T, r t) < 1 ∧
      ∀ ε : ℝ, 0 < ε → 1 / ε ≤ T → ¬ ∀ t ∈ Icc 0 T, ε ≤ r t) ∧
    ∀ q, (D hT).Execution q → (∀ t ∈ Icc 0 T, q.u t ∈ P.sys.inputs) →
      ¬ ∃ t ∈ Icc 0 T, 0 ≤ P.b () (q.x t) :=
  ⟨reference_optimal hT, degree, rfl, rfl, valid hT K, strict T,
    fun t ht ↦ ⟨state_box T t ht.1, negative T t, deriv T t, Real.exp_pos _,
      fun _ _ _ hf ↦ maximal hf, pointwise hT hK t⟩,
    global hT hK, price hT K, accumulated T,
    fun _ _ _ h ↦ ⟨deficit h, fun _ ↦ no_uniform_rate h⟩,
    fun _ he hu ↦ cannot_reach he hu⟩

end

end Counterexamples.Recovery
