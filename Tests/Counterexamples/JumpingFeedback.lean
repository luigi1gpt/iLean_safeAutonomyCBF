module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 30: a unique optimizer can jump at a safe interior point

Equation (2.21) on a compact Euclidean box. At y = 1 the second coordinate
drops out of the hard constraint, and the objective selects zero there.
-/

open Set Filter Topology SafeAutonomyCBF Examples.SingleIntegrator

namespace JumpingFeedback

noncomputable section

abbrev Input := EuclideanSpace ℝ (Fin 2)

def box : InputBox Input (Fin 2) := InputBox.euclidean (fun _ ↦ -1) (fun _ ↦ 1)

def gain (y : ℝ) : Input →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + (y - 1) • EuclideanSpace.proj 1

def sys : ControlAffineSystem ℝ Input where
  f := fun y ↦ -y - 1 - |y - 1|
  g := gain
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := by
    have h := LipschitzWith.id.sub (LipschitzWith.const (1 : ℝ))
    exact ((LipschitzWith.id.neg.sub (LipschitzWith.const (1 : ℝ))).sub h.norm).locallyLipschitz
  gain_lip := by
    have h : ContDiff ℝ 1 gain :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
    exact h.locallyLipschitz

def P : OCP ℝ Input (Fin 2) where
  sys := sys
  box := box
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

def B (y : ℝ) (u : Input) : ℝ := u 0 + (y - 1) * u 1 - 1 - |y - 1|

def side (y : ℝ) : ℝ := if y < 1 then -1 else if 1 < y then 1 else 0

def pick (y : ℝ) : Input := !₂[1, side y]

def k (p : ℝ × ℝ) : Input := pick p.2

theorem velocity (y : ℝ) (u : Input) :
    P.sys.f y + P.sys.g y u = -y + B y u := by
  change -y - 1 - |y - 1| + (u 0 + (y - 1) * u 1) = _
  unfold B
  ring

theorem cbf_row (y : ℝ) (u : Input) : P.sys.cbfValue P.b D.α y u = B y u := by
  change fderiv ℝ id y (P.sys.f y) + fderiv ℝ id y (P.sys.g y u) + y = _
  rw [fderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, velocity]
  ring

theorem value_eq : D.V = quadratic := by
  funext z
  change (z - 0) * (z - 0) = z ^ 2
  rw [sub_zero, sq]

theorem clf_row (y : ℝ) (u : Input) : P.sys.clfValue D.V D.ε y u = 2 * y * B y u := by
  rw [value_eq]
  calc
    _ = integrator.clfValue quadratic 2 y (P.sys.f y + P.sys.g y u) := by
      change fderiv ℝ quadratic y (P.sys.f y) + fderiv ℝ quadratic y (P.sys.g y u) +
        2 * quadratic y = fderiv ℝ quadratic y 0 +
        fderiv ℝ quadratic y (P.sys.f y + P.sys.g y u) + 2 * quadratic y
      rw [map_zero, zero_add, map_add]
    _ = _ := by rw [quadratic_value, velocity]; ring

theorem cost (y : ℝ) (u : Input) (d : ℝ) :
    (D.pointwise y).cost (u, d) = u 0 ^ 2 + u 1 ^ 2 + d ^ 2 := by
  change ‖u‖ ^ 2 + 1 * d ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_mul]

theorem saturation (y : ℝ) : (y - 1) * side y = |y - 1| := by
  rcases lt_trichotomy y 1 with h | rfl | h
  · simp [side, h, abs_of_neg (sub_neg.mpr h)]
  · simp [side]
  · simp [side, h, h.not_gt, abs_of_pos (sub_pos.mpr h)]

theorem pick_mem (y : ℝ) : pick y ∈ P.box.inputs := by
  apply InputBox.mem_euclidean.mpr
  intro i
  fin_cases i
  · norm_num [pick]
  · simp [pick, side]
    split_ifs <;> norm_num

theorem pick_row (y : ℝ) : B y (pick y) = 0 := by
  change 1 + (y - 1) * side y - 1 - |y - 1| = 0
  rw [saturation]
  ring

theorem feasible (y : ℝ) : (D.pointwise y).Feasible (pick y, 0) := by
  apply (D.pointwise_feasible_iff y).mpr
  exact ⟨pick_mem y, by rw [cbf_row, pick_row], by rw [clf_row, pick_row, mul_zero]⟩

theorem cbf : P.sys.IsCBFWith P.b D.α := by
  refine ⟨P.smooth, D.classK, ?_, ?_⟩
  · intro y _
    have h := (feasible y).1
    exact le_iSup_of_le (⟨_, h.1⟩ : P.sys.inputs) (EReal.coe_nonneg.mpr h.2)
  · intro y _ h
    have he := DFunLike.congr_fun h (!₂[1, 0] : Input)
    change fderiv ℝ id y (1 + (y - 1) * 0) = 0 at he
    simp [fderiv_id] at he

theorem clf : P.sys.IsCLFWith D.V 1 1 D.ε := by
  refine ⟨value_eq.symm ▸ quadratic_clf.smooth, zero_lt_one, zero_lt_one, zero_lt_two,
    value_eq.symm ▸ quadratic_clf.lower, value_eq.symm ▸ quadratic_clf.upper, ?_⟩
  intro y
  refine iInf_le_of_le (⟨pick y, pick_mem y⟩ : P.sys.inputs) (EReal.coe_nonpos.mpr ?_)
  rw [clf_row, pick_row, mul_zero]

/-- Each summand is bounded above by the corresponding term on the right.
Feasibility forces both bounds to be tight, including at the switching state. -/
theorem forced {y : ℝ} {u : Input} {d : ℝ} (h : (D.pointwise y).Feasible (u, d)) :
    u 0 = 1 ∧ (y - 1) * u 1 = |y - 1| ∧ B y u = 0 := by
  obtain ⟨hu, hb, _⟩ := (D.pointwise_feasible_iff y).mp h
  have ha : u 0 ≤ 1 := (InputBox.mem_euclidean.mp hu 0).2
  have hc : |u 1| ≤ 1 := abs_le.mpr (InputBox.mem_euclidean.mp hu 1)
  have hle : (y - 1) * u 1 ≤ |y - 1| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  rw [cbf_row] at hb
  unfold B at hb ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hle, hb]

theorem forced_off_switch {y : ℝ} {u : Input} {d : ℝ}
    (h : (D.pointwise y).Feasible (u, d)) (hy : y ≠ 1) : u = pick y := by
  obtain ⟨ha, hc, _⟩ := forced h
  have he := mul_left_cancel₀ (sub_ne_zero.mpr hy) (hc.trans (saturation y).symm)
  ext i
  fin_cases i
  · exact ha
  · exact he

/-- Exactly at y = 1 the box leaves the whole second interval available. -/
theorem at_switch (c d : ℝ) :
    (D.pointwise 1).Feasible (!₂[1, c], d) ↔ c ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ d := by
  rw [D.pointwise_feasible_iff, cbf_row, clf_row]
  have hbox : (!₂[1, c] : Input) ∈ P.box.inputs ↔ c ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨fun h ↦ InputBox.mem_euclidean.mp h 1, fun h ↦ InputBox.mem_euclidean.mpr ?_⟩
    intro i
    fin_cases i
    · norm_num
    · exact h
  simp [hbox, B]

/-- The optimal slack is zero. At the switch the second input is free, so its
square is minimized at zero. Away from the switch the hard row fixes both inputs. -/
theorem optimal (y : ℝ) : (D.pointwise y).IsOptimal (pick y, 0) := by
  refine ⟨feasible y, ?_⟩
  rintro ⟨u, d⟩ hu
  rw [cost, cost, sq (0 : ℝ), zero_mul, add_zero]
  by_cases hy : y = 1
  · subst y
    rw [(forced hu).1]
    change 1 ^ 2 + side 1 ^ 2 ≤ _
    simp only [side, lt_self_iff_false, ite_false, zero_pow (by decide : 2 ≠ 0), add_zero]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [forced_off_switch hu hy]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Instantiate QP-010 with the actual Euclidean input norm and the entire pair. -/
theorem unique (y : ℝ) : (D.pointwise y).HasUniqueOptimum :=
  D.pointwise_hasUniqueOptimum y (InputBox.isCompact_euclidean _ _)
    ⟨_, feasible y⟩ zero_lt_one (fun _ ↦ rfl)

theorem optimal_iff (y : ℝ) (z : Input × ℝ) :
    (D.pointwise y).IsOptimal z ↔ z = (pick y, 0) := by
  refine ⟨fun hz ↦ (unique y).unique hz (optimal y), ?_⟩
  rintro rfl
  exact optimal y

theorem optimal_feedback : D.OptimalFeedback k (fun _ ↦ 0) :=
  fun _ _ y _ ↦ optimal y

theorem feasible_feedback : D.FeasibleFeedback k (fun _ ↦ 0) := optimal_feedback.feasible

/-- The input box and rows are the actual finite-dimensional QP. -/
theorem isQP (y : ℝ) : (D.pointwise y).IsQuadraticProgram (Option (Fin 2) × Bool) :=
  D.pointwise_isQP y isQuadraticObjective_norm_sq

/-- Both one-sided limits are forced even without specifying the value at the switch. -/
theorem one_sided_limits {f : ℝ → Input} (hf : ∀ y ≥ 0, y ≠ 1 → f y = pick y) :
    Tendsto f (𝓝[<] 1) (𝓝 !₂[1, -1]) ∧ Tendsto f (𝓝[>] 1) (𝓝 !₂[1, 1]) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ici_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with y hy hy₀
    rw [hf y hy₀ (show y < 1 from hy).ne, pick, side, ite_eq_left (show y < 1 from hy)]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h : 1 < y := hy
    rw [hf y (zero_lt_one.trans h).le h.ne', pick, side, ite_eq_right h.not_gt, ite_eq_left h]

theorem discontinuous_on_safe_ray {f : ℝ → Input} (hf : ∀ y ≥ 0, y ≠ 1 → f y = pick y) :
    ¬ ContinuousWithinAt f (Ici 0) 1 := by
  intro hc
  have h := hc.continuousAt (Ici_mem_nhds zero_lt_one)
  obtain ⟨hl, hr⟩ := one_sided_limits hf
  have he := (tendsto_nhds_unique hl h.continuousWithinAt).trans
    (tendsto_nhds_unique hr h.continuousWithinAt).symm
  have hne : (-1 : ℝ) ≠ 1 := ((neg_lt_zero.mpr zero_lt_one).trans zero_lt_one).ne
  exact hne (congrArg (fun u : Input ↦ u 1) he)

/-- Any feasible selector jumps, even when allowed to vary with time and
even if its value at the switch is not the optimizer. -/
theorem feasible_discontinuous {κ : ℝ × ℝ → Input} {δ : ℝ × ℝ → ℝ}
    (h : D.FeasibleFeedback κ δ) {t : ℝ} (ht : 0 ≤ t) :
    ¬ ContinuousWithinAt (fun y ↦ κ (t, y)) (Ici 0) 1 :=
  discontinuous_on_safe_ray fun y hy hne ↦ forced_off_switch (h t ht y hy) hne

theorem no_regular_selection {κ : ℝ × ℝ → Input} {δ : ℝ × ℝ → ℝ}
    (h : D.FeasibleFeedback κ δ) : ¬ LocallyLipschitz κ := by
  intro hκ
  exact feasible_discontinuous h (t := 0) le_rfl
    (hκ.continuous.comp (Continuous.prodMk_right 0)).continuousWithinAt

/-- QP-010 and FB-001 apply. The CBF certificate is present, but the
local Lipschitz hypothesis of FB-002 fails on the safe ray itself. -/
theorem unique_but_discontinuous :
    (∀ y, (D.pointwise y).HasUniqueOptimum) ∧ P.sys.IsCBFWith P.b D.α ∧
    D.OptimalFeedback k (fun _ ↦ 0) ∧ D.FeasibleFeedback k (fun _ ↦ 0) ∧
    ¬ ContinuousWithinAt pick (Ici 0) 1 ∧ ¬ LocallyLipschitz k :=
  ⟨unique, cbf, optimal_feedback, feasible_feedback,
    feasible_discontinuous feasible_feedback (t := 0) le_rfl,
    no_regular_selection feasible_feedback⟩

/-- The jump cancels in the actual velocity, for all real states. -/
theorem closed_loop : P.sys.closedLoop k = fun p ↦ -p.2 := by
  funext p
  change P.sys.f p.2 + P.sys.g p.2 (pick p.2) = _
  rw [velocity, pick_row, add_zero]

/-- Transfer the two known results for the same vector field, without
applying FB-002 to the discontinuous input law. -/
theorem complete_and_safe :
    IsForwardComplete (P.sys.closedLoop k) ∧
      IsForwardInvariant (P.sys.closedLoop k) (safeSet P.b) := by
  have he : P.sys.closedLoop k = integrator.closedLoop (fun p ↦ -p.2) := by
    rw [closed_loop]
    funext p
    simp [ControlAffineSystem.closedLoop, integrator]
  rw [he]
  exact ⟨neg_feedback_complete, neg_feedback_safe⟩

end

end JumpingFeedback
