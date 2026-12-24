module

import Tests.PACBFPhysical
import ILeanSafeAutonomyCBF.Adaptive.Tracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 122. Active optimal sample, infeasible successor

All auxiliary controls are free apart from the auxiliary barrier row.
The normalized objective uses the scalar instance of (6.20) and (6.22).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF Examples.PACBFActivation

namespace Counterexamples.PACBFActivation

noncomputable section

abbrev Cmd := Choice (ℝ × ℝ) 1

def obj : Objective 1 :=
  ⟨fun x ↦ x ^ 2, 5 / 2, 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, 1 / 4,
    1, fun _ ↦ 1, fun _ ↦ 1, 3⟩

theorem valid : obj.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ h
    change 0 ≤ x at hx
    exact pow_lt_pow_left₀ h hx (by decide : 2 ≠ 0)
  all_goals norm_num [obj, Fin.sum_univ_one]

theorem scale : obj.CorrectScale (Icc (0 : ℝ) 1) := by
  apply IsGreatest.isLUB
  refine ⟨⟨1, right_mem_Icc.mpr zero_le_one, by norm_num [obj]⟩, ?_⟩
  rintro _ ⟨u, ⟨hl, hu⟩, rfl⟩
  simp only [obj, Real.norm_eq_abs, sq_abs]
  nlinarith

def error (p : ℝ) := p - 1 / 4

def soft (p ν : ℝ) (_ : Fin 1) := A.clfValue (trackingCLF error) 1 p ν

theorem soft_eq (p ν : ℝ) (i : Fin 1) :
    soft p ν i = 2 * (p - 1 / 4) * ν + (p - 1 / 4) ^ 2 := by
  have hd : HasFDerivAt error (ContinuousLinearMap.id ℝ ℝ) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).sub_const _
  rw [soft, trackingCLF_value _ hd.differentiableAt]
  simp [ControlAffineSystem.lieF, ControlAffineSystem.lieG, hd.fderiv, A, error]

def cost (z : Cmd) := obj.normalized z.1.1 (fun _ ↦ z.1.2) z.2.2 z.2.1

def point (t : ℝ) (y : State) : Program (ℝ × ℝ) 1 :=
  atPoint S A D t y (Icc 0 1) (soft y.2) cost

theorem cost_eq (z : Cmd) : cost z =
    z.1.1 ^ 2 / 4 + z.1.2 / 4 + z.2.2 0 ^ 2 / 4 + (z.2.1 - 5 / 2) ^ 2 / 36 := by
  simp [cost, obj, Objective.normalized, Real.norm_eq_abs]
  ring

def z₀ : Cmd := ((0, -1 / 2), 5 / 2, 0)

def aux (t : ℝ) (w : ℝ × ℝ) (_ : Fin 1) :=
  A.hocbfValue (id ∘ Prod.snd) (fun _ x ↦ x / 2) 1 (t, (path t).2) w.2

theorem active : (point 0 (path 0)).Active (aux 0) z₀ := by
  refine ⟨?_, ?_, ?_⟩
  · apply (atPoint_feasible_iff S A D 0 (path 0) (Icc 0 1) (soft (path 0).2) cost z₀).mpr
    simp only [inputs, mem_ofPred_eq, decisions_iff, exact_value]
    norm_num [path, z₀, gain, slope, act, mem_Icc]
    intro i
    exact (soft_eq 1 (-(1 / 2)) i).le.trans (by change _ ≤ (0 : ℝ); norm_num)
  · change value S A D (path 0) 0 z₀.1 + z₀.2.1 * psi S A D 1 (path 0) = 0
    rw [exact_value, first]
    norm_num [path, z₀, gain, slope, act]
  · intro i
    rw [aux, aux_row_eq]
    norm_num [path, z₀]

theorem lower {w : Cmd} (hw : (point 0 (path 0)).Feasible w) : -1 / 2 ≤ w.1.2 := by
  have h := ((decisions_iff _ _ _).mp hw.1.1).2
  norm_num [path] at h
  linarith

theorem optimal : (point 0 (path 0)).IsOptimal z₀ := by
  refine ⟨active.1, fun w hw ↦ ?_⟩
  change cost z₀ ≤ cost w
  rw [cost_eq, cost_eq]
  norm_num [z₀]
  linarith [lower hw, sq_nonneg w.1.1, sq_nonneg (w.2.2 0), sq_nonneg (w.2.1 - 5 / 2)]

theorem unique (w : Cmd) (hw : (point 0 (path 0)).IsOptimal w) : w = z₀ := by
  have h : cost w ≤ cost z₀ := hw.2 _ active.1
  rw [cost_eq, cost_eq] at h
  norm_num [z₀] at h
  have hν := lower hw.1
  have hu := sq_nonneg w.1.1
  have hδ := sq_nonneg (w.2.2 0)
  have hr := sq_nonneg (w.2.1 - 5 / 2)
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact sq_eq_zero_iff.mp (by linarith)
  · change w.1.2 = -1 / 2
    linarith
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by change (w.2.1 - 5 / 2) ^ 2 = 0; linarith))
  · funext i
    rw [Subsingleton.elim i 0]
    exact sq_eq_zero_iff.mp (by linarith)

theorem failed : ¬(point 1 (path 1)).IsFeasible := by
  rintro ⟨w, hw⟩
  replace hw := (atPoint_feasible_iff S A D 1 (path 1) (Icc 0 1) (soft (path 1).2) cost w).mp hw
  have h := hw.1.2
  rw [exact_value] at h
  norm_num [path, gain, act, slope] at h
  linarith [hw.2.1.2, hw.2.2.1]

theorem first_hit : FirstActive (fun t ↦ (point t (path t)).Active (aux t) z₀) 0 :=
  ⟨⟨le_rfl, active⟩, fun _ h ↦ h.1⟩

/-- Literal supremum cannot vanish here. In fact at every strictly safe
state the unrestricted auxiliary half-line makes it infinite. -/
theorem unbounded_sup (t : ℝ) (y : State) (hx : 0 < y.1.1) (r : ℝ) :
    (⨆ w : decisions S A D t y.2, (printed S A D O y r w : EReal)) = ⊤ := by
  rw [expansion]
  rw [EReal.eq_top_iff_forall_lt]
  intro a
  let b := a + 1
  let c := -2 + y.2 * slope y.1.1 * y.1.2 + r * (y.1.2 + y.2 * gain y.1.1)
  let ν := max (-(y.2 / 2)) ((b - c) / gain y.1.1)
  have hn : -(y.2 / 2) ≤ ν := le_max_left _ _
  have hw : ((0, ν) : ℝ × ℝ) ∈ decisions S A D t y.2 :=
    (decisions_iff _ _ _).mpr ⟨left_mem_Icc.mpr zero_le_one, by dsimp; linarith⟩
  refine lt_iSup_iff.mpr ⟨⟨_, hw⟩, EReal.coe_lt_coe_iff.mpr ?_⟩
  rw [exact_value]
  have h : b - c ≤ ν * gain y.1.1 := (div_le_iff₀ (gain_pos hx)).mp (le_max_right _ _)
  dsimp only [c, b] at h
  dsimp only
  linarith

theorem aux_lost {t : ℝ} (ht : 0 < t) : z₀.1 ∉ decisions S A D t (path t).2 := by
  intro h
  have hn := ((decisions_iff _ _ _).mp h).2
  dsimp [path, z₀] at hn
  linarith

theorem lost_level : psi S A D 1 (path 1) = -2 := by
  rw [first]
  norm_num [path, gain]

def step (k : ℕ) (x : State) (z : Cmd) (x' : State) : Prop :=
  ∃ y, y k = x ∧ y ((k : ℝ) + 1) = x' ∧
    IsSolutionOn ((joint S A).closedLoop (fun _ ↦ z.1)) y (Icc (k : ℝ) (k + 1))

theorem actual_step : step 0 (path 0) z₀ (path 1) := by
  refine ⟨path, by simp, by simp, ?_⟩
  rw [Nat.cast_zero, zero_add]
  exact held_solution

theorem not_recursive :
    ¬Program.Recursive (fun k ↦ point k) step 1 0 (path 0) := by
  apply Program.not_recursive_one _ _ (z := z₀) _ actual_step
  · simpa using failed
  · simpa using optimal

/-- The physical prefix is quantified from the original state on [0,2].
Activation is evaluated at the optimizer. Only the tick imposes the rows. -/
theorem counterexample122 :
    IsBookPACBFWith S A D O 0 ∧ Regular S A D ∧ Signs D ∧
    (path 0).1 ∈ interior {x | 0 ≤ D.b x} ∧ path 0 ∈ safe S A D 0 ∧
    obj.Valid ∧ obj.CorrectScale (Icc (0 : ℝ) 1) ∧ LastPrefix physical 2 2 ∧
    FirstActive (fun t ↦ (point t (path t)).Active (aux t) z₀) 0 ∧ (0 : ℝ) < 2 ∧
    (point 0 (path 0)).IsOptimal z₀ ∧
    (∀ w, (point 0 (path 0)).IsOptimal w → w = z₀) ∧
    step 0 (path 0) z₀ (path 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (path t).1.1 ∧ 0 ≤ (path t).2) ∧
    ¬(point 1 (path 1)).IsFeasible ∧
    ¬Program.Recursive (fun k ↦ point k) step 1 0 (path 0) :=
  ⟨printed_certificate, regular, signs, interior_start, initial, valid, scale, last_two,
    first_hit, by norm_num, optimal, unique, actual_step, held_safe, failed, not_recursive⟩

end

end Counterexamples.PACBFActivation
