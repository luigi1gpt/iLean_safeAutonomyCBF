module

import ILeanSafeAutonomyCBF.Learning.StateLabels
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 89. Perfect finite state labels with a false positive

The two labels are determined by actual optimal holds for (5.3).
Even a smooth affine classifier can fit every sampled point and accept
an initial state from which every first optimum fails at the next QP.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace StateLabelsCounterexample

noncomputable section

def O : Online Unit ℝ ℝ Unit where
  S := {
    f := fun _ ↦ -2
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := Icc 0 1
    closed_inputs := isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 (1 / 4) (by norm_num)
  steps := 2
  initial := 5 / 4
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ x ^ 2
  rate := 1 / 2
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def D : Set ℝ := Icc (1 / 2) 2

def controlProblem (x : ℝ) : OCP ℝ ℝ Unit where
  sys := O.S
  box := InputBox.scalar 0 1
  inputs_eq := by
    ext u
    change u ∈ Icc (0 : ℝ) 1 ↔ ∀ _ : Unit, 0 ≤ u ∧ u ≤ 1
    simp
  T := 1 / 2
  T_pos := by norm_num
  initial := x
  target := 0
  running := O.C
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

/-- Every tested initial state is genuinely OCP-feasible, even when its
one- or two-step QP label is negative. -/
theorem feasible_on {x : ℝ} (hx : x ∈ D) : (controlProblem x).IsFeasible := by
  refine ⟨fun t ↦ x - t, fun _ ↦ 1, ⟨⟨sub_zero _, ?_, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩, ?_⟩⟩
  · intro t _
    change HasDerivWithinAt (fun s ↦ x - s) (-2 + 1) _ t
    rw [show (-2 : ℝ) + 1 = -1 by norm_num]
    exact ((hasDerivAt_id' t).const_sub x).hasDerivWithinAt
  · exact fun _ ht ↦ sub_nonneg.mpr (ht.2.trans hx.1)

theorem row (t x u : ℝ) : O.value () () (t, x) u = -2 + x + u := by
  have hpower : powerGain 1 1 x = x := by
    unfold powerGain
    split <;> simp
  change fderiv ℝ Prod.snd (t, x) (1, -2) + powerGain 1 1 x +
    fderiv ℝ (fun z : ℝ ↦ z) x u = _
  rw [hpower, hasFDerivAt_snd.fderiv, fderiv_fun_id]
  rfl

theorem point (t x : ℝ) : (O.problem () (t, x)).IsFeasible ↔ 1 ≤ x := by
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hh⟩
    specialize hh ()
    rw [row] at hh
    linarith [show u ≤ 1 from hu.2]
  · intro hx
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rintro ⟨⟩
    rw [row]
    linarith

theorem first (x : ℝ) : O.HasQPPath () 1 x ↔ 1 ≤ x :=
  Online.hasQPPath_one_iff.trans (point _ _)

theorem cost (t x : ℝ) (z : ℝ × ℝ) :
    (O.problem () (t, x)).cost z = z.1 ^ 2 + z.2 ^ 2 := by
  change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

theorem lower {t x : ℝ} {z : ℝ × ℝ} (h : (O.problem () (t, x)).Feasible z) :
    2 - x ≤ z.1 := by
  have hr := (Online.feasible_iff.mp h).2.1 ()
  rw [row] at hr
  linarith

theorem optimum {x : ℝ} (hx : 1 ≤ x) (hb : x ≤ 2) (t : ℝ) :
    (O.problem () (t, x)).IsOptimal (2 - x, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨sub_nonneg.mpr hb, show 2 - x ≤ 1 by linarith⟩
  · rintro ⟨⟩
    rw [row]
    change 0 ≤ -2 + x + (2 - x)
    linarith
  · change fderiv ℝ (fun v : ℝ ↦ v ^ 2) x (-2) + fderiv ℝ (fun v : ℝ ↦ v ^ 2) x
      (2 - x) + 1 / 2 * x ^ 2 ≤ 0
    have hV : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    rw [hV.hasFDerivAt.fderiv]
    simp
    nlinarith
  · intro z hz
    rw [cost, cost]
    change (2 - x) ^ 2 + 0 ^ 2 ≤ _
    nlinarith [sq_le_sq₀ (sub_nonneg.mpr hb) ((sub_nonneg.mpr hb).trans
      (lower hz)) |>.mpr (lower hz), sq_nonneg z.2]

def run (x : ℝ) : Trial ℝ ℝ where
  x t := x - x * t
  z _ := (2 - x, 0)

theorem tick0 : O.τ.tick 0 = 0 := by norm_num [O, SampledData.Schedule.periodic]
theorem tick1 : O.τ.tick 1 = 1 / 4 := by norm_num [O, SampledData.Schedule.periodic]

theorem prefix_run {x : ℝ} (hx : 1 ≤ x) (hb : x ≤ 2) :
    O.ReplaysTo () x (run x) 1 where
  start := by simp [tick0, run]
  optimal := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa only [tick0, run, mul_zero, sub_zero] using! optimum hx hb 0
  ode := by
    intro i _ t _
    change HasDerivWithinAt (fun s ↦ x - x * s) (-2 + (2 - x)) _ t
    rw [show (-2 : ℝ) + (2 - x) = -(x * 1) by ring]
    exact (((hasDerivAt_id' t).const_mul x).const_sub x).hasDerivWithinAt

/-- All optimizers agree on the first input and all solutions agree at
the next sample. A different choice of witness cannot rescue a failure. -/
theorem next {x : ℝ} {r : Trial ℝ ℝ} (h : O.ReplaysTo () x r 1) (hb : x ≤ 2) :
    r.x (O.τ.tick 1) = 3 * x / 4 := by
  have ho := h.optimal 0 (by decide)
  rw [h.start] at ho
  have hx := (point _ _).mp ⟨_, ho.1⟩
  have hc := ho.2 _ (optimum hx hb _).1
  rw [cost, cost] at hc
  change _ ≤ (2 - x) ^ 2 + 0 ^ 2 at hc
  have hu : (r.z 0).1 = 2 - x := by
    have hl := lower ho.1
    nlinarith [sq_nonneg (r.z 0).2]
  have hr := prefix_run hx hb
  have ode := h.ode 0 (by decide)
  rw [hu] at ode
  have he := constantInput_unique ode (hr.ode 0 (by decide)) (h.start.trans hr.start.symm)
  have h1 := he (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.zero_le 1)))
  change r.x (O.τ.tick 1) = (run x).x (O.τ.tick 1) at h1
  rw [h1, tick1]
  change x - x * (1 / 4) = _
  ring

theorem two {x : ℝ} (hx : x ∈ D) : O.HasQPPath () 2 x ↔ 4 / 3 ≤ x := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨_, hp, hf⟩ := Online.positive_label_iff.mp hr
    have h := (point _ _).mp (hf 1 (by decide))
    rw [next hp hx.2] at h
    linarith
  · intro h
    have ha : 1 ≤ x := by linarith
    have hp := prefix_run ha hx.2
    refine ⟨run x, Online.positive_label_iff.mpr ⟨by decide, hp, ?_⟩⟩
    intro i hi
    rw [point]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [hp.start]
      exact ha
    · rw [next hp hx.2]
      linarith

theorem irregular : O.IsIrregularObstacle () () D :=
  ⟨show 0 < 2 by decide, 3 / 2, by norm_num [D], 5 / 4, by norm_num [D],
    (two (by norm_num [D] : (3 : ℝ) / 2 ∈ D)).mpr (by norm_num),
    fun h ↦ (by norm_num : ¬ (4 : ℝ) / 3 ≤ 5 / 4)
      ((two (by norm_num [D] : (5 : ℝ) / 4 ∈ D)).mp h)⟩

example : O.LabelDepth () () D 2 := .inr ⟨irregular, by decide⟩

theorem missed : O.QPLabel () 2 (5 / 4) (run (5 / 4)) (-1) := by
  have hp := prefix_run (x := 5 / 4) (by norm_num) (by norm_num)
  refine Online.negative_label_iff.mpr ⟨1, by decide, hp, ?_⟩
  rw [point, next hp (by norm_num)]
  norm_num

def H (x : ℝ) : ℝ := x - 7 / 6

/-- Both signs occur. The unseen point passes the first QP but fails
the second at x(1/4) = 15/16. -/
theorem finite_false_positive :
    FitsStates id H (O.HasQPPath () 2) {1, 3 / 2} ∧
    0 < H (5 / 4) ∧ O.HasQPPath () 1 (5 / 4) ∧ ¬ O.HasQPPath () 2 (5 / 4) := by
  refine ⟨?_, by norm_num [H], (first _).mpr (by norm_num), ?_⟩
  · intro x hx
    have hd : x ∈ D := by
      rcases hx with rfl | hx
      · norm_num [D]
      · rw [mem_singleton_iff] at hx
        norm_num [hx, D]
    rw [two hd]
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num [H]
  · rw [two (by norm_num [D])]
    norm_num

/-- No finite number of samples suffices on this domain if the fitted
threshold is allowed to vary. The witness can be strictly accepted. -/
theorem any_finite {s : Set ℝ} (hs : s.Finite) (hd : s ⊆ D) :
    ∃ c : ℝ, FitsStates id (fun x ↦ x - c) (O.HasQPPath () 2) s ∧
      ∃ x ∈ D, 0 < x - c ∧ ¬ O.HasQPPath () 2 x := by
  let T : Set ℝ := insert 1 {x ∈ s | x < 4 / 3}
  have ht : T.Finite := (hs.sep _).insert _
  obtain ⟨m, hm, hmax⟩ := ht.isCompact.exists_isGreatest ⟨1, mem_insert _ _⟩
  have hm1 : 1 ≤ m := hmax (mem_insert _ _)
  have hlt : m < 4 / 3 := by
    rcases hm with rfl | hm
    · norm_num
    · exact hm.2
  obtain ⟨c, hc, hc'⟩ := exists_between hlt
  obtain ⟨x, hx, hx'⟩ := exists_between hc'
  have hD : x ∈ D := ⟨by linarith, by linarith⟩
  refine ⟨c, ?_, x, hD, sub_pos.mpr hx, fun h ↦ hx'.not_ge ((two hD).mp h)⟩
  intro y hy
  rw [two (hd hy), id_eq, sub_nonneg]
  refine ⟨fun h ↦ ?_, fun h ↦ hc'.le.trans h⟩
  by_contra! hlt'
  exact hc.not_ge (h.trans (hmax (Or.inr ⟨hy, hlt'⟩)))

/-- A regular restriction with no positive witness, although the OCP
remains feasible on the whole smaller domain. -/
theorem constant_failure :
    O.IsRegularObstacle () () (Icc (1 / 2) (3 / 4)) ∧
    ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 4), (controlProblem x).IsFeasible ∧ ¬ O.HasQPPath () 2 x := by
  have h (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
      (controlProblem x).IsFeasible ∧ ¬ O.HasQPPath () 2 x := by
    have hd : x ∈ D := ⟨hx.1, hx.2.trans (by norm_num)⟩
    rw [two hd]
    exact ⟨feasible_on hd, by linarith [hx.2]⟩
  exact ⟨⟨⟨1 / 2, by norm_num⟩, show 0 < 2 by decide,
    fun x hx y hy ↦ iff_of_false (h x hx).2 (h y hy).2⟩, h⟩

example : ¬ O.QPLabel () 2 (5 / 4) (run (5 / 4)) 1 := missed.not_positive

end
end StateLabelsCounterexample
