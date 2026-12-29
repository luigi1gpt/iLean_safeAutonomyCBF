module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two biased samples on one held interval

The unit command gives x' = 3 and y' = 2 from a common zero. Each sensor
underreads by 1/4 at times 0 and 2. A sampling step of 2 plus a delay
allowance of 1 covers the hold through time 5. Both the state error and
the model displacement reach their closed bounds there.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.SampleGuard

noncomputable section

def plant (_ u : ℝ) := 3 * u

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def x (t : ℝ) := 3 * t
def y (t : ℝ) := 2 * t

def C : Cell ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := 0
  w _ := 5
  v _ := 2
  s _ := 10
  b := id

def M := observe C.c plant model x y 1 0 C.w C.v C.s

theorem run : IsJointRunOn plant model (fun _ ↦ 1) x y (Icc 0 5) := by
  refine ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt x (3 * 1) _ t
    exact ((hasDerivAt_id' t).const_mul 3).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt y (0 + 2 * 1) _ t
    rw [zero_add]
    exact ((hasDerivAt_id' t).const_mul 2).hasDerivWithinAt

theorem degree : HasInputDegreeOn plant id univ 1 := by
  refine ⟨univ_nonempty, zero_lt_one, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl := Nat.lt_one_iff.mp hi
    exact differentiableAt_id
  · intro i hi
    omega
  · intro z _
    exact ⟨1, by norm_num [chain, rate, fderiv_id, plant]⟩

def R : Envelope Unit := ⟨0, 0, -2, fun _ ↦ 2, fun _ ↦ 2⟩

theorem bound : Bound C model id (fun _ ↦ 1) R (-2) := by
  have col (p : ℝ × ℝ × ℝ) : C.col model 1 p = 2 := by
    simp [Cell.col, C, model, fderiv_id]
  refine ⟨?_, fun p _ _ ↦ (col p).ge, fun p _ _ ↦ (col p).le⟩
  intro p hp
  have hv : -2 ≤ p.2.2 := (abs_le.mp (hp.2.2.2 ())).1
  have hk : 0 ≤ p.1 + p.2.1 := hp.2.2.1
  simp [Cell.base, Cell.drift, Cell.comparison, Cell.noise, C, model, fderiv_id]
  linarith

theorem unit_command : command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
  simp [command]

theorem tight : Robust.robustRow (-2) R.lo R.hi (fun _ ↦ 1) = 0 := by
  norm_num [R, Robust.robustRow, Robust.signedTerm]

/-- The first reading covers the response to the second sample through time 3.
The second reading remains valid for the last two units of the hold. -/
def twoSamples (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (growth : ∀ s t, s ≤ t → |f t - f s| ≤ L * (t - s)) :
    SampleGuard f (Icc 0 5) 2 1 where
  samples := {0, 2}
  readout s := f s - 1 / 4
  d := 1 / 4
  L := L
  step_nonneg := by norm_num
  delay_nonneg := zero_le_one
  noise_nonneg := by norm_num
  growth_nonneg := hL
  cover := by
    intro t ht
    by_cases h : t ≤ 3
    · exact ⟨0, by simp, by norm_num, ht.1, by linarith⟩
    · exact ⟨2, by simp, by norm_num, by linarith, by linarith [ht.2]⟩
  sensor := by
    intro s _ _
    rw [sub_sub_cancel, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  change := fun s _ _ t _ h _ ↦ growth s t h

def errorGuard := twoSamples (fun t ↦ M.e t ()) 1 zero_le_one (by
  intro s t h
  change |3 * t - 2 * t - (3 * s - 2 * s)| ≤ 1 * (t - s)
  rw [abs_le]
  constructor <;> linarith)

def rateGuard := twoSamples (fun t ↦ M.de t ()) (1 / 4) (by norm_num) (by
  intro s t h
  change |(3 * 1 - (0 + 2 * 1)) - (3 * 1 - (0 + 2 * 1))| ≤ (1 / 4 : ℝ) * (t - s)
  rw [sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr h))

def shiftGuard := twoSamples (fun t ↦ M.shift t ()) 2 (by norm_num) (by
  intro s t h
  change |2 * t - 2 * 0 - (2 * s - 2 * 0)| ≤ 2 * (t - s)
  rw [abs_le]
  constructor <;> linarith)

/-- The thresholds are 7/4, 1, and 15/4. The constant velocity error
passes even with a positive growth allowance of 1/4. -/
theorem sampled : M.Sampled (Icc 0 5) 2 1 := by
  refine ⟨fun _ ↦ ⟨errorGuard, ?_⟩, fun _ ↦ ⟨rateGuard, ?_⟩, fun _ ↦ ⟨shiftGuard, ?_⟩⟩
  · intro s hs _
    change s ∈ ({0, 2} : Set ℝ) at hs
    rcases hs with rfl | rfl <;>
      norm_num [errorGuard, twoSamples, earlyThreshold, M, observe, C, stateError, x, y]
  · intro s _ _
    norm_num [rateGuard, twoSamples, earlyThreshold, M, observe, C, errorRate, plant, field, model]
  · intro s hs _
    change s ∈ ({0, 2} : Set ℝ) at hs
    rcases hs with rfl | rfl <;>
      norm_num [shiftGuard, twoSamples, earlyThreshold, M, observe, C, y]

/-- No sample is within one sampling step of the endpoint. Its two
closed faces are attained, with a strict velocity bound still available. -/
theorem terminal :
    (∀ s ∈ errorGuard.samples, 2 < 5 - s) ∧
    |M.e 5 ()| = M.w () ∧ |M.shift 5 ()| = M.s () ∧ |M.de 5 ()| < M.v () := by
  refine ⟨?_, ?_, ?_, sampled.rate_strict (by norm_num) ()⟩
  · intro s hs
    change s ∈ ({0, 2} : Set ℝ) at hs
    rcases hs with rfl | rfl <;> norm_num
  · norm_num [M, observe, C, stateError, x, y]
  · norm_num [M, observe, C, y]

/-- Safety and the actual plant barrier inequality follow on the whole hold. -/
theorem confirmed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 5) :
    0 ≤ x t ∧ 0 ≤ rate plant id (x t) 1 + x t := by
  have h := bound.sampled_on_hold (x := x) (y := y) (a := 0) (b := 5) (Δ := 2) (τ := 1)
    tight.ge rfl (by simp [C, y]) degree (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (by simp [C, x]) (by rw [unit_command]; exact run)
    (by rw [unit_command]; exact sampled) t ht
  rw [unit_command] at h
  exact h

end

end IntegralDemo.SampleGuard
