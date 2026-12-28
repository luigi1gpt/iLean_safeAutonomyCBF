module

import ILeanSafeAutonomyCBF.EventDriven.Hold
import ILeanSafeAutonomyCBF.Constraints.InputBox
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The plant, synchronized affine models and three monitors in counterexample 160

Time is absolute, including on restarted segments. The real state is shared by
all segments, whereas the model uses the current segment's start and drift.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace DriftPlant

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def vec (p q : ℝ) : E := WithLp.toLp 2 ![p, q]
def c (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i

def plant (z : E) (u : ℝ) := vec (z 1 + u) u

def model (a : ℝ) : ControlAffineSystem E ℝ where
  f _ := vec a 0
  g _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec 1 1)
  inputs := (InputBox.scalar 1 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def x (t : ℝ) := vec (t ^ 2 / 2 + t) t
def y (s a t : ℝ) := x s + (t - s) • vec (a + 1) 1

def mon (s a : ℝ) : Monitor (Fin 2) :=
  observe c plant (model a) x (y s a) 1 s (fun _ ↦ 10) (fun _ ↦ 1) (fun _ ↦ 10)

@[simp] theorem vec_zero (p q : ℝ) : vec p q 0 = p := rfl
@[simp] theorem vec_one (p q : ℝ) : vec p q 1 = q := rfl
@[simp] theorem c_apply (i : Fin 2) (z : E) : c i z = z i := rfl

theorem gain (a : ℝ) (z : E) (u : ℝ) : (model a).g z u = vec u u := by
  ext i
  fin_cases i <;> simp [model]

theorem field_eq (a : ℝ) (z : E) (u : ℝ) : field (model a) z u = vec (a + u) u := by
  rw [field, gain]
  ext i
  fin_cases i <;> simp [model]

theorem sync (s a : ℝ) : y s a s = x s := by simp [y]

theorem reset (s a t d : ℝ) :
    IsModelReset (model a) (model (a + d)) (x t) (y s a t) (x t) (vec d 0) := by
  refine ⟨rfl, ?_⟩
  ext i
  fin_cases i <;> simp [model]

theorem rate_eq (s a t : ℝ) :
    errorRate plant (model a) (x t) (y s a t) 1 = vec (t - a) 0 := by
  rw [errorRate, field_eq]
  ext i
  fin_cases i <;> simp [plant, x]

theorem safe {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c 1 (x t) := ht

@[simp] theorem w_eq (s a : ℝ) (i : Fin 2) : (mon s a).w i = 10 := rfl
@[simp] theorem v_eq (s a : ℝ) (i : Fin 2) : (mon s a).v i = 1 := rfl
@[simp] theorem s_eq (s a : ℝ) (i : Fin 2) : (mon s a).s i = 10 := rfl

theorem e0 (s a t : ℝ) : (mon s a).e t 0 = (t - s) ^ 2 / 2 + (s - a) * (t - s) := by
  simp [mon, observe, stateError, x, y]
  ring

theorem e1 (s a t : ℝ) : (mon s a).e t 1 = 0 := by
  simp [mon, observe, stateError, x, y]

theorem de0 (s a t : ℝ) : (mon s a).de t 0 = t - a := by simp [mon, observe, rate_eq]
theorem de1 (s a t : ℝ) : (mon s a).de t 1 = 0 := by simp [mon, observe, rate_eq]

theorem shift0 (s a t : ℝ) : (mon s a).shift t 0 = (t - s) * (a + 1) := by
  simp [mon, observe, y]

theorem shift1 (s a t : ℝ) : (mon s a).shift t 1 = t - s := by
  simp [mon, observe, y]

theorem x_initial : x 0 = 0 := by
  ext i
  fin_cases i <;> simp [x]

theorem x_deriv (t : ℝ) : HasDerivAt x (plant (x t) 1) t := by
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    norm_num
  have hx : x = fun r : ℝ ↦ (r ^ 2 / 2) • vec 1 0 + r • vec 1 1 := by
    funext r
    ext i
    fin_cases i <;> simp [x]
  have hf : plant (x t) 1 = t • vec 1 0 + (1 : ℝ) • vec 1 1 := by
    ext i
    fin_cases i <;> simp [plant, x]
  rw [hf, hx]
  exact (hd.smul_const _).add ((hasDerivAt_id' t).smul_const _)

theorem y_deriv (s a t : ℝ) : HasDerivAt (y s a) (field (model a) (y s a t) 1) t := by
  rw [field_eq]
  simpa only [one_smul] using!
    ((((hasDerivAt_id' t).sub_const s).smul_const (vec (a + 1) 1)).const_add (x s))

theorem run (s a : ℝ) (I : Set ℝ) :
    IsJointRunOn plant (model a) (fun _ ↦ 1) x (y s a) I :=
  ⟨fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num),
    fun t _ ↦ (x_deriv t).hasDerivWithinAt,
    fun t _ ↦ (y_deriv s a t).hasDerivWithinAt⟩

theorem regular (s a : ℝ) (I : Set ℝ) : (mon s a).Regular I := by
  apply regular_observe (run s a I)
  have he : (fun t ↦ plant (x t) 1) = fun t : ℝ ↦ t • vec 1 0 + vec 1 1 := by
    funext t
    ext i
    fin_cases i <;> simp [plant, x]
  rw [he]
  exact ((continuous_id.smul continuous_const).add continuous_const).continuousOn

theorem error_deriv {s a t b : ℝ} (h : s < b) (ht : t ∈ Icc s b) :
    derivWithin (stateError x (y s a)) (Icc s b) t = vec (t - a) 0 :=
  (derivWithin_stateError (run s a _) (uniqueDiffOn_Icc h) ht).trans (rate_eq s a t)

/-- Both scalar coordinates have degree one for the actual plant and every
updated model, so the safety output continues to match after each update. -/
theorem coordinates (a : ℝ) :
    CoordinatesMatch plant (model a) c univ univ (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro z w h
    ext i
    exact congrFun h i
  · exact fun v ↦ ⟨WithLp.toLp 2 v, rfl⟩
  · intro i
    refine ⟨univ_nonempty, zero_lt_one, ?_, ?_, ?_⟩
    · intro j hj z _
      obtain rfl : j = 0 := by omega
      exact (c i).differentiableAt
    · intro j hj
      omega
    · intro z _
      refine ⟨1, ?_⟩
      change rate plant (c i) z 1 ≠ rate plant (c i) z 0
      rw [rate, rate, (c i).hasFDerivAt.fderiv]
      fin_cases i <;> simp [plant]
  · intro i
    rw [hasRelativeDegreeOn_one_iff]
    refine ⟨univ_nonempty, fun z _ ↦ (c i).differentiableAt, ?_⟩
    intro z _ h
    rw [lieG, (c i).hasFDerivAt.fderiv] at h
    have hv := DFunLike.congr_fun h (1 : ℝ)
    change c i ((model a).g z 1) = 0 at hv
    rw [gain] at hv
    fin_cases i <;> simp at hv

theorem matched (a : ℝ) : MatchesOutput plant (model a) (c 1) univ univ 1 :=
  (coordinates a).output 1

end

end DriftPlant
