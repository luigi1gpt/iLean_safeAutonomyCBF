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

/-! # Opposite state dependence of two held vector fields

The second coordinates agree throughout the hold. They drive the first
velocities in opposite directions, so the error velocity grows at rate three.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace RatePlant

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def vec (p q : ℝ) : E := WithLp.toLp 2 ![p, q]
def c (i : Fin 2) : E →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem vec_zero (p q : ℝ) : vec p q 0 = p := rfl
@[simp] theorem vec_one (p q : ℝ) : vec p q 1 = q := rfl
@[simp] theorem c_apply (i : Fin 2) (z : E) : c i z = z i := rfl

theorem dist_vec (p q r : ℝ) : dist (vec p r) (vec q r) = dist p q := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq dist_nonneg]

theorem drift_lipschitz : LipschitzWith 1 (fun z : E ↦ vec (-(z 1)) 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [dist_vec, dist_neg_neg, NNReal.coe_one, one_mul] using PiLp.dist_apply_le z w 1

def plant (z : E) (u : ℝ) := vec (u + 2 * z 1) u

def model : ControlAffineSystem E ℝ where
  f z := vec (-(z 1)) 0
  g _ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec 1 1)
  inputs := (InputBox.scalar 1 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := drift_lipschitz.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def x (t : ℝ) := vec (t + t ^ 2) t
def y (t : ℝ) := vec (t - t ^ 2 / 2) t

def mon : Monitor (Fin 2) :=
  observe c plant model x y 1 0 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 2)

theorem gain (z : E) (u : ℝ) : model.g z u = vec u u := by
  ext i
  fin_cases i <;> simp [model]

theorem field_eq (z : E) (u : ℝ) : field model z u = vec (u - z 1) u := by
  rw [field, gain]
  ext i
  fin_cases i <;> simp [model, sub_eq_add_neg, add_comm]

theorem rate_eq (t : ℝ) : errorRate plant model (x t) (y t) 1 = vec (3 * t) 0 := by
  rw [errorRate, field_eq]
  ext i
  fin_cases i <;> simp [plant, x, y]
  ring

theorem safe {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c 1 (x t) := ht

@[simp] theorem w_eq (i : Fin 2) : mon.w i = 2 := rfl
@[simp] theorem v_eq (i : Fin 2) : mon.v i = 1 := rfl
@[simp] theorem s_eq (i : Fin 2) : mon.s i = 2 := rfl

theorem e0 (t : ℝ) : mon.e t 0 = 3 * t ^ 2 / 2 := by
  simp [mon, observe, stateError, x, y]
  ring

theorem e1 (t : ℝ) : mon.e t 1 = 0 := by simp [mon, observe, stateError, x, y]
theorem de0 (t : ℝ) : mon.de t 0 = 3 * t := by simp [mon, observe, rate_eq]
theorem de1 (t : ℝ) : mon.de t 1 = 0 := by simp [mon, observe, rate_eq]

theorem shift0 (t : ℝ) : mon.shift t 0 = t - t ^ 2 / 2 := by simp [mon, observe, y]
theorem shift1 (t : ℝ) : mon.shift t 1 = t := by simp [mon, observe, y]

theorem x_initial : x 0 = 0 := by
  ext i
  fin_cases i <;> simp [x]

theorem y_initial : y 0 = 0 := by
  ext i
  fin_cases i <;> simp [y]

theorem x_deriv (t : ℝ) : HasDerivAt x (plant (x t) 1) t := by
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  have hx : x = fun r : ℝ ↦ r • vec 1 1 + r ^ 2 • vec 1 0 := by
    funext r
    ext i
    fin_cases i <;> simp [x]
  have hf : plant (x t) 1 = (1 : ℝ) • vec 1 1 + (2 * t) • vec 1 0 := by
    ext i
    fin_cases i <;> simp [plant, x]
  rw [hf, hx]
  exact ((hasDerivAt_id' t).smul_const _).add (hd.smul_const _)

theorem y_deriv (t : ℝ) : HasDerivAt y (field model (y t) 1) t := by
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) t t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    norm_num
  have hy : y = fun r : ℝ ↦ r • vec 1 1 - (r ^ 2 / 2) • vec 1 0 := by
    funext r
    ext i
    fin_cases i <;> simp [y]
  have hf : field model (y t) 1 = (1 : ℝ) • vec 1 1 - t • vec 1 0 := by
    rw [field_eq]
    ext i
    fin_cases i <;> simp [y]
  rw [hf, hy]
  exact ((hasDerivAt_id' t).smul_const _).sub (hd.smul_const _)

theorem run (I : Set ℝ) : IsJointRunOn plant model (fun _ ↦ 1) x y I :=
  ⟨fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num),
    fun t _ ↦ (x_deriv t).hasDerivWithinAt,
    fun t _ ↦ (y_deriv t).hasDerivWithinAt⟩

theorem regular (I : Set ℝ) : mon.Regular I := by
  apply regular_observe (run I)
  have he : (fun t ↦ plant (x t) 1) = fun t : ℝ ↦ vec 1 1 + (2 * t) • vec 1 0 := by
    funext t
    ext i
    fin_cases i <;> simp [plant, x]
  rw [he]
  exact (continuous_const.add
    ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn

theorem error_deriv {t b : ℝ} (h : 0 < b) (ht : t ∈ Icc 0 b) :
    derivWithin (stateError x y) (Icc 0 b) t = vec (3 * t) 0 :=
  (derivWithin_stateError (run _) (uniqueDiffOn_Icc h) ht).trans (rate_eq t)

/-- Each coordinate has relative degree one for both systems. -/
theorem coordinates :
    CoordinatesMatch plant model c univ univ (fun _ ↦ 1) := by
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
    change c i (model.g z 1) = 0 at hv
    rw [gain] at hv
    fin_cases i <;> simp at hv

theorem matched : MatchesOutput plant model (c 1) univ univ 1 :=
  coordinates.output 1

end

end RatePlant
