module

import IntegralDemo.Model
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # How a state-dependent cost shift changes the best hold

For x' = u, x(0) = 0 and u ∈ [0,1], zero input minimizes the original OCP.
At a fixed state, subtracting c x² preserves the order between controls.
Along different solutions, the integrated shift depends on the hold.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.OptimalControl

namespace IntegralDemo.CostComparison

noncomputable section

def P : OCP ℝ ℝ Unit where
  sys := plant
  box := InputBox.scalar 0 1
  inputs_eq := Set.ext fun _ ↦ InputBox.mem_scalar.symm
  T := 1
  T_pos := one_pos
  initial := 0
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 0
  weight_nonneg := le_rfl
  b := id
  smooth := contDiff_id

def path (u t : ℝ) := u * t

def held (u _t : ℝ) := u

theorem feasible {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    P.Feasible (path u) (held u) := by
  refine ⟨⟨mul_zero _, ?_, fun _ _ ↦ hu⟩, fun _ ht ↦ mul_nonneg hu.1 ht.1⟩
  intro t _
  change HasDerivWithinAt (path u) (0 + u) (Icc 0 P.T) t
  have h := (hasDerivAt_id' t).const_mul u
  rw [mul_one] at h
  rw [zero_add]
  exact h.hasDerivWithinAt

theorem integrable (u : ℝ) : P.CostIntegrable (held u) := by
  change IntervalIntegrable (fun _ ↦ ‖u‖ ^ 2) volume (0 : ℝ) 1
  exact intervalIntegrable_const

theorem as_square (x v : ℝ → ℝ) : P.cost x v = ∫ t in (0 : ℝ)..1, v t ^ 2 := by
  simp [P, OCP.cost, Real.norm_eq_abs]

theorem cost (u : ℝ) : P.cost (path u) (held u) = u ^ 2 := by
  norm_num [OCP.cost, P, held, Real.norm_eq_abs, intervalIntegral.integral_const]

/-- Competing signals need not be constant. -/
theorem optimal : P.IsOptimal (path 0) (held 0) := by
  refine ⟨feasible (by norm_num), integrable 0, ?_⟩
  intro y v _ _
  rw [cost, as_square, zero_pow (by decide : 2 ≠ 0)]
  exact integral_sq_nonneg zero_le_one v

/-- For a continuous input, zero cost determines the whole input on the horizon. -/
theorem continuous_optimal {x v : ℝ → ℝ} (hx : P.Feasible x v)
    (hv : ContinuousOn v (Icc 0 1)) :
    P.IsOptimal x v ↔ ∀ t ∈ Icc (0 : ℝ) 1, v t = 0 := by
  rw [← integral_sq_eq_zero_iff zero_lt_one hv]
  constructor
  · intro h
    have hle := h.2.2 _ _ optimal.1 optimal.2.1
    rw [as_square, cost, zero_pow (by decide : 2 ≠ 0)] at hle
    exact le_antisymm hle (integral_sq_nonneg zero_le_one v)
  · intro he
    refine ⟨hx, ?_, ?_⟩
    · simpa [OCP.CostIntegrable, P, Real.norm_eq_abs] using sq_intervalIntegrable zero_le_one hv
    · intro y w _ _
      rw [as_square, he, as_square]
      exact integral_sq_nonneg zero_le_one w

theorem positive {x v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) (hn : v 0 ≠ 0) :
    0 < P.cost x v := by
  rw [as_square]
  exact integral_sq_pos_of_left zero_lt_one hv hn

theorem fixed (c x : ℝ) :
    IsMinOn (fun u ↦ u ^ 2 - c * x ^ 2) (Icc (0 : ℝ) 1) 0 := by
  rw [isMinOn_iff_of_shift (G := fun u ↦ u ^ 2) (c := c * x ^ 2)
    (by norm_num) (fun u _ ↦ sub_add_cancel _ _)]
  exact isMinOn_iff.mpr fun u _ ↦ by simpa using sq_nonneg u

def offset (c u t : ℝ) := c * path u t ^ 2

def shifted (c u : ℝ) := ∫ t in (0 : ℝ)..1, (held u t) ^ 2 - offset c u t

theorem offset_integrable (c u : ℝ) : IntervalIntegrable (offset c u) volume 0 1 :=
  (continuous_const.mul ((continuous_const.mul continuous_id').pow 2)).intervalIntegrable _ _

theorem offset_total (c u : ℝ) : (∫ t in (0 : ℝ)..1, offset c u t) = c * u ^ 2 / 3 := by
  simp only [offset, path, mul_pow, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem shifted_total (c u : ℝ) : shifted c u = u ^ 2 - c * u ^ 2 / 3 := by
  simp only [shifted, held]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (offset_integrable c u),
    offset_total]
  norm_num [intervalIntegral.integral_const]

/-- At c = 3 the two holds tie. Larger coefficients reverse the comparison. -/
theorem threshold (c : ℝ) : shifted c 0 ≤ shifted c 1 ↔ c ≤ 3 := by
  simp only [shifted, held]
  rw [integral_sub_le_iff intervalIntegrable_const intervalIntegrable_const
    (offset_integrable c 0) (offset_integrable c 1), offset_total, offset_total]
  norm_num [intervalIntegral.integral_const]
  constructor <;> intro h <;> linarith

/-- Sharp threshold over the full interval of held controls. -/
theorem best_hold (c : ℝ) : IsMinOn (shifted c) (Icc 0 1) 0 ↔ c ≤ 3 := by
  constructor
  · intro h
    exact (threshold c).mp (isMinOn_iff.mp h 1 (by norm_num))
  · intro hc
    apply (isMinOn_integral_sub_iff (F := fun u _ ↦ u ^ 2) (R := offset c)
      (a := 0) (b := 1) (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      (fun _ _ ↦ intervalIntegrable_const) (fun u _ ↦ offset_integrable c u)).mpr
    intro u _
    rw [offset_total, offset_total]
    norm_num [intervalIntegral.integral_const]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]

/-- For c = 1, zero already dominates at every time along each competing path. -/
theorem pointwise : IsMinOn (shifted 1) (Icc 0 1) 0 := by
  apply isMinOn_integral_of_pointwise
    (F := fun u t ↦ u ^ 2 - offset 1 u t) zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (fun u _ ↦ intervalIntegrable_const.sub (offset_integrable 1 u))
  intro t ht
  refine isMinOn_iff.mpr fun u _ ↦ ?_
  have h := (sq_le_sq₀ ht.1 zero_le_one).mpr ht.2
  simpa [offset, path, mul_pow, sub_nonneg] using mul_le_mul_of_nonneg_left h (sq_nonneg u)

theorem reversal :
    P.IsOptimal (path 0) (held 0) ∧ P.Feasible (path 1) (held 1) ∧ P.CostIntegrable (held 1) ∧
    P.cost (path 0) (held 0) < P.cost (path 1) (held 1) ∧
    shifted 4 1 = -1 / 3 ∧ shifted 4 0 = 0 ∧ shifted 4 1 < shifted 4 0 := by
  refine ⟨optimal, feasible (by norm_num), integrable 1, by norm_num [cost],
    by norm_num [shifted_total], by norm_num [shifted_total], ?_⟩
  exact lt_of_not_ge (fun h ↦ (by norm_num : ¬ (4 : ℝ) ≤ 3) ((threshold 4).mp h))

/-- The different shifts t and 1−t both integrate to 1/2. -/
theorem same_total (u v : ℝ) :
    (∫ t in (0 : ℝ)..1, (held u t) ^ 2 - t) ≤
      (∫ t in (0 : ℝ)..1, (held v t) ^ 2 - (1 - t)) ↔
    P.cost (path u) (held u) ≤ P.cost (path v) (held v) := by
  have h : IntervalIntegrable (fun t ↦ t) volume (0 : ℝ) 1 :=
    continuous_id'.intervalIntegrable _ _
  have e : (∫ t in (0 : ℝ)..1, t) = (∫ t in (0 : ℝ)..1, 1 - t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const h]
    norm_num [integral_id, intervalIntegral.integral_const]
  simp only [held]
  rw [integral_sub_le_iff_of_eq intervalIntegrable_const intervalIntegrable_const
    h (intervalIntegrable_const.sub h) e, cost, cost]
  norm_num [held, intervalIntegral.integral_const]

end

end IntegralDemo.CostComparison
