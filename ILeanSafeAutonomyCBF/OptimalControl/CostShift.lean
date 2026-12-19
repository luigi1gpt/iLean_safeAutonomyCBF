module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Comparing shifted costs over decisions and trajectories

For trajectories, the comparison must account for each trajectory's own
integrated offset. Pointwise dominance suffices when tested against every
competitor along its own trajectory.
-/

public section

open Set MeasureTheory

namespace SafeAutonomyCBF.OptimalControl

variable {X : Type*} {S : Set X} {x : X} {a b : ℝ} {f g r s : ℝ → ℝ}

/-- On one feasible set a common additive constant preserves all minimizers. -/
theorem isMinOn_iff_of_shift {F G : X → ℝ} {c : ℝ} (hx : x ∈ S)
    (he : ∀ y ∈ S, F y + c = G y) : IsMinOn F S x ↔ IsMinOn G S x := by
  rw [isMinOn_iff, isMinOn_iff]
  exact forall_congr' fun y ↦ forall_congr' fun hy ↦ by
    rw [← he y hy, ← he x hx, add_le_add_iff_right]

/-- Exact test for comparing two running costs after separate subtractions. -/
theorem integral_sub_le_iff (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (hr : IntervalIntegrable r volume a b)
    (hs : IntervalIntegrable s volume a b) :
    (∫ t in a..b, f t - r t) ≤ (∫ t in a..b, g t - s t) ↔
      (∫ t in a..b, f t) - (∫ t in a..b, g t) ≤ (∫ t in a..b, r t) - (∫ t in a..b, s t) := by
  rw [intervalIntegral.integral_sub hf hr, intervalIntegral.integral_sub hg hs]
  constructor <;> intro h <;> linarith only [h]

/-- Equality of integrated offsets suffices even when the offsets differ in time. -/
theorem integral_sub_le_iff_of_eq (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (hr : IntervalIntegrable r volume a b)
    (hs : IntervalIntegrable s volume a b) (he : (∫ t in a..b, r t) = ∫ t in a..b, s t) :
    (∫ t in a..b, f t - r t) ≤ (∫ t in a..b, g t - s t) ↔
      (∫ t in a..b, f t) ≤ ∫ t in a..b, g t := by
  rw [integral_sub_le_iff hf hg hr hs, he, sub_self, sub_nonpos]

/-- A feasible candidate minimizes the shifted integral exactly when each
competitor's extra offset is bounded by its extra unshifted cost. -/
theorem isMinOn_integral_sub_iff {F R : X → ℝ → ℝ} (hx : x ∈ S)
    (hf : ∀ y ∈ S, IntervalIntegrable (F y) volume a b)
    (hr : ∀ y ∈ S, IntervalIntegrable (R y) volume a b) :
    IsMinOn (fun y ↦ ∫ t in a..b, F y t - R y t) S x ↔
      ∀ y ∈ S, (∫ t in a..b, R y t) - (∫ t in a..b, R x t) ≤
        (∫ t in a..b, F y t) - (∫ t in a..b, F x t) := by
  rw [isMinOn_iff]
  refine forall_congr' fun y ↦ forall_congr' fun hy ↦ ?_
  rw [integral_sub_le_iff (hf x hx) (hf y hy) (hr x hx) (hr y hy)]
  constructor <;> intro h <;> linarith only [h]

/-- The pointwise comparison ranges over complete feasible alternatives.
Each cost is evaluated along its corresponding path. -/
theorem isMinOn_integral_of_pointwise {F : X → ℝ → ℝ} (hab : a ≤ b) (hx : x ∈ S)
    (hf : ∀ y ∈ S, IntervalIntegrable (F y) volume a b)
    (hm : ∀ t ∈ Icc a b, IsMinOn (fun y ↦ F y t) S x) :
    IsMinOn (fun y ↦ ∫ t in a..b, F y t) S x := by
  exact isMinOn_iff.mpr fun y hy ↦ intervalIntegral.integral_mono_on hab
    (hf x hx) (hf y hy) fun t ht ↦ isMinOn_iff.mp (hm t ht) y hy

end SafeAutonomyCBF.OptimalControl
