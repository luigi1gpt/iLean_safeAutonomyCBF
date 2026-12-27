module

public import ILeanSafeAutonomyCBF.EventDriven.Reset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Restart of the ACC gap monitor in (7.37)

This is a calculation at one event. The physical speed, lead speed, nominal
resistance law and the plant coefficients used in both one-sided gap
derivatives are common to the two sides. The model offsets are constant on
each hold. No derivative through the jump or sensor error is assumed here.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.GapReset

/-- Physical data at the event. `dσ₂` denotes the derivative of the additive
gap disturbance. Its existence is additional to an amplitude bound. -/
structure Data where
  mass : ℝ
  mass_pos : 0 < mass
  vp : ℝ
  v : ℝ
  σ₁ : ℝ
  σ₂ : ℝ
  σ₃ : ℝ
  dσ₂ : ℝ
  realForce : ℝ → ℝ
  nominalForce : ℝ → ℝ

/-- In (7.37) the second derivative corrects the first offset with a minus
sign, and the first derivative corrects the second offset with a plus sign. -/
def update (h δ : ℝ × ℝ) : ℝ × ℝ := (h.1 - δ.2, h.2 + δ.1)

/-- The state is synchronized and the model box is recentered. For positive
state radii only these derivative tests remain at the start of the hold. -/
def Inside (r : ℝ × ℝ) (ν₁ ν₂ : ℝ) : Prop := |r.1| < ν₁ ∧ |r.2| < ν₂

namespace Data

variable (D : Data)

/-- First and second distance error derivatives using (7.33) and (7.34).
`y` is the model speed at which the model terms are evaluated. -/
def sample (y : ℝ) (h : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (D.σ₂ + D.vp - D.v - (h.2 + D.vp - y),
   D.dσ₂ - (D.σ₁ + D.σ₃ / D.mass * u - D.realForce D.v / D.mass) -
     (D.nominalForce y - u) / D.mass + h.1)

/-- Effect of evaluating the model at the synchronized speed and of changing
the force from `u` to `w` when the actual input gain is uncertain. -/
def mismatch (y u w : ℝ) : ℝ × ℝ :=
  (D.v - y, (D.nominalForce y - D.nominalForce D.v) / D.mass +
    (1 - D.σ₃) * (w - u) / D.mass)

/-- The post-switch derivative pair for an arbitrary correction. -/
theorem residual (h δ : ℝ × ℝ) (y u w : ℝ) :
    D.sample D.v (update h δ) w = D.sample y h u - δ + D.mismatch y u w := by
  apply Prod.ext <;> simp [sample, update, mismatch, div_eq_mul_inv] <;> ring

/-- Exact cancellation requires accounting for both changes. This identity
does not assume the controller knows the actual input gain. -/
theorem zero_iff (h δ : ℝ × ℝ) (y u w : ℝ) :
    D.sample D.v (update h δ) w = 0 ↔ δ = D.sample y h u + D.mismatch y u w := by
  rw [D.residual h δ y u w, sub_add_eq_add_sub, sub_eq_zero, eq_comm]

variable {d : ℕ → ℝ × ℝ} {k : ℕ} {h : ℝ × ℝ} {y u : ℝ}

/-- With the literal cumulative update the current sample cancels, leaving
the negative of all older samples. The index-zero sample is explicit. -/
theorem cumulative (hd : d k = D.sample y h u) (w : ℝ) :
    D.sample D.v (update h (driftSum d k)) w =
      D.mismatch y u w - ∑ i ∈ Finset.range k, d i := by
  rw [D.residual h _ y u w, driftSum, Finset.sum_range_succ, hd]
  abel

/-- Exact strict restart test for the cumulative reading of (7.37). -/
theorem cumulative_inside_iff (hd : d k = D.sample y h u) (w ν₁ ν₂ : ℝ) :
    Inside (D.sample D.v (update h (driftSum d k)) w) ν₁ ν₂ ↔
      |D.v - y - (∑ i ∈ Finset.range k, d i).1| < ν₁ ∧
      |(D.nominalForce y - D.nominalForce D.v) / D.mass +
        (1 - D.σ₃) * (w - u) / D.mass - (∑ i ∈ Finset.range k, d i).2| < ν₂ := by
  rw [D.cumulative hd w]
  rfl

/-- Using a single increment removes the history terms. -/
theorem increment (h : ℝ × ℝ) (y u w : ℝ) :
    D.sample D.v (update h (D.sample y h u)) w = D.mismatch y u w := by
  rw [D.residual h _ y u w, sub_self, zero_add]

/-- Recompute the current innovation at the synchronized speed using the old
command. Only the gain mismatch times the force jump remains. -/
theorem synced_inside_iff (h : ℝ × ℝ) (u w ν₁ ν₂ : ℝ) :
    Inside (D.sample D.v (update h (D.sample D.v h u)) w) ν₁ ν₂ ↔
      0 < ν₁ ∧ |1 - D.σ₃| * |w - u| < D.mass * ν₂ := by
  rw [D.increment]
  simp only [Inside, mismatch, sub_self, abs_zero, zero_div, zero_add, abs_div, abs_mul,
    abs_of_pos D.mass_pos, div_lt_iff₀ D.mass_pos, mul_comm ν₂]

/-- Exact test before choosing the new force. The most distant endpoint
of the admissible force interval realizes the largest absolute jump. -/
theorem synced_all_iff {lo hi : ℝ} (hu : u ∈ Icc lo hi) (h : ℝ × ℝ) (ν₁ ν₂ : ℝ) :
    (∀ w ∈ Icc lo hi, Inside (D.sample D.v (update h (D.sample D.v h u)) w) ν₁ ν₂) ↔
      0 < ν₁ ∧ |1 - D.σ₃| * max (u - lo) (hi - u) < D.mass * ν₂ := by
  simp only [D.synced_inside_iff]
  have hlo := hu.1
  have hhi := hu.2
  have hle := hlo.trans hhi
  constructor
  · intro H
    have h₀ := H lo ⟨le_rfl, hle⟩
    have h₁ := H hi ⟨hle, le_rfl⟩
    rw [abs_sub_comm lo u, abs_of_nonneg (sub_nonneg.mpr hlo)] at h₀
    rw [abs_of_nonneg (sub_nonneg.mpr hhi)] at h₁
    rw [mul_max_of_nonneg _ _ (abs_nonneg _), max_lt_iff]
    exact ⟨h₀.1, h₀.2, h₁.2⟩
  · rintro ⟨hν, hb⟩ w hw
    refine ⟨hν, lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hb⟩
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_sub_right hw.2 u).trans (le_max_right _ _),
      (sub_le_sub_left hw.1 u).trans (le_max_left _ _)⟩

end Data

end SafeAutonomyCBF.EventDriven.GapReset
