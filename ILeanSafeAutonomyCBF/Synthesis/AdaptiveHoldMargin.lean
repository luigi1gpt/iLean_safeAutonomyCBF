module

public import ILeanSafeAutonomyCBF.Synthesis.DisturbedHold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # A holding margin for the robust first penalty in §6.2.3

The robust row already accounts for the disturbance rectangle at an instant.
The additional budget pays for movement of the state while the decisions are
held. All times in the estimates are measured from the sample.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

namespace Program

variable {X : Type*} {n : ℕ} (P : Program X n)

/-- Strengthen only the main row. In particular the objective stays fixed. -/
def reserve (m : ℝ) : Program X n := { P with offset := fun w ↦ P.offset w - m }

theorem feasible_reserve_iff {m : ℝ} (hm : 0 ≤ m) (z : Choice X n) :
    (P.reserve m).Feasible z ↔ P.Feasible z ∧ m ≤ P.offset z.1 + z.2.1 * P.slope := by
  constructor
  · rintro ⟨hd, hr, hu, hs⟩
    change 0 ≤ P.offset z.1 - m + z.2.1 * P.slope at hu
    exact ⟨⟨hd, hr, by linarith, hs⟩, by linarith⟩
  · rintro ⟨⟨hd, hr, _, hs⟩, hu⟩
    refine ⟨hd, hr, ?_, hs⟩
    change 0 ≤ P.offset z.1 - m + z.2.1 * P.slope
    linarith

end Program

namespace RobustGap

/-- Exact increment when p evolves at the held rate ν. The final term uses
the current state, so there is no discarded second-order remainder. -/
theorem row_increment (ρ σ b₀ s₀ p a₀ b s a ν r t : ℝ) :
    row ρ σ b s (p + ν * t) a ν r = row ρ σ b₀ s₀ p a₀ ν r -
      (a - a₀) + (p + r) * (s - s₀) + (ν + r * p) * (b - b₀) +
        ν * t * (s - ρ + r * b) := by
  unfold row level
  ring

/-- Upper bound on the loss per unit of local time. A negative value
certifies improvement and needs no additional reserve. -/
def lossRate (p ν r A S B L : ℝ) :=
  A + (p + r) * S + (ν + r * p) * B - ν * L

theorem row_lower_of_rates {ρ σ b₀ s₀ p a₀ b s a ν r t A S B L : ℝ}
    (hp : 0 ≤ p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : a ≤ a₀ + A * t) (hs : s₀ - S * t ≤ s) (hb : b₀ - B * t ≤ b)
    (hl : L ≤ s - ρ + r * b) :
    row ρ σ b₀ s₀ p a₀ ν r - lossRate p ν r A S B L * t ≤
      row ρ σ b s (p + ν * t) a ν r := by
  rw [row_increment ρ σ b₀ s₀ p a₀]
  unfold lossRate
  linarith only [ha, mul_le_mul_of_nonneg_left hs (add_nonneg hp hr),
    mul_le_mul_of_nonneg_left hb (add_nonneg hν (mul_nonneg hr hp)),
    mul_le_mul_of_nonneg_left hl (mul_nonneg hν ht)]

/-- Check a single budget at the sample against certified bounds for
the entire segment. Includes the right endpoint. -/
theorem row_on_of_reserve {ρ σ p ν r d A S B L : ℝ} {b s a : ℝ → ℝ}
    (hp : 0 ≤ p) (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (ha : ∀ t ∈ Icc 0 d, a t ≤ a 0 + A * t)
    (hs : ∀ t ∈ Icc 0 d, s 0 - S * t ≤ s t)
    (hb : ∀ t ∈ Icc 0 d, b 0 - B * t ≤ b t)
    (hl : ∀ t ∈ Icc 0 d, L ≤ s t - ρ + r * b t)
    (hm : max 0 (lossRate p ν r A S B L) * d ≤ row ρ σ (b 0) (s 0) p (a 0) ν r) :
    ∀ t ∈ Icc 0 d, 0 ≤ row ρ σ (b t) (s t) (p + ν * t) (a t) ν r := by
  intro t ht
  apply le_trans _ (row_lower_of_rates hp hν hr ht.1 (ha t ht) (hs t ht) (hb t ht) (hl t ht))
  exact sub_nonneg.mpr ((mul_le_mul (le_max_right _ _) ht.2 ht.1 (le_max_left _ _)).trans hm)

/-- The rate certificate and the physical evolution together imply safety.
No derivative of either disturbance is assumed. -/
theorem safe_on_of_reserve {ρ σ p ν r d A S B L : ℝ} {b s a w e : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hp : 0 ≤ p) (hν : 0 ≤ ν) (hr : 0 ≤ r)
    (hb₀ : 0 ≤ b 0) (hl₀ : 0 ≤ level ρ (b 0) (s 0) p)
    (db : ∀ t ∈ Icc 0 d, HasDerivWithinAt b (s t + w t) (Icc 0 d) t)
    (ds : ∀ t ∈ Icc 0 d, HasDerivWithinAt s (-a t - e t) (Icc 0 d) t)
    (hw : ∀ t ∈ Icc 0 d, w t ∈ Icc (-ρ) ρ)
    (he : ∀ t ∈ Icc 0 d, e t ∈ Icc (-σ) σ)
    (ha : ∀ t ∈ Icc 0 d, a t ≤ a 0 + A * t)
    (hs : ∀ t ∈ Icc 0 d, s 0 - S * t ≤ s t)
    (hb : ∀ t ∈ Icc 0 d, b 0 - B * t ≤ b t)
    (hl : ∀ t ∈ Icc 0 d, L ≤ s t - ρ + r * b t)
    (hm : max 0 (lossRate p ν r A S B L) * d ≤ row ρ σ (b 0) (s 0) p (a 0) ν r) :
    ∀ t ∈ Icc 0 d, 0 ≤ b t ∧ 0 ≤ p + ν * t ∧ 0 ≤ level ρ (b t) (s t) (p + ν * t) ∧
      0 ≤ s t + w t + (p + ν * t) * b t := by
  have dp (t : ℝ) : HasDerivAt (fun τ ↦ p + ν * τ) ν t := by
    have h := ((hasDerivAt_id' t).const_mul ν).const_add p
    rw [mul_one] at h
    exact h
  exact safe_on (p := fun t ↦ p + ν * t) (ν := fun _ ↦ ν) (r := fun _ ↦ r)
    hρ hσ hb₀ (by simpa using hp) (by simpa using hl₀) db ds
    (fun t _ ↦ (dp t).hasDerivWithinAt) hw he
    (fun _ ht ↦ add_nonneg hν (add_nonneg hp (mul_nonneg hν ht.1))) (fun _ _ ↦ hr)
    (row_on_of_reserve hp hν hr ha hs hb hl hm)

end RobustGap

end SafeAutonomyCBF.PACBF
