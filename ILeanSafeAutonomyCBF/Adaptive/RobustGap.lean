module

public import ILeanSafeAutonomyCBF.Adaptive.WeightedChain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # A robust two-level gap constraint for §6.2.3

With gap b and nominal relative velocity s, take b' = s + w and s' = -a - e.
The first level uses the lower envelope s - ρ, not a derivative of w.
Both disturbance channels may vary throughout the hold.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF.RobustGap

/-- The state-only lower envelope of the disturbed first level. -/
def level (ρ b s p : ℝ) := s - ρ + p * b

/-- Smallest possible derivative of the envelope plus its terminal term
when p is nonnegative and (w,e) ranges over the full rectangle. -/
def row (ρ σ b s p acc ν r : ℝ) :=
  -acc - σ + ν * b + p * (s - ρ) + r * level ρ b s p

theorem level_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (b s p : ℝ) :
    0 ≤ level ρ b s p ↔ ∀ w ∈ Icc (-ρ) ρ, 0 ≤ s + w + p * b := by
  unfold level
  constructor
  · intro h w hw
    linarith [hw.1]
  · intro h
    simpa only [sub_eq_add_neg] using h (-ρ) (left_mem_Icc.mpr (neg_le_self hρ))

theorem row_iff {ρ σ p : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hp : 0 ≤ p)
    (b s acc ν r : ℝ) :
    0 ≤ row ρ σ b s p acc ν r ↔
      ∀ w ∈ Icc (-ρ) ρ, ∀ e ∈ Icc (-σ) σ,
      0 ≤ -acc - e + ν * b + p * (s + w) + r * level ρ b s p := by
  unfold row
  constructor
  · intro h w hw e he
    linarith [he.2, mul_le_mul_of_nonneg_left hw.1 hp]
  · intro h
    simpa only [sub_eq_add_neg] using h (-ρ) (left_mem_Icc.mpr (neg_le_self hρ))
      σ (right_mem_Icc.mpr (neg_le_self hσ))

/-- The robust row is obtained by subtracting an exact state-dependent
reserve from the nominal PACBF row. -/
theorem row_eq (ρ σ b s p acc ν r : ℝ) :
    row ρ σ b s p acc ν r =
      -acc + (p + r) * s + (ν + r * p) * b - (σ + (p + r) * ρ) := by
  unfold row level
  ring

/-- Hold safety on a genuine segment. The two disturbances need no
derivatives. Initial membership includes the tightened first level. -/
theorem safe_on {a d ρ σ : ℝ} {b s p acc ν r w e : ℝ → ℝ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hb : 0 ≤ b a) (hp : 0 ≤ p a) (hl : 0 ≤ level ρ (b a) (s a) (p a))
    (db : ∀ t ∈ Icc a d, HasDerivWithinAt b (s t + w t) (Icc a d) t)
    (ds : ∀ t ∈ Icc a d, HasDerivWithinAt s (-acc t - e t) (Icc a d) t)
    (dp : ∀ t ∈ Icc a d, HasDerivWithinAt p (ν t) (Icc a d) t)
    (hw : ∀ t ∈ Icc a d, w t ∈ Icc (-ρ) ρ)
    (he : ∀ t ∈ Icc a d, e t ∈ Icc (-σ) σ)
    (ha : ∀ t ∈ Icc a d, 0 ≤ ν t + p t)
    (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, 0 ≤ row ρ σ (b t) (s t) (p t) (acc t) (ν t) (r t)) :
    ∀ t ∈ Icc a d, 0 ≤ b t ∧ 0 ≤ p t ∧ 0 ≤ level ρ (b t) (s t) (p t) ∧
      0 ≤ s t + w t + p t * b t := by
  have hpp := weighted_nonneg (p := fun _ ↦ 1) (α := id) hp dp
    (fun _ hx ↦ hx.le) (fun _ _ ↦ zero_le_one) (by simpa using ha)
  let L := fun t ↦ level ρ (b t) (s t) (p t)
  have dl : ∀ t ∈ Icc a d, HasDerivWithinAt L
      (-acc t - e t + ν t * b t + p t * (s t + w t)) (Icc a d) t := by
    intro t ht
    rw [add_assoc]
    exact ((ds t ht).sub_const ρ).add ((dp t ht).mul (db t ht))
  have hL := weighted_nonneg (α := id) (y := L) hl dl (fun _ hx ↦ hx.le) hr
    (fun t ht ↦ (row_iff hρ hσ (hpp t ht) _ _ _ _ _).mp (hu t ht) _ (hw t ht) _ (he t ht))
  have hbottom := fun t ht ↦ (level_iff hρ (b t) (s t) (p t)).mp (hL t ht) _ (hw t ht)
  have hbb := weighted_nonneg (α := id) hb db (fun _ hx ↦ hx.le) hpp hbottom
  exact fun t ht ↦ ⟨hbb t ht, hpp t ht, hL t ht, hbottom t ht⟩

end SafeAutonomyCBF.PACBF.RobustGap
