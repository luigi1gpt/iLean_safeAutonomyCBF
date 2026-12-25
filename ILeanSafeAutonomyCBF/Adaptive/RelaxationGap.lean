module

public import ILeanSafeAutonomyCBF.Adaptive.WeightedChain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Two coupled second-order gap constraints in §6.3.3

The plant satisfies b' = s + w and s' = -a - e. The auxiliary integrator
has r' = q and q' = ν. Each chain has its own constant linear gains.
The tightened first level is a state function, so w need not be smooth.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.RACBF.Gap

/-- Lower envelope of the first level of b − r over all velocity errors. -/
def level (k₁ ρ b s r q : ℝ) := s - ρ - q + k₁ * (b - r)

/-- The main terminal row with the two disturbance allowances. -/
def main (k₁ k₂ ρ σ b s r q a ν : ℝ) :=
  -a - σ - ν + (k₁ + k₂) * (s - ρ - q) + k₁ * k₂ * (b - r)

/-- The auxiliary terminal row enforces the shifted constraint r ≥ ra. -/
def aux (j₁ j₂ ra r q ν : ℝ) := ν + (j₁ + j₂) * q + j₁ * j₂ * (r - ra)

/-- The first level is nonnegative for all errors exactly when its lower
envelope is nonnegative. -/
theorem level_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (k₁ b s r q : ℝ) :
    0 ≤ level k₁ ρ b s r q ↔ ∀ w ∈ Icc (-ρ) ρ, 0 ≤ s + w - q + k₁ * (b - r) := by
  unfold level
  constructor
  · intro h w hw
    linarith [hw.1]
  · intro h
    simpa only [sub_eq_add_neg] using h (-ρ) (left_mem_Icc.mpr (neg_le_self hρ))

/-- For a fixed decision the lower corner in velocity and upper corner in
acceleration attain the worst derivative of the state-only first level. -/
theorem main_iff {k₁ ρ σ : ℝ} (hk : 0 ≤ k₁) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (k₂ b s r q a ν : ℝ) :
    0 ≤ main k₁ k₂ ρ σ b s r q a ν ↔
      ∀ w ∈ Icc (-ρ) ρ, ∀ e ∈ Icc (-σ) σ,
      0 ≤ -a - e - ν + k₁ * (s + w - q) + k₂ * level k₁ ρ b s r q := by
  unfold main level
  constructor
  · intro h w hw e he
    linarith [he.2, mul_le_mul_of_nonneg_left hw.1 hk]
  · intro h
    linarith [h (-ρ) (left_mem_Icc.mpr (neg_le_self hρ))
      σ (right_mem_Icc.mpr (neg_le_self hσ))]

/-- Safety along each actual disturbed solution. The controller must enforce
both rows throughout the interval. The conclusion retains both first levels
for restarting on the next interval, as well as the physical gap reserve. -/
theorem safe_on {c d k₁ k₂ j₁ j₂ ρ σ ra : ℝ} {b s r q a ν w e : ℝ → ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hj₁ : 0 ≤ j₁) (hj₂ : 0 ≤ j₂)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hb : r c ≤ b c) (hl : 0 ≤ level k₁ ρ (b c) (s c) (r c) (q c))
    (hr : ra ≤ r c) (hq : 0 ≤ q c + j₁ * (r c - ra))
    (db : ∀ t ∈ Icc c d, HasDerivWithinAt b (s t + w t) (Icc c d) t)
    (ds : ∀ t ∈ Icc c d, HasDerivWithinAt s (-a t - e t) (Icc c d) t)
    (dr : ∀ t ∈ Icc c d, HasDerivWithinAt r (q t) (Icc c d) t)
    (dq : ∀ t ∈ Icc c d, HasDerivWithinAt q (ν t) (Icc c d) t)
    (hw : ∀ t ∈ Icc c d, w t ∈ Icc (-ρ) ρ)
    (he : ∀ t ∈ Icc c d, e t ∈ Icc (-σ) σ)
    (hm : ∀ t ∈ Icc c d, 0 ≤ main k₁ k₂ ρ σ (b t) (s t) (r t) (q t) (a t) (ν t))
    (hu : ∀ t ∈ Icc c d, 0 ≤ aux j₁ j₂ ra (r t) (q t) (ν t)) :
    ∀ t ∈ Icc c d, r t ≤ b t ∧ 0 ≤ level k₁ ρ (b t) (s t) (r t) (q t) ∧
      ra ≤ r t ∧ 0 ≤ q t + j₁ * (r t - ra) ∧ ra ≤ b t ∧
      0 ≤ s t + w t - q t + k₁ * (b t - r t) := by
  let L := fun t ↦ level k₁ ρ (b t) (s t) (r t) (q t)
  have dl : ∀ t ∈ Icc c d, HasDerivWithinAt L
      (-a t - e t - ν t + k₁ * (s t + w t - q t)) (Icc c d) t := by
    intro t ht
    exact (((ds t ht).sub_const ρ).sub (dq t ht)).add
      (((db t ht).sub (dr t ht)).const_mul k₁)
  have hL := PACBF.weighted_nonneg (α := id) (y := L) (p := fun _ ↦ k₂) hl dl
    (fun _ hx ↦ hx.le) (fun _ _ ↦ hk₂)
    (fun t ht ↦ (main_iff hk₁ hρ hσ _ _ _ _ _ _ _).mp (hm t ht) _ (hw t ht) _ (he t ht))
  have hbottom := fun t ht ↦ (level_iff hρ _ _ _ _ _).mp (hL t ht) _ (hw t ht)
  have hbr := PACBF.weighted_nonneg (α := id) (p := fun _ ↦ k₁)
    (y := fun t ↦ b t - r t) (dy := fun t ↦ s t + w t - q t) (sub_nonneg.mpr hb)
    (fun t ht ↦ (db t ht).sub (dr t ht)) (fun _ hx ↦ hx.le) (fun _ _ ↦ hk₁) hbottom
  have hQ := PACBF.weighted_nonneg (α := id) (p := fun _ ↦ j₂)
    (y := fun t ↦ q t + j₁ * (r t - ra)) (dy := fun t ↦ ν t + j₁ * q t) hq
    (fun t ht ↦ (dq t ht).add (((dr t ht).sub_const ra).const_mul j₁))
    (fun _ hx ↦ hx.le) (fun _ _ ↦ hj₂) (by
      intro t ht
      dsimp only [id]
      have h := hu t ht
      unfold aux at h
      linarith)
  have hra := PACBF.weighted_nonneg (α := id) (p := fun _ ↦ j₁)
    (y := fun t ↦ r t - ra) (dy := q) (sub_nonneg.mpr hr)
    (fun t ht ↦ (dr t ht).sub_const ra) (fun _ hx ↦ hx.le) (fun _ _ ↦ hj₁) hQ
  intro t ht
  have rb := sub_nonneg.mp (hbr t ht)
  have rr := sub_nonneg.mp (hra t ht)
  exact ⟨rb, hL t ht, rr, hQ t ht, rr.trans rb, hbottom t ht⟩

end SafeAutonomyCBF.RACBF.Gap
