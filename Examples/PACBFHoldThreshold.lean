module

public import Examples.PACBFHoldReserve
public import Examples.PACBFHoldDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Least robust reserve for the first optimized hold

Changing the reserve changes the auxiliary command, but leaves the
optimal force and thus the set of physical paths fixed. Each path/time
pair contributes a lower bound. No compactness of the noise family or
attainment by a worst path is needed.
-/

open Set Examples.PACBFNoise
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFForce (start)

namespace Examples.PACBFHold

@[expose] public noncomputable section

def leverage (f : ℝ → ℝ × ℝ) (t : ℝ) :=
  gap table.l₀ (f t) + t * (rel table.vp (f t) - 2 + rStar * gap table.l₀ (f t))

theorem shift (m : ℝ) (f : ℝ → ℝ × ℝ) (t : ℝ) :
    margin m f t = margin 0 f t + m / 90 * leverage f t := by
  unfold margin penalty leverage SafeAutonomyCBF.PACBF.RobustGap.row
    SafeAutonomyCBF.PACBF.RobustGap.level
  rw [nu_eq m]
  ring

theorem leverage_pos {ω : Noise} {f : ℝ → ℝ × ℝ} (hf : Sol ω start uStar f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : 0 < leverage f t := by
  have hb := (segment_safe hf (le_refl 0) t ht).1
  have hb' : 0 < gap table.l₀ (f t) := by linarith
  have hs : -(654 / 100) ≤ rel table.vp (f t) := by
    simp only [rel, table]
    linarith [(speed_on hf t ht).2, ht.2]
  unfold leverage
  apply add_pos_of_pos_of_nonneg hb'
  apply mul_nonneg ht.1
  linarith [mul_le_mul_of_nonneg_right rStar_bounds.1 hb'.le]

def demands : Set ℝ := {x | ∃ (ω : Noise) (f : ℝ → ℝ × ℝ) (t : ℝ),
  Sol ω start uStar f ∧ t ∈ Icc (0 : ℝ) (1 / 10) ∧
    x = -(90 * margin 0 f t) / leverage f t}

def threshold := sSup demands

/-- Physical and auxiliary commands are held. Slacks may be refreshed. -/
def CoversFirst (m : ℝ) : Prop :=
  ∀ (ω : Noise) (f : ℝ → ℝ × ℝ), Sol ω start uStar f →
    ∀ t ∈ Icc (0 : ℝ) (1 / 10),
      ∃ δ, (current m f t).Feasible ((uStar, nu m), rStar, δ)

theorem demand_iff {m : ℝ} (hm : 0 ≤ m) : CoversFirst m ↔ m ∈ upperBounds demands := by
  constructor
  · rintro h _ ⟨ω, f, t, hf, ht, rfl⟩
    have hrow := (fixed_iff hm f ht.1).mp (h ω f hf t ht)
    rw [shift] at hrow
    exact (div_le_iff₀ (leverage_pos hf ht)).mpr (by linarith)
  · intro h ω f hf t ht
    apply (fixed_iff hm f ht.1).mpr
    rw [shift]
    have hu := (div_le_iff₀ (leverage_pos hf ht)).mp
      (h (show -(90 * margin 0 f t) / leverage f t ∈ demands from ⟨ω, f, t, hf, ht, rfl⟩))
    linarith

theorem demand_upper : (225 / 971 : ℝ) ∈ upperBounds demands := by
  have hm : (0 : ℝ) ≤ 225 / 971 := by norm_num
  apply (demand_iff hm).mp
  intro ω f hf t ht
  apply (fixed_iff hm f ht.1).mpr
  linarith [margin_lower hf hm t ht, ht.2]

theorem positive_demand : ∃ x ∈ demands, 0 < x := by
  obtain ⟨f, hf⟩ := exists_flow worst
  obtain ⟨ε, hε, hmax, hneg⟩ := worst_margin_failure hf
  obtain ⟨t, h₀, ht⟩ := exists_between hε
  have h : t ∈ Icc (0 : ℝ) (1 / 10) := ⟨h₀.le, ht.le.trans hmax⟩
  exact ⟨_, ⟨worst, f, t, hf, h, rfl⟩,
    div_pos (by linarith [hneg t ⟨h₀, ht⟩]) (leverage_pos hf h)⟩

theorem threshold_bounds : 0 < threshold ∧ threshold ≤ 225 / 971 := by
  obtain ⟨x, hx, hpos⟩ := positive_demand
  exact ⟨hpos.trans_le (le_csSup ⟨_, demand_upper⟩ hx), csSup_le ⟨x, hx⟩ demand_upper⟩

/-- The threshold itself works. Its upper bound need not be sharp. -/
theorem coversFirst_iff {m : ℝ} (hm : 0 ≤ m) : CoversFirst m ↔ threshold ≤ m := by
  rw [demand_iff hm]
  obtain ⟨x, hx, _⟩ := positive_demand
  exact ⟨fun h ↦ csSup_le ⟨x, hx⟩ h, fun h _ hy ↦ (le_csSup ⟨_, demand_upper⟩ hy).trans h⟩

theorem sharp : IsLeast {m : ℝ | 0 ≤ m ∧ CoversFirst m} threshold := by
  have hp := threshold_bounds.1.le
  exact ⟨⟨hp, (coversFirst_iff hp).mpr le_rfl⟩, fun _ h ↦ (coversFirst_iff h.1).mp h.2⟩

end

end Examples.PACBFHold
