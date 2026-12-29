module

public import ILeanSafeAutonomyCBF.EventDriven.GapProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Speed envelopes for the ACC robust row (§7.3)

Keep the independent closed box from GapProgram. A lower bound can certify
the inequality for every reading. A greatest lower bound makes the test
exact even when no speed attains it. Neither assertion constructs a solution.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven.Gap

/-- Image of the only non-affine term of the robust row. -/
def Model.speedTerms (A : Model) (B : Box) : Set ℝ :=
  (fun v ↦ A.drag v / A.mass - 2 * v) '' B.speeds

/-- Contribution of the four remaining coordinates at their lower faces. -/
def Model.boxOffset (A : Model) (B : Box) : ℝ :=
  -A.h₁ - B.μ + 2 * (A.h₂ + A.lead - B.ν) + B.z - B.sz - B.w

variable {A : Model} {B : Box} {v u L : ℝ}

theorem Minimum.isGLB (hm : Minimum A B v) :
    IsGLB (A.speedTerms B) (A.drag v / A.mass - 2 * v) := by
  constructor
  · rintro _ ⟨w, hw, rfl⟩
    exact hm.2 w hw
  · exact fun _ h ↦ h ⟨v, hm.1, rfl⟩

theorem Box.contains_corner (hv : v ∈ B.speeds) : B.Contains (B.corner v) := by
  obtain ⟨_, _, hw, hr, hd⟩ := B.radii
  have hv' : B.v - B.sv ≤ v ∧ v ≤ B.v + B.sv := hv
  simp only [Box.Contains, Box.corner, abs_neg, abs_of_nonneg hw,
    abs_of_nonneg hr, abs_of_nonneg hd, le_refl, and_true]
  exact ⟨abs_le.mpr (by constructor <;> linarith), abs_le.mpr (by constructor <;> linarith)⟩

/-- Every threshold, not just zero, can be tested on the speed image.
All corner speeds used in the forward implication are in the box. -/
theorem row_bound_iff (A : Model) (B : Box) (u c : ℝ) :
    (∀ p, B.Contains p → c ≤ A.row p u) ↔
      c + u / A.mass - A.boxOffset B ∈ lowerBounds (A.speedTerms B) := by
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    have hc := h _ (Box.contains_corner hv)
    simp only [Model.row, Model.second, Model.rate, Reading.gap, Box.corner,
      Model.boxOffset] at hc ⊢
    linarith only [hc]
  · rintro h p ⟨hv, hz, he, hr, hd⟩
    have hs : p.v ∈ B.speeds := by
      obtain ⟨hl, hu⟩ := abs_le.mp hv
      exact ⟨by linarith, by linarith⟩
    have hf : c + u / A.mass - A.boxOffset B ≤ A.drag p.v / A.mass - 2 * p.v :=
      h ⟨p.v, hs, rfl⟩
    simp only [Model.row, Model.second, Model.rate, Reading.gap, Model.boxOffset] at hf ⊢
    linarith only [hf, (abs_le.mp hz).1, (abs_le.mp he).1,
      (abs_le.mp hr).1, (abs_le.mp hd).1]

/-- A certificate for L transfers to a bound on the entire robust row. -/
theorem row_of_lower (hL : L ∈ lowerBounds (A.speedTerms B)) (u : ℝ) :
    ∀ p, B.Contains p → L + A.boxOffset B - u / A.mass ≤ A.row p u := by
  rw [row_bound_iff, show L + A.boxOffset B - u / A.mass + u / A.mass -
    A.boxOffset B = L by ring]
  exact hL

/-- The inferred bound is sharp for the independent box, even for
discontinuous resistance and an unattained infimum. -/
theorem row_isGLB (hL : IsGLB (A.speedTerms B) L) (u : ℝ) :
    IsGLB ((fun p ↦ A.row p u) '' {p | B.Contains p}) (L + A.boxOffset B - u / A.mass) := by
  constructor
  · rintro _ ⟨p, hp, rfl⟩
    exact row_of_lower hL.1 u p hp
  · intro c hc
    have h := (row_bound_iff A B u c).mp (fun p hp ↦ hc ⟨p, hp, rfl⟩)
    linarith only [hL.2 h]

/-- No strict margin is lost when a zero infimum is not attained. -/
theorem robust_iff_glb (hL : IsGLB (A.speedTerms B) L) :
    (∀ p, B.Contains p → 0 ≤ A.row p u) ↔ u ≤ (L + A.boxOffset B) * A.mass := by
  rw [← div_le_iff₀ A.positive]
  constructor
  · intro h
    have hb := hL.2 ((row_bound_iff A B u 0).mp h)
    linarith only [hb]
  · exact fun h p hp ↦ (sub_nonneg.mpr h).trans (row_of_lower hL.1 u p hp)

end SafeAutonomyCBF.EventDriven.Gap
