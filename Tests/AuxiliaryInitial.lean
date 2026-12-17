module

import all Tests.Counterexamples.AuxiliaryBounds
import Mathlib.Tactic.Linarith

/-! # Complete initial conditions for the system of counterexample 42

Keep the double integrator, the box [0,2], both identity gains and the
feedback ν = −2w − z. The initial velocity determines the two extra
conditions. In this model those conditions also control the entire state.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator AuxiliaryBoundsCounterexample

namespace AuxiliaryInitial

noncomputable section

/-- Solution from an arbitrary pair of initial position and velocity. -/
def orbit (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((x.1 + (x.1 + x.2) * t) * Real.exp (-t),
    (x.2 - (x.1 + x.2) * t) * Real.exp (-t))

theorem initial (x : ℝ × ℝ) : orbit x 0 = x := by simp [orbit]

theorem solution (x : ℝ × ℝ) :
    IsSolutionFrom (integrator.closedLoop feedback) (orbit x) 0 := by
  intro t _
  have ht := (hasDerivAt_id' t).const_mul (x.1 + x.2)
  have he := (hasDerivAt_id' t).neg.exp
  have hz := (ht.const_add x.1).mul he
  have hw := (ht.const_sub x.2).mul he
  convert (hz.prodMk hw).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [closedLoop, feedback, orbit, integrator] <;> ring

theorem original_path : orbit (1, -3) = path := by
  funext t
  ext <;> simp [orbit, path] <;> ring

theorem side_iff (a c t : ℝ) (x : ℝ × ℝ) :
    x ∈ integrator.hocbfRegion (line a c) unitGain 2 t ↔
      0 ≤ a * x.1 + c ∧ 0 ≤ a * x.2 + (a * x.1 + c) := by
  rw [mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · intro h i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h.1
    · rw [first]
      exact h.2

theorem region_iff (t : ℝ) (x : ℝ × ℝ) :
    x ∈ B.region integrator t ↔ x.1 ∈ Icc (0 : ℝ) 2 ∧ x.1 + x.2 ∈ Icc (0 : ℝ) 2 := by
  have h : x ∈ B.region integrator t ↔
      x ∈ integrator.hocbfRegion (line 1 0) unitGain 2 t ∧
      x ∈ integrator.hocbfRegion (line (-1) 2) unitGain 2 t := by
    rw [← lower, ← upper]
    constructor
    · exact fun h ↦ ⟨h () false, h () true⟩
    · rintro ⟨hl, hu⟩ ⟨⟩ s
      cases s
      · exact hl
      · exact hu
  rw [h, side_iff, side_iff, mem_Icc, mem_Icc]
  constructor <;> rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ <;> constructor <;> constructor <;> linarith

/-- At fixed z in the physical box the admissible velocity interval has length two. -/
theorem velocity_iff {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (w t : ℝ) :
    (z, w) ∈ B.region integrator t ↔ w ∈ Icc (-z) (2 - z) := by
  rw [region_iff, and_iff_right hz, mem_Icc, mem_Icc]
  dsimp
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem norm_le {t : ℝ} {x : ℝ × ℝ} (hx : x ∈ B.region integrator t) : ‖x‖ ≤ 2 := by
  obtain ⟨⟨hz, hz'⟩, ⟨hw, hw'⟩⟩ := (region_iff t x).mp hx
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem stays {x : ℝ × ℝ} (hx : x ∈ B.region integrator 0) :
    ∀ t ≥ (0 : ℝ), orbit x t ∈ B.region integrator t :=
  chains.stays sign (solution x) (by rwa [initial]) (fun _ _ ↦ feasible _)

/-- Both margins and both intermediate levels start at exactly one. -/
theorem levels_one (s : Bool) (i : ℕ) (hi : i < 2) :
    integrator.hocbfPsi (B.margin () s) (B.gain () s) i (0, 1, 0) = 1 := by
  change integrator.hocbfPsi (B.margin () s) unitGain i (0, 1, 0) = 1
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · cases s <;> norm_num [B, AuxiliaryBounds.margin]
  · cases s
    · rw [lower, first]
      norm_num
    · rw [upper, first]
      norm_num

theorem good_start : ((1, 0) : ℝ × ℝ) ∈ B.region integrator 0 := by
  rintro ⟨⟩ s i hi
  exact zero_le_one.trans (levels_one s i hi).ge

theorem positive_example :
    IsSolutionFrom (integrator.closedLoop feedback) (orbit (1, 0)) 0 ∧
    orbit (1, 0) 0 = (1, 0) ∧
    ∀ t ≥ (0 : ℝ), orbit (1, 0) t ∈ B.region integrator t ∧
      orbit (1, 0) t ∈ B.box ∧ ‖orbit (1, 0) t‖ ≤ 2 := by
  refine ⟨solution _, initial _, ?_⟩
  intro t ht
  have h := stays good_start t ht
  exact ⟨h, AuxiliaryBounds.region_subset_box (fun j ↦ (chains j false).degree.pos) h, norm_le h⟩

end
end AuxiliaryInitial
