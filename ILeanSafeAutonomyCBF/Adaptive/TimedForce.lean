module

public import ILeanSafeAutonomyCBF.Adaptive.Objective
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Time-varying physical force bounds (6.23)

The entire closed hold is checked, including the limit of the old
command at a switch. The control variable is a force in newtons.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace SafeAutonomyCBF.PACBF

/-- Brake and drive coefficients can vary independently. -/
structure ForceBounds where
  mass : ℝ
  gravity : ℝ
  brake : ℝ → ℝ
  drive : ℝ → ℝ
  mass_pos : 0 < mass
  gravity_pos : 0 < gravity
  brake_pos : ∀ t, 0 < brake t
  drive_pos : ∀ t, 0 < drive t
  brake_lip : ∃ K, LipschitzWith K brake
  drive_lip : ∃ K, LipschitzWith K drive

namespace ForceBounds

variable (B : ForceBounds)

def lower (t : ℝ) := -B.brake t * B.mass * B.gravity

def upper (t : ℝ) := B.drive t * B.mass * B.gravity

theorem lower_lip : ∃ K, LipschitzWith K B.lower := by
  obtain ⟨K, h⟩ := B.brake_lip
  have he : B.lower = (-(B.mass * B.gravity) • · : ℝ → ℝ) ∘ B.brake := by
    ext t
    simp only [lower, Function.comp_apply, smul_eq_mul]
    ring
  rw [he]
  exact ⟨_, (lipschitzWith_smul _).comp h⟩

theorem upper_lip : ∃ K, LipschitzWith K B.upper := by
  obtain ⟨K, h⟩ := B.drive_lip
  have he : B.upper = ((B.mass * B.gravity) • · : ℝ → ℝ) ∘ B.drive := by
    ext t
    simp only [upper, Function.comp_apply, smul_eq_mul]
    ring
  rw [he]
  exact ⟨_, (lipschitzWith_smul _).comp h⟩

/-- Interpret (6.23) as a one-dimensional instance of (6.17). -/
def box : TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower t _ := B.lower t
  upper t _ := B.upper t
  lower_lip _ := B.lower_lip
  upper_lip _ := B.upper_lip

theorem mem_iff (t u : ℝ) :
    u ∈ (B.box.atTime t).inputs ↔ u ∈ Icc (B.lower t) (B.upper t) :=
  ⟨fun h ↦ h (), fun h _ ↦ h⟩

/-- A feasible force at all times need not be a safe control. -/
theorem zero_mem (t : ℝ) : (0 : ℝ) ∈ (B.box.atTime t).inputs := by
  rw [mem_iff, mem_Icc, lower, upper, neg_mul, neg_mul]
  exact ⟨neg_nonpos.mpr (mul_pos (mul_pos (B.brake_pos t) B.mass_pos) B.gravity_pos).le,
    (mul_pos (mul_pos (B.drive_pos t) B.mass_pos) B.gravity_pos).le⟩

def Holds (a d u : ℝ) : Prop := ∀ t ∈ Icc a d, u ∈ (B.box.atTime t).inputs

/-- For a compact hold, two possibly different critical times characterize
every constant admissible command. -/
theorem exists_critical_times {a d : ℝ} (had : a ≤ d) :
    ∃ s ∈ Icc a d, ∃ t ∈ Icc a d, ∀ u,
      B.Holds a d u ↔ u ∈ Icc (B.lower s) (B.upper t) := by
  obtain ⟨_, hl⟩ := B.lower_lip
  obtain ⟨_, hu⟩ := B.upper_lip
  obtain ⟨s, hs, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr had) hl.continuous.continuousOn
  obtain ⟨t, ht, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr had) hu.continuous.continuousOn
  refine ⟨s, hs, t, ht, fun u ↦ ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩⟩
  · exact ⟨((B.mem_iff _ _).mp (h s hs)).1, ((B.mem_iff _ _).mp (h t ht)).2⟩
  · exact (B.mem_iff _ _).mpr ⟨(hmax hv).trans h.1, h.2.trans (hmin hv)⟩

/-- Weakening brake and drive authority makes the end box the tightest one. -/
theorem holds_iff_end {a d : ℝ} (had : a ≤ d)
    (hb : AntitoneOn B.brake (Icc a d)) (hc : AntitoneOn B.drive (Icc a d)) (u : ℝ) :
    B.Holds a d u ↔ u ∈ (B.box.atTime d).inputs := by
  have hd := right_mem_Icc.mpr had
  refine ⟨fun h ↦ h d hd, fun h t ht ↦ ?_⟩
  obtain ⟨hl, hu⟩ := (B.mem_iff _ _).mp h
  exact (B.mem_iff _ _).mpr
    ⟨le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (hb ht hd ht.2)) B.mass_pos.le)
      B.gravity_pos.le) hl,
     hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hc ht hd ht.2) B.mass_pos.le) B.gravity_pos.le)⟩

/-- Sufficient initial tightening using Lipschitz constants of the force
endpoints. Neither endpoint has to be monotone. -/
theorem holds_of_margin {a d u : ℝ} {L H : ℝ≥0}
    (hl : LipschitzOnWith L B.lower (Icc a d))
    (hh : LipschitzOnWith H B.upper (Icc a d))
    (hlo : B.lower a + L * (d - a) ≤ u)
    (hhi : u + H * (d - a) ≤ B.upper a) :
    B.Holds a d u := by
  intro t ht
  have ha := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hb := hl.le_add_mul ht ha
  have hc := hh.le_add_mul ha ht
  rw [dist_comm] at hc
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hb hc
  apply (B.mem_iff _ _).mpr
  exact ⟨by linarith [mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg],
    by linarith [mul_le_mul_of_nonneg_left ht.2 H.coe_nonneg]⟩

end ForceBounds

end SafeAutonomyCBF.PACBF
