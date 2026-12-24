module

public import Examples.PACBFACC
public import Examples.PACBFNoiseFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A pathwise ACC fallback for bounded noise, §6.2.3

Keep the first penalty at 0.1. Brake for 80 samples, then use a
two-level speed feedback. This is an explicit feasible selection,
without an assertion of cost optimality. All times below are local
to a single 0.1 s hold, except for the physical force limits.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFNoise

namespace Examples.PACBFACC

@[expose] public noncomputable section

/-- The interval needed by this policy, in newtons. -/
def Covers (B : ForceBounds) : Prop :=
  ∀ t, B.lower t ≤ -2475 ∧ 1650 ≤ B.upper t

theorem covers_ramp : Covers PACBFForce.limits := by
  intro t
  have h := (PACBFForce.cd_bounds t).1
  norm_num [ForceBounds.lower, ForceBounds.upper, PACBFForce.limits, table]
  linarith

/-- Figure 6.4 uses c_d = 0.23. -/
def noisyRoad : ForceBounds :=
  { PACBFForce.limits with
    brake := fun _ ↦ 23 / 100
    brake_pos := fun _ ↦ by norm_num
    brake_lip := ⟨_, LipschitzWith.const _⟩ }

theorem covers_noisy : Covers noisyRoad := by
  intro t
  norm_num [ForceBounds.lower, ForceBounds.upper, noisyRoad, PACBFForce.limits, table]

def force (k : ℕ) (v : ℝ) : ℝ :=
  if k < 80 then -2475 else if v ≤ 6 then 1650 else -1650

def speeds (k : ℕ) (v : ℝ) : Prop :=
  if k < 80 then 20 - 21 / 100 * k ≤ v ∧ v ≤ 20 - (k : ℝ) / 10
  else 3 ≤ v ∧ v ≤ 12

theorem force_range (k : ℕ) (v : ℝ) : force k v ∈ Icc (-2475) 1650 := by
  unfold force
  split_ifs <;> norm_num [mem_Icc]

theorem legal {B : ForceBounds} (h : Covers B) (t : ℝ) (k : ℕ) (v : ℝ) :
    force k v ∈ (B.box.atTime t).inputs :=
  (B.mem_iff t _).mpr ⟨(h t).1.trans (force_range k v).1,
    (force_range k v).2.trans (h t).2⟩

theorem speed_range {k : ℕ} {v : ℝ} (h : speeds k v) : v ∈ Icc 3 20 := by
  unfold speeds at h
  split at h
  · next hk =>
      have hn : (k : ℝ) < 80 := by exact_mod_cast hk
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · constructor <;> linarith

/-- The speed envelope needed to certify the held barrier row. -/
def Band (u v : ℝ) : Prop :=
  v ∈ Icc 3 20 ∧ (u = -2475 ∨ (u = -1650 ∧ v ≤ 12) ∨ (u = 1650 ∧ v ≤ 31 / 5))

theorem start_band {k : ℕ} {v : ℝ} (h : speeds k v) : Band (force k v) v := by
  refine ⟨speed_range h, ?_⟩
  by_cases hk : k < 80
  · exact Or.inl (ite_eq_left hk)
  rw [force, ite_eq_right hk]
  rw [speeds, ite_eq_right hk] at h
  split
  · right; right; exact ⟨rfl, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, h.2⟩)

variable {k : ℕ} {x : ℝ × ℝ} {ω : Noise} {f : ℝ → ℝ × ℝ}

theorem band_on (h : speeds k x.1) (hf : Sol ω x (force k x.1) f)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 10)) :
    Band (force k x.1) (f t).1 := by
  obtain ⟨hl, hu⟩ := speed_bounds hf (speed_range h) (force_range _ _) t ht
  obtain ⟨ht₀, ht₁⟩ := ht
  unfold speeds at h
  unfold force at hl hu ⊢
  split_ifs at h hl hu ⊢ with hk hv
  · have hn : (k : ℝ) ≤ 79 := by exact_mod_cast (show k ≤ 79 by omega)
    refine ⟨⟨?_, ?_⟩, Or.inl rfl⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩ <;> linarith
  · refine ⟨⟨?_, ?_⟩, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩ <;> linarith

theorem speed_next (h : speeds k x.1) (hf : Sol ω x (force k x.1) f) :
    speeds (k + 1) (f (1 / 10)).1 := by
  obtain ⟨hl, hu⟩ := speed_bounds hf (speed_range h) (force_range _ _)
    (1 / 10) (right_mem_Icc.mpr (by norm_num))
  by_cases hk : k < 80
  · rw [speeds, ite_eq_left hk] at h
    rw [force, ite_eq_left hk] at hl hu
    rw [speeds, Nat.cast_add, Nat.cast_one]
    split
    · constructor <;> linarith
    · have hn : (k : ℝ) = 79 := by exact_mod_cast (show k = 79 by omega)
      constructor <;> linarith
  · rw [speeds, ite_eq_right hk] at h
    rw [force, ite_eq_right hk] at hl hu
    rw [speeds, ite_eq_right (by omega)]
    split_ifs at hl hu <;> constructor <;> linarith

def gapOK (x : ℝ × ℝ) : Prop :=
  0 ≤ gap table.l₀ x ∧ 0 ≤ RobustGap.level 2 (gap table.l₀ x) (rel table.vp x) (1 / 10)

def residual (x : ℝ × ℝ) (u r : ℝ) :=
  RobustGap.row 2 (9 / 20) (gap table.l₀ x) (rel table.vp x) (1 / 10)
    (table.acceleration x.1 u) 0 r

private theorem drag {v : ℝ} (hv : v ∈ Icc 3 20) : 0 ≤ table.resistance v := by
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv.1
  rw [← table.moving_eq hv']
  unfold ACCResistance.Model.movingResistance
  exact add_nonneg (add_nonneg table.coulomb_pos.le
    (mul_nonneg table.viscous_pos.le hv'.le)) (mul_nonneg table.drag_pos.le (sq_nonneg _))

theorem braking_row {u : ℝ} (h : Band u x.1) (hu : u ≤ 0) : 0 ≤ residual x u 0 := by
  have hd := drag h.1
  simp only [residual, RobustGap.row, ACCResistance.Model.acceleration, rel,
    show table.mass = 1650 from rfl, show table.vp = 1389 / 100 from rfl,
    zero_mul, add_zero]
  have hv := h.1.2
  rcases h.2 with h | h | h <;> linarith

theorem driving_row {u : ℝ} (h : Band u x.1) (hu : 0 < u) (hb : 0 ≤ gap table.l₀ x) :
    0 ≤ residual x u 1 := by
  have hd := drag h.1
  simp only [residual, RobustGap.row, RobustGap.level, ACCResistance.Model.acceleration, rel,
    show table.mass = 1650 from rfl, show table.vp = 1389 / 100 from rfl]
  rcases h.2 with h | h | h <;> linarith

theorem selected_row {u : ℝ} (h : Band u x.1) (hs : gapOK x) : 0 ≤ residual x u 1 := by
  rcases le_or_gt u 0 with hu | hu
  · have h₀ := braking_row h hu
    unfold residual RobustGap.row at h₀ ⊢
    linarith [hs.2]
  · exact driving_row h hu hs.1

end

end Examples.PACBFACC
