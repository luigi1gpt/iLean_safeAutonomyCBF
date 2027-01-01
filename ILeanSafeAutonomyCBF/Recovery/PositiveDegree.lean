module

public import ILeanSafeAutonomyCBF.Recovery.Deadline
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Positive degree and the rows of (8.39)–(8.40)

The jet is evaluated on the actual trajectory. The index m is a sentinel:
it says nothing about the sign, or attainability, of the highest derivative.
The row function takes an explicit slope so that it never assigns a default
derivative to a discontinuous signal at a switch.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery

/-- The actual derivative chain on a single closed execution interval. -/
def JetOn (m : ℕ) (y : ℕ → ℝ → ℝ) (a d : ℝ) : Prop :=
  ∀ i < m, ∀ t ∈ Icc a d, HasDerivWithinAt (y i) (y (i + 1) t) (Icc a d) t

private theorem witness (m : ℕ) (y : ℕ → ℝ → ℝ) (t : ℝ) :
    ∃ i, i = m ∨ (i < m ∧ 0 < y i t) := ⟨m, Or.inl rfl⟩

/-- Definition 8.1. Test levels zero through m-1, then use m as the fallback. -/
def positiveDegree (m : ℕ) (y : ℕ → ℝ → ℝ) (t : ℝ) : ℕ :=
  Nat.find (show ∃ i, i = m ∨ (i < m ∧ 0 < y i t) from ⟨m, Or.inl rfl⟩)

/-- One row of (8.40). The book numbers rows from one. -/
def activeLayer (r i : ℕ) (ε : ℝ) (gain : ℝ → ℝ) (value slope : ℝ) : ℝ :=
  if i < r then slope else if i = r then slope - ε else slope + gain value

/-- Pointwise reading of (8.40) with the degree recomputed at time t. -/
def liveLayer (m : ℕ) (y : ℕ → ℝ → ℝ) (t : ℝ) (i : ℕ) (ε : ℝ)
    (gain : ℝ → ℝ) (value slope : ℝ) : ℝ :=
  activeLayer (positiveDegree m y t) i ε gain value slope

variable {m r i : ℕ} {y : ℕ → ℝ → ℝ} {t : ℝ}

private theorem found :
    positiveDegree m y t = m ∨
      positiveDegree m y t < m ∧ 0 < y (positiveDegree m y t) t :=
  Nat.find_spec (witness m y t)

theorem positiveDegree_le (m : ℕ) (y : ℕ → ℝ → ℝ) (t : ℝ) :
    positiveDegree m y t ≤ m :=
  (found (m := m) (y := y) (t := t)).elim le_of_eq (fun h ↦ h.1.le)

theorem positiveDegree_le_of_pos (hi : i < m) (hp : 0 < y i t) :
    positiveDegree m y t ≤ i :=
  Nat.find_min' (witness m y t) (Or.inr ⟨hi, hp⟩)

theorem nonpos_before (hi : i < positiveDegree m y t) : y i t ≤ 0 :=
  le_of_not_gt fun hp ↦ hi.not_ge (positiveDegree_le_of_pos
    (hi.trans_le (positiveDegree_le m y t)) hp)

theorem positiveDegree_eq_iff (hr : r < m) :
    positiveDegree m y t = r ↔ 0 < y r t ∧ ∀ i < r, y i t ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨(found.resolve_left hr.ne).2, fun _ hi ↦ nonpos_before hi⟩
  · rintro ⟨hp, hn⟩
    refine le_antisymm (positiveDegree_le_of_pos hr hp) (le_of_not_gt fun h ↦ ?_)
    exact (hn _ h).not_gt (found.resolve_left (h.trans hr).ne).2

theorem positiveDegree_eq_top_iff :
    positiveDegree m y t = m ↔ ∀ i < m, y i t ≤ 0 := by
  constructor
  · intro h i hi
    exact nonpos_before (m := m) (h.symm ▸ hi)
  · intro hn
    exact found.resolve_right fun h ↦ (hn _ h.1).not_gt h.2

theorem positiveDegree_zero_iff (hm : 0 < m) :
    positiveDegree m y t = 0 ↔ 0 < y 0 t := by
  simp [positiveDegree_eq_iff hm]

theorem positiveDegree_lt_iff (hr : r ≤ m) :
    positiveDegree m y t < r ↔ ∃ i < r, 0 < y i t := by
  constructor
  · intro h
    exact ⟨_, h, (found.resolve_left (h.trans_le hr).ne).2⟩
  · rintro ⟨i, hi, hp⟩
    exact (positiveDegree_le_of_pos (hi.trans_le hr) hp).trans_lt hi

/-- For 0 < r < m, merely positive raw data need not clear ε. -/
theorem live_critical_iff (h : positiveDegree m y t = r) (ε : ℝ)
    (gain : ℝ → ℝ) (v : ℝ) :
    0 < liveLayer m y t r ε gain v (y r t) ↔ ε < y r t := by
  simp [liveLayer, activeLayer, h, sub_pos]

end SafeAutonomyCBF.Recovery
