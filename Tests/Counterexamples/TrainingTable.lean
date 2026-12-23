module

import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 117: the eight columns of Table 5.1

Integers encode the *printed* rates in thousandths and distance in tenths
of a metre. They are neither raw counts nor an assumption about test-set
pairing. No implication about retraining or a population is made here.
-/

namespace TrainingTable

structure Column where
  samples : ℕ
  accuracy : ℕ
  better : ℕ
  worse : ℕ
  distance : ℕ

/-- In order of increasing training size, from 500 through 4000. -/
def col : Fin 8 → Column
  | 0 => ⟨500, 879, 210, 270, 46⟩
  | 1 => ⟨1000, 927, 248, 190, 46⟩
  | 2 => ⟨1500, 939, 254, 232, 46⟩
  | 3 => ⟨2000, 953, 252, 204, 48⟩
  | 4 => ⟨2500, 960, 244, 218, 46⟩
  | 5 => ⟨3000, 963, 282, 218, 46⟩
  | 6 => ⟨3500, 966, 288, 240, 46⟩
  | 7 => ⟨4000, 970, 266, 240, 46⟩

def gdDistance : ℕ := 46

/-- Check the ranges, disjoint better/worse fractions and the exceptional
distance column without treating the remainder as recorded raw ties. -/
theorem columns : ∀ i : Fin 8, (col i).samples = 500 * (i.val + 1) ∧
    (col i).accuracy ≤ 1000 ∧ (col i).better + (col i).worse ≤ 1000 ∧
    (col i).distance = (if (col i).samples = 2000 then 48 else gdDistance) := by
  decide

theorem accuracy_rises : ∀ i j : Fin 8,
    (col i).samples < (col j).samples → (col i).accuracy < (col j).accuracy := by
  decide

/-- The strongest printed accuracy and the largest printed advantage
occur in different columns. -/
theorem distinct_peaks : ∀ i : Fin 8,
    (i ≠ 7 → (col i).accuracy < (col 7).accuracy) ∧
    (i ≠ 6 → (col i).better < (col 6).better) := by
  decide

/-- These two universal implications are claims about these columns only. -/
def BetterMonotone : Prop :=
  ∀ i j, (col i).accuracy < (col j).accuracy → (col i).better ≤ (col j).better

def DistanceAntitone : Prop :=
  ∀ i j, (col i).accuracy < (col j).accuracy → (col j).distance ≤ (col i).distance

theorem counterexample117 :
    (col 6).samples = 3500 ∧ (col 7).samples = 4000 ∧
    (col 6).accuracy + 4 = (col 7).accuracy ∧ (col 7).better + 22 = (col 6).better ∧
    (col 6).worse = (col 7).worse ∧ (col 6).distance = (col 7).distance ∧
    (col 2).samples = 1500 ∧ (col 3).samples = 2000 ∧
    gdDistance < (col 3).distance ∧ ¬ BetterMonotone ∧ ¬ DistanceAntitone := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · intro h
    exact (by decide : (col 7).better < (col 6).better).not_ge (h 6 7 (by decide))
  · intro h
    exact (by decide : (col 2).distance < (col 3).distance).not_ge (h 2 3 (by decide))

/-- Optional sensitivity check: even an error of half a printed unit on
each side leaves both strict comparisons intact. -/
def Near (x : ℝ) (v : ℕ) : Prop :=
  (v : ℝ) / 1000 - 0.0005 ≤ x ∧ x ≤ (v : ℝ) / 1000 + 0.0005

theorem robust_reversal {a b s t : ℝ}
    (ha : Near a (col 6).accuracy) (hb : Near b (col 7).accuracy)
    (hs : Near s (col 6).better) (ht : Near t (col 7).better) :
    0.003 ≤ b - a ∧ 0.021 ≤ s - t := by
  have h₁ := ha.2
  have h₂ := hb.1
  have h₃ := hs.1
  have h₄ := ht.2
  change a ≤ (966 : ℝ) / 1000 + 0.0005 at h₁
  change (970 : ℝ) / 1000 - 0.0005 ≤ b at h₂
  change (288 : ℝ) / 1000 - 0.0005 ≤ s at h₃
  change t ≤ (266 : ℝ) / 1000 + 0.0005 at h₄
  constructor <;> linarith

end TrainingTable
