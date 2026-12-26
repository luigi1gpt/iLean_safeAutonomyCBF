module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A one-second hold that spends its entire reserve

The physical gap decreases quadratically. The nominal acceleration varies
and its disturbance moves from one endpoint of the box to the other.
All gains, disturbance radii and the selected penalty rate are one.
-/

open Set SafeAutonomyCBF.PACBF SafeAutonomyCBF.PACBF.RobustGap

namespace IntegralDemo.PACBFHold

noncomputable section

def b (t : ℝ) := 9 / 2 - t - t * t / 2
def s (t : ℝ) := -t
def a (t : ℝ) := 2 * t
def w (_ : ℝ) := (-1 : ℝ)
def e (t : ℝ) := 1 - 2 * t

def R (t : ℝ) := row 1 1 (b t) (s t) (1 + 1 * t) (a t) 1 1

/-- The initial decision variables are the penalty rate and terminal weight. -/
def Q : Program ℝ 0 where
  domain := Icc 0 1
  offset ν := -a 0 - 1 + ν * b 0 + 1 * (s 0 - 1)
  slope := level 1 (b 0) (s 0) 1
  soft _ _ := 0
  cost z := z.1 ^ 2 + (z.2.1 - 1) ^ 2

def cmd : Choice ℝ 0 := (1, 1, 0)

theorem selected_iff {m : ℝ} (hm : 0 ≤ m) : (Q.reserve m).Feasible cmd ↔ m ≤ 6 := by
  rw [Q.feasible_reserve_iff hm]
  norm_num [Program.Feasible, Q, cmd, level, b, s, a]

private theorem db (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt b (s t + w t) (Icc 0 1) t := by
  have h := hasDerivAt_id' t
  convert! ((h.const_sub (9 / 2)).sub ((h.mul h).div_const 2)).hasDerivWithinAt using 1
  unfold s w
  ring

private theorem ds (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt s (-a t - e t) (Icc 0 1) t := by
  convert! (hasDerivAt_id' t).neg.hasDerivWithinAt using 1
  unfold a e
  ring

private theorem ha (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : a t ≤ a 0 + 2 * t := by simp [a]
private theorem hs (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : s 0 - 1 * t ≤ s t := by simp [s]

private theorem hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : b 0 - 3 / 2 * t ≤ b t := by
  unfold b
  nlinarith [ht.1, ht.2]

private theorem hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ s t - 1 + 1 * b t := by
  have h := hb t ht
  unfold s b at *
  linarith [ht.2]

private theorem budget :
    max 0 (lossRate 1 1 1 2 1 (3 / 2) 1) * 1 ≤ row 1 1 (b 0) (s 0) 1 (a 0) 1 1 := by
  have h := (Q.feasible_reserve_iff (by norm_num : (0 : ℝ) ≤ 6) cmd).mp
    ((selected_iff (by norm_num)).mpr le_rfl)
  norm_num [lossRate]
  exact h.2

theorem polynomial (t : ℝ) : R t = 6 - 5 / 2 * t - 3 * t ^ 2 - t ^ 3 / 2 := by
  rw [R, row_increment 1 1 (b 0) (s 0) 1 (a 0)]
  unfold row level a b s
  ring

theorem lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 6 - 6 * t ≤ R t := by
  have h := row_lower_of_rates (σ := 1) zero_le_one zero_le_one zero_le_one ht.1
    (ha t ht) (hs t ht) (hb t ht) (hl t ht)
  change row 1 1 (b 0) (s 0) 1 (a 0) 1 1 - lossRate 1 1 1 2 1 (3 / 2) 1 * t ≤ R t at h
  norm_num [row, level, b, s, a, lossRate] at h
  exact sub_le_iff_le_add.mpr h

theorem full_hold : (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ R t) ∧ R 1 = 0 := by
  refine ⟨row_on_of_reserve zero_le_one zero_le_one zero_le_one ha hs hb hl budget, ?_⟩
  rw [polynomial]
  norm_num

theorem physical_safety :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ b t ∧ 0 ≤ 1 + 1 * t ∧
      0 ≤ level 1 (b t) (s t) (1 + 1 * t) ∧ 0 ≤ s t + w t + (1 + 1 * t) * b t := by
  refine safe_on_of_reserve zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one
    (by norm_num [b]) (by norm_num [level, b, s]) db ds ?_ ?_ ha hs hb hl budget
  · intro t _
    norm_num [w]
  · intro t ht
    unfold e
    constructor <;> linarith [ht.1, ht.2]

end

end IntegralDemo.PACBFHold
