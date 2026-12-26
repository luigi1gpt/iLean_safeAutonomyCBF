module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A shared auxiliary command versus one choice per query time

The physical acceleration is zero in the shrinking input box [−1,1−t].
The gap grows at rate 1/2 + w for a constant velocity error w ∈ [−1,1].
Only the initial gap changes between the two cases. Each row at time t
is evaluated after evolving the auxiliary system with a constant command
from time zero. Rechoosing that command for each query is a weaker test.
-/

open Set SafeAutonomyCBF.RACBF.Gap

namespace IntegralDemo.RACBFHold

noncomputable section

abbrev Error := Icc (-1 : ℝ) 1

def legal (t : ℝ) := (0 : ℝ) ∈ Icc (-1) (1 - t)
def b (x : ℝ) (w : Error) (t : ℝ) := x + (1 / 2 + w.val) * t
def s (_ : Error) (_ : ℝ) := (1 / 2 : ℝ)
def a (_ : Error) (_ : ℝ) := (0 : ℝ)

theorem physical (x : ℝ) (w : Error) (t : ℝ) :
    HasDerivAt (b x w) (s w t + w.val) t ∧ HasDerivAt (s w) (-a w t) t := by
  constructor
  · have h := ((hasDerivAt_id' t).const_mul (1 / 2 + w.val)).const_add x
    rw [mul_one] at h
    exact h
  · rw [a, neg_zero]
    exact hasDerivAt_const t (1 / 2 : ℝ)

def Test (x ν : ℝ) := JointHold 1 1 1 1 1 1 1 0 2 0 legal (b x) s a ν

def AtTime (x t ν : ℝ) :=
  legal t ∧ 0 ≤ aux 1 1 1 (2 + ν / 2 * t ^ 2) (ν * t) ν ∧
    ∀ w, 0 ≤ main 1 1 1 0 (b x w t) (s w t) (2 + ν / 2 * t ^ 2) (ν * t) (a w t) ν

private theorem box {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : legal t :=
  ⟨by norm_num, sub_nonneg.mpr ht.2⟩

private theorem drift {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (w : Error) :
    -(1 / 2) ≤ (1 / 2 + w.val) * t := by
  nlinarith [w.property.1, ht.1, ht.2]

theorem endpoint_floor (ν : ℝ) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ aux 1 1 1 (2 + ν / 2 * t ^ 2) (ν * t) ν) ↔
      -(2 / 7) ≤ ν := by
  rw [aux_on_iff zero_le_one zero_le_one (by norm_num) zero_le_one]
  norm_num [lowerAt, aux, response]

/-- Even the same ν for every disturbance at each query is insufficient. -/
theorem pointwise (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ ν, AtTime (5 / 2) t ν := by
  refine ⟨lowerAt 1 1 1 2 0 t, box ht, ?_, ?_⟩
  · simpa only [zero_mul, add_zero, zero_add] using
      (aux_hold_iff zero_le_one zero_le_one ht.1 1 2 0 (lowerAt 1 1 1 2 0 t)).mpr le_rfl
  intro w
  have hu : lowerAt 1 1 1 2 0 t ≤ upperAt 1 1 1 0 2 0 (b (5 / 2) w t) (s w t) (a w t) t := by
    apply div_le_div_of_nonneg_right _ (response_pos zero_le_one zero_le_one ht.1).le
    unfold aux main b s a
    linarith only [drift ht w]
  simpa only [zero_mul, add_zero, zero_add] using
    (main_hold_iff zero_le_one zero_le_one ht.1 1 0 2 0 _ _ _ _).mpr hu

/-- The last lower bound is −2/7 but the initial upper bound is −1/2. -/
theorem no_shared : ¬∃ ν, Test (5 / 2) ν := by
  let w : Error := ⟨0, by norm_num⟩
  have : Nonempty Error := ⟨w⟩
  intro h
  have hc := (exists_jointHold_iff 1 1 0 2 0 legal (b (5 / 2)) s a
    zero_le_one zero_le_one zero_le_one zero_le_one zero_le_one).mp h
  have ht := hc.2 1 (by norm_num) 0 (by norm_num) w
  norm_num [lowerAt, upperAt, response, b, s, a, aux, main] at ht

/-- Starting one metre farther away permits a zero auxiliary command. -/
theorem zero_shared : Test (7 / 2) 0 := by
  apply (jointHold_iff 1 1 0 2 0 legal (b (7 / 2)) s a
    zero_le_one zero_le_one zero_le_one zero_le_one 0).mpr
  intro t ht
  refine ⟨box ht, ?_, ?_⟩
  · apply (lowerAt_mono zero_le_one zero_le_one (by norm_num : (1 : ℝ) ≤ 2) ht.1 ht.2).trans
    norm_num [lowerAt, aux, response]
  intro w
  apply div_nonneg _ (response_pos zero_le_one zero_le_one ht.1).le
  unfold main b s a
  linarith only [drift ht w]

theorem endpoint_shared : Test (7 / 2) (-(2 / 7)) := by
  have h := (jointHold_rest_iff 1 1 0 2 legal (b (7 / 2)) s a
    zero_le_one zero_le_one zero_le_one zero_le_one
    (by norm_num) zero_le_one).mp ⟨0, zero_shared⟩
  rw [show lowerAt 1 1 1 2 0 1 = -(2 / 7) by norm_num [lowerAt, aux, response]] at h
  exact h

end

end IntegralDemo.RACBFHold
