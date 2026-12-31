module

import ILeanSafeAutonomyCBF.OptimalControl.FeedbackReference
import Mathlib.Tactic.NormNum

/-! # Sign, domain and consistency tests for (8.17)–(8.22) -/

open SafeAutonomyCBF.FeedbackReference

namespace FeedbackReferenceTests

noncomputable section

def pair : Finset ℕ := {0, 1}
def triple : Finset ℕ := {0, 1, 2}
def p (_ : ℕ) : ℝ := 3
def x (_ : ℕ) : ℝ := 4
def width (j : ℕ) : ℝ := 1 + j

theorem widths : PositiveOn pair width := by
  intro j hj
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> norm_num [width]

theorem denominators (J : Finset ℕ) : RatioDomain J x := fun _ _ ↦ by norm_num [x]

/-- A negative score decreases a positive command and increases a negative
one. A zero planned command is unchanged, regardless of the state error. -/
theorem opposite_signs :
    expControl pair width (2 : ℝ) p x < 2 ∧
    -2 < expControl pair width (-2 : ℝ) p x ∧
    expControl pair width (0 : ℝ) p x = 0 ∧
    affineControl pair width (-2 : ℝ) p x < -2 := by
  have hn : pair.Nonempty := ⟨0, by simp [pair]⟩
  have hlt : ∀ j ∈ pair, p j < x j := fun _ _ ↦ by norm_num [p, x]
  have h : expControl pair width (2 : ℝ) p x < 2 :=
    expControl_lt_iff.mpr (.inr ⟨logGain_neg hn widths hlt, by norm_num⟩)
  exact ⟨h, by simpa only [expControl, smul_neg] using neg_lt_neg h,
    by simp [expControl], affineControl_lt hn widths hlt _⟩

/-- Increasing widths alone do not settle mixed errors. The first error is
negative and the second positive, yet the resulting command increases. -/
theorem mixed :
    width 0 < width 1 ∧
    let q := fun j : ℕ ↦ if j = 0 then (3 : ℝ) else 7
    q 0 < x 0 ∧ x 1 < q 1 ∧ logGain pair width q x = 1 / 2 ∧
      1 < expControl pair width (1 : ℝ) q x := by
  refine ⟨by norm_num [width], ?_⟩
  dsimp only
  refine ⟨by norm_num [x], by norm_num [x], by norm_num [logGain, pair, width, x], ?_⟩
  rw [expControl, smul_eq_mul, mul_one, Real.one_lt_exp_iff]
  norm_num [logGain, pair, width, x]

/-- The additive correction can be genuinely vector valued. -/
theorem vector_feedback :
    let u := ((2 : ℝ), (-2 : ℝ))
    let gain := fun j : ℕ ↦ if j = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 2)
    expControl pair width u x x = u ∧ affineControl pair gain u x x = u ∧
    affineControl pair gain u p x = (1, -4) := by
  refine ⟨expControl_self _ _ _ _, affineControl_self _ _ _ _, ?_⟩
  ext <;> norm_num [affineControl, pair, x, p]

theorem input_consistency :
    ratioControl pair (1 : ℝ) x x = 2 ∧
    ratioControl pair (1 : ℝ) x x ≠ 1 ∧
    ratioControl pair (0 : ℝ) x x = 0 ∧ meanControl pair (1 : ℝ) x x = 1 := by
  refine ⟨?_, ?_, ?_, meanControl_self (denominators _) _⟩
  · rw [ratioControl_self (denominators _)]
    norm_num [pair]
  · rw [Ne, ratioControl_consistent_iff (denominators _)]
    norm_num [pair]
  · exact (ratioControl_consistent_iff (denominators _) _).mpr (.inr rfl)

/-- Each individual ratio is strictly below one, yet the unnormalized
reference exceeds the positive target. The state form uses two other indices. -/
theorem distinct_directions :
    ratioControl pair (1 : ℝ) p x = 3 / 2 ∧ meanControl pair (1 : ℝ) p x < 1 ∧
    ratioState triple 0 p x = 9 / 2 ∧ meanState triple 0 p x < p 0 := by
  have hp (J : Finset ℕ) : PositiveOn J x := fun _ _ ↦ by norm_num [x]
  have hlt (J : Finset ℕ) : ∀ j ∈ J, p j < x j := fun _ _ ↦ by norm_num [p, x]
  refine ⟨by norm_num [ratioControl, pair, p, x], ?_, ?_, ?_⟩
  · exact meanControl_lt ⟨0, by simp [pair]⟩ (hp _) (hlt _) one_pos
  · norm_num [ratioState, ratioControl, triple, p, x]
  · exact meanControl_lt ⟨1, by simp [triple]⟩ (hp _) (hlt _) (by norm_num [p])

/-- Exclusion leaves two summands for three states, one for two, none for one. -/
theorem state_consistency :
    ratioState triple 0 x x = 8 ∧ ratioState pair 0 x x = x 0 ∧
    ratioState {0} 0 x x = 0 ∧ ratioState {0} 0 x x ≠ x 0 ∧
    meanState {0} 0 x x = x 0 ∧ expState {0} 0 width x x = x 0 := by
  refine ⟨?_, ?_, ?_, ?_, meanState_self (denominators _), expState_self _ _ _ _⟩
  · rw [ratioState_self (by simp [triple]) (denominators _)]
    norm_num [triple, x]
  · apply (ratioState_consistent_iff (by simp [pair]) (denominators _)).mpr
    left
    norm_num [pair]
  · rw [ratioState_self (by simp) (denominators _)]
    norm_num
  · rw [Ne, ratioState_consistent_iff (by simp) (denominators _)]
    norm_num [x]

/-- A zero denominator rules out the input formula but need not rule out
the state formula when exactly that index is excluded. -/
theorem excluded_zero :
    let z := fun j : ℕ ↦ if j = 0 then (0 : ℝ) else 1
    ¬ RatioDomain pair z ∧ RatioDomain (pair.erase 0) z ∧
      ¬ PositiveOn pair z ∧ PositiveOn (pair.erase 0) z := by
  norm_num [RatioDomain, PositiveOn, pair]

end

end FeedbackReferenceTests
