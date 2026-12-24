module

public import Examples.ACCFeasibility
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Example 6.1 and a second-order PACBF

The constant-leader model of (6.1)–(6.3) is the same ACC system used in
Chapter 3. We distinguish the frozen common penalty of (6.5) from two
weights in (6.6), where the first weight evolves by p' = ν. Both base
gains are the identity. All trajectory results concern a supplied solution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ACC.PACBF

@[expose] public noncomputable section

variable (vp lo hi δ : ℝ)

/-- Equations (6.1)–(6.3) and the relative degree of the distance constraint. -/
theorem model (k : ℝ × ℝ × ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :
    (sys vp lo hi).closedLoop k (t, x) = (k (t, x), vp - x.1) ∧
      (sys vp lo hi).inputs = Icc lo hi ∧
      (x ∈ safeSet (gap δ) ↔ δ ≤ x.2) ∧
      (sys vp lo hi).HasRelativeDegreeOn (gap δ) univ 2 :=
  ⟨dynamics vp lo hi k _, rfl, mem_safeSet δ x, degree vp lo hi δ⟩

/-- Equation (6.4) uses the same unit gain at both levels. -/
theorem equation_6_4 (t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).hocbfValue (output δ) (linear 1) 2 (t, x) u =
      -u + rel vp x + rel vp x + gap δ x := by
  rw [linear_value, linearBound]
  ring

/-- Equation (6.5) uses a common constant penalty at both levels. -/
theorem equation_6_5 (p t : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    (sys vp lo hi).hocbfValue (output δ) (linear p) 2 (t, x) u =
      -u + p * rel vp x + p * rel vp x + p ^ 2 * gap δ x := by
  rw [linear_value, linearBound]
  ring

/-- With a strictly negative lower acceleration bound, sufficiently small
positive penalties give a pointwise witness at each safe state. This does
not assert the first high-order initial condition for the new penalty. -/
theorem small_penalty {x : ℝ × ℝ} (hlo : lo < 0) (hbox : lo ≤ hi)
    (hx : δ ≤ x.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Ioc 0 ε, ∀ t : ℝ,
      lo ∈ (sys vp lo hi).hocbfInputs (output δ) (linear p) 2 (t, x) := by
  have hd : 0 < 2 * (|rel vp x| + 1) := by linarith [abs_nonneg (rel vp x)]
  refine ⟨-lo / (2 * (|rel vp x| + 1)), div_pos (neg_pos.mpr hlo) hd, ?_⟩
  rintro p ⟨hp, hε⟩ t
  rw [linear_inputs, mem_Icc, le_min_iff, linearBound]
  have hg : 0 ≤ gap δ x := sub_nonneg.mpr hx
  refine ⟨le_rfl, hbox, ?_⟩
  linarith [(le_div_iff₀ hd).mp hε, mul_le_mul_of_nonneg_left (neg_le_abs (rel vp x)) hp.le,
    mul_nonneg (sq_nonneg p) hg]

/-- First level of (6.6). Here p is the present value of the auxiliary state. -/
def level (x : ℝ × ℝ) (p : ℝ) : ℝ := rel vp x + p * gap δ x

/-- The terminal expression in (6.12) and (6.14), with w = p₂. -/
def row (x : ℝ × ℝ) (p ν w u : ℝ) : ℝ :=
  -u + (ν * gap δ x + p * rel vp x) + w * level vp δ x p

/-- Identity auxiliary gain in (6.11), terminal weight and both input rows. -/
def accepts (x : ℝ × ℝ) (p ν w u : ℝ) : Prop :=
  u ∈ Icc lo hi ∧ 0 ≤ ν + p ∧ 0 ≤ w ∧ 0 ≤ row vp δ x p ν w u

theorem frozen (x : ℝ × ℝ) (p u : ℝ) :
    row vp δ x p 0 p u = linearBound vp δ p x - u := by
  unfold row level linearBound
  ring

/-- Replacing the final weighted term by the unchanged identity gain
preserves this row exactly in these two cases. Equation (6.13) also
allows different gains, which are outside this equality test. -/
theorem same_gain_iff (x : ℝ × ℝ) (p ν w u : ℝ) :
    row vp δ x p ν w u = row vp δ x p ν 1 u ↔ w = 1 ∨ level vp δ x p = 0 := by
  unfold row
  rw [add_right_inj, ← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero]

variable {vp lo hi δ : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
  {p ν w : ℝ → ℝ} {T : Set ℝ} {a d t : ℝ}

/-- Actual derivative of ψ₁, including the product-rule contribution ν b. -/
theorem level_deriv (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x T)
    (ht : t ∈ T) (hp : HasDerivWithinAt p (ν t) T t) :
    HasDerivWithinAt (fun s ↦ level vp δ (x s) (p s))
      (-(k (t, x t)) + (ν t * gap δ (x t) + p t * rel vp (x t))) T t :=
  (rel_deriv hx ht).add (hp.mul (gap_deriv hx ht))

/-- From (6.11) and the executed (6.14), the auxiliary weight, first level
and actual gap stay nonnegative. The last weight may change through zero. -/
theorem safe_on (hx : IsSolutionOn ((sys vp lo hi).closedLoop k) x (Icc a d))
    (hp : ∀ s ∈ Icc a d, HasDerivWithinAt p (ν s) (Icc a d) s)
    (ha : 0 ≤ p a) (hb : δ ≤ (x a).2) (hc : 0 ≤ level vp δ (x a) (p a))
    (hu : ∀ s ∈ Icc a d, accepts vp lo hi δ (x s) (p s) (ν s) (w s) (k (s, x s))) :
    ∀ s ∈ Icc a d, 0 ≤ p s ∧ 0 ≤ level vp δ (x s) (p s) ∧ δ ≤ (x s).2 := by
  have h₀ := nonneg_of_deriv_nonneg_of_neg_on ha hp (by
    intro s hs hn
    linarith [(hu s hs).2.1])
  have h₁ := nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ level vp δ (x s) (p s)) hc
    (fun s hs ↦ level_deriv hx hs (hp s hs)) (by
      intro s hs hn
      obtain ⟨_, _, hw, hr⟩ := hu s hs
      unfold row at hr
      exact hr.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw hn.le)))
  have h₂ := nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ gap δ (x s)) (sub_nonneg.mpr hb)
    (fun s hs ↦ gap_deriv hx hs) (by
      intro s hs hn
      exact (h₁ s hs).trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (h₀ s hs) hn.le)))
  exact fun s hs ↦ ⟨h₀ s hs, h₁ s hs, sub_nonneg.mp (h₂ s hs)⟩

end

end Examples.ACC.PACBF
