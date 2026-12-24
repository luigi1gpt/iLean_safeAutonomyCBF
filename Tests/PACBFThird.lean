module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Third-order regression for (6.6) and (6.12)

For identity gains take b' = v, v' = a, a' = u, p' = q, q' = ν, s' = μ.
The terminal parameter r is not differentiated. A comparison of two
instantaneous jets tests the shorthand (x,p), not global feedback feasibility.
-/

namespace PACBFThird

noncomputable section

def first (b v p : ℝ) := v + p * b

def second (b v a p q s : ℝ) := a + q * b + p * v + s * first b v p

def rest (b v a p q s : ℝ) := 2 * q * v + p * a + s * (a + q * b + p * v)

def expanded (b v a p q s u ν μ r : ℝ) :=
  u + b * ν + first b v p * μ + rest b v a p q s + r * second b v a p q s

/-- Differentiate the two actual lower levels, including both occurrences of q v. -/
theorem expansion {b v a p q s : ℝ → ℝ} {t u ν μ : ℝ} (r : ℝ)
    (hb : HasDerivAt b (v t) t) (hv : HasDerivAt v (a t) t) (ha : HasDerivAt a u t)
    (hp : HasDerivAt p (q t) t) (hq : HasDerivAt q ν t) (hs : HasDerivAt s μ t) :
    HasDerivAt (fun l ↦ first (b l) (v l) (p l))
      (second (b t) (v t) (a t) (p t) (q t) (s t) - s t * first (b t) (v t) (p t)) t ∧
    HasDerivAt (fun l ↦ second (b l) (v l) (a l) (p l) (q l) (s l))
      (expanded (b t) (v t) (a t) (p t) (q t) (s t) u ν μ r -
        r * second (b t) (v t) (a t) (p t) (q t) (s t)) t := by
  have h₁ := hv.add (hp.mul hb)
  constructor
  · rw [second, add_sub_cancel_right, add_assoc]
    exact h₁
  · have h₂ := ((ha.add (hq.mul hb)).add (hp.mul hv)).add (hs.mul h₁)
    convert h₂ using 1
    · funext l
      rfl
    simp only [expanded, rest, first, Pi.add_apply, Pi.mul_apply]
    ring

/-- Both jets occur at zero along smooth paths with identical physical state,
weights and decisions. Only the initial slope of p differs. -/
theorem jets (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 ∧
    HasDerivAt (fun t : ℝ ↦ 1 + c * t) c 0 ∧
    HasDerivAt (fun _ : ℝ ↦ c) 0 0 := by
  refine ⟨(hasDerivAt_id' (0 : ℝ)).const_add 1, ?_, hasDerivAt_const _ _⟩
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add 1

/-- At b=v=p=s=1 and a=u=ν=μ=r=0 both auxiliary initials and their
last inequalities pass. The main decision changes sign with q. -/
theorem slope_matters :
    (∀ q ∈ ({-(1 / 2), 1 / 2} : Set ℝ),
      0 ≤ 1 + q ∧ 0 ≤ 1 + 2 * q ∧ 0 ≤ second 1 1 0 1 q 1) ∧
    expanded 1 1 0 1 (-(1 / 2)) 1 0 0 0 0 = -(1 / 2) ∧
    expanded 1 1 0 1 (1 / 2) 1 0 0 0 0 = 5 / 2 ∧
    0 < expanded 1 1 0 1 (-(1 / 2)) 1 0 0 0 0 - 2 * (-(1 / 2)) * 1 := by
  constructor
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> norm_num [second, first]
  · norm_num [expanded, rest, second, first]

end

end PACBFThird
