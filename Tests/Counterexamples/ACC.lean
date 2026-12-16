module

import Examples.ACCFeasibility
import Mathlib.Tactic.NormNum

/-! # Counterexamples 39 and 40 for adaptive cruise control

Keep the lead speed, safety distance and acceleration limits from Section 3.3.
Only the initial state changes. Each state is strictly inside both high-order
constraints for the indicated gains. Even the most negative permitted input
gives a strictly negative row, for both the recursive and the printed formula.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.ACC Examples.ACC.Book

namespace ACCCounterexamples

noncomputable section

abbrev car := sys vp (-limit) limit

/-- At the given state and time, neither input test admits a control.
The two suprema have the same exact negative value. This also rules out
both global certificates with these fixed gains, independently of any
additional smoothness or class K requirements in the certificate. -/
structure Failure (α : ℕ → ℝ → ℝ) (x : ℝ × ℝ) (a best : ℝ) : Prop where
  region : x ∈ car.hocbfRegion (output δ) α 2 a
  noInput : car.hocbfInputs (output δ) α 2 (a, x) = ∅
  noBookInput : car.bookInputs (output δ) α 2 (a, x) = ∅
  recursiveSup :
    (⨆ u : car.inputs, (car.hocbfValue (output δ) α 2 (a, x) u : EReal)) = (best : EReal)
  bookSup :
    (⨆ u : car.inputs, (car.bookValue (output δ) α 2 (a, x) u : EReal)) = (best : EReal)
  negative : best < 0
  noCertificate : ¬ car.IsHOCBFWith (output δ) α 2 a
  noBookCertificate : ¬ car.IsBookHOCBFWith (output δ) α 2 a

private theorem failure {α : ℕ → ℝ → ℝ} {x : ℝ × ℝ} {a best : ℝ} (cap : ℝ)
    (hx : x ∈ car.hocbfRegion (output δ) α 2 a)
    (hno : ¬ (car.hocbfInputs (output δ) α 2 (a, x)).Nonempty)
    (hr : ∀ u, car.hocbfValue (output δ) α 2 (a, x) u = cap - u)
    (hb : ∀ u, car.bookValue (output δ) α 2 (a, x) u = cap - u)
    (hbest : cap - (-limit) = best) (hneg : best < 0) : Failure α x a best := by
  have hlim : -limit ≤ limit := by norm_num [limit]
  have hsup := iSup_sub_input_Icc hlim hr
  have hsup' := iSup_sub_input_Icc hlim hb
  rw [hbest] at hsup hsup'
  have hempty := not_nonempty_iff_eq_empty.mp hno
  have hlt : (best : EReal) < 0 := by
    rw [← EReal.coe_zero]
    exact EReal.coe_lt_coe_iff.mpr hneg
  refine ⟨hx, hempty, ?_, hsup, hsup', hneg, ?_, ?_⟩
  · rw [bookInputs_eq_hocbfInputs_of_eq (fun u _ ↦ (hb u).trans (hr u).symm), hempty]
  · exact fun h ↦ hlt.not_ge ((h.sup_nonneg a le_rfl x hx).trans_eq hsup)
  · exact fun h ↦ hlt.not_ge ((h.sup_nonneg a le_rfl x hx).trans_eq hsup')

def xLinear : ℝ × ℝ := (18.89, 16)

def xQuadratic : ℝ × ℝ := (20.89, 30)

/-- Counterexample 39. Linear gains allow at most -4, below -3.924. -/
theorem linear_failure (a : ℝ) :
    0 < xLinear.1 ∧ 0 < xLinear.2 ∧
    gap δ xLinear = 6 ∧ rel vp xLinear = -5 ∧
    car.hocbfPsi (output δ) (linear 1) 1 (a, xLinear) = 1 ∧
    linearBound vp δ 1 xLinear = -4 ∧
    Failure (linear 1) xLinear a (-0.076) := by
  have hc : linearBound vp δ 1 xLinear = -4 := by
    norm_num [linearBound, rel, gap, xLinear, vp, δ]
  refine ⟨?_, ?_, ?_, ?_, ?_, hc, failure (-4) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · norm_num [xLinear]
  · norm_num [xLinear]
  · norm_num [gap, xLinear, δ]
  · norm_num [rel, xLinear, vp]
  · rw [linear_first]
    norm_num [gap, rel, xLinear, vp, δ]
  · rw [linear_region]
    norm_num [gap, rel, xLinear, vp, δ]
  · rw [linear_feasible_iff, hc]
    norm_num [limit]
  · intro u
    rw [linear_value, hc]
  · intro u
    rw [linear_book_value, hc]
  · norm_num [limit]
  · norm_num

/-- Counterexample 40. Quadratic gains allow at most -5.58, below -3.924. -/
theorem quadratic_failure (a : ℝ) :
    0 < xQuadratic.1 ∧ 0 < xQuadratic.2 ∧
    gap δ xQuadratic = 20 ∧ rel vp xQuadratic = -7 ∧
    car.hocbfPsi (output δ) (quadratic (1 / 50)) 1 (a, xQuadratic) = 1 ∧
    quadraticBound vp δ (1 / 50) xQuadratic = -5.58 ∧
    Failure (quadratic (1 / 50)) xQuadratic a (-1.656) := by
  have hc : quadraticBound vp δ (1 / 50) xQuadratic = -5.58 := by
    norm_num [quadraticBound, rel, gap, xQuadratic, vp, δ]
  refine ⟨?_, ?_, ?_, ?_, ?_, hc, failure (-5.58) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · norm_num [xQuadratic]
  · norm_num [xQuadratic]
  · norm_num [gap, xQuadratic, δ]
  · norm_num [rel, xQuadratic, vp]
  · rw [quadratic_first]
    norm_num [gap, rel, xQuadratic, vp, δ]
  · rw [quadratic_region]
    norm_num [gap, rel, xQuadratic, vp, δ]
  · rw [quadratic_feasible_iff, hc]
    norm_num [limit]
  · intro u
    rw [quadratic_value, hc]
  · intro u
    rw [quadratic_book_value, hc]
  · norm_num [limit]
  · norm_num

end

end ACCCounterexamples
