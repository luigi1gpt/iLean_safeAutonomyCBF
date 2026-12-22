module

public import Examples.RobotDiskRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Section 5.2.6. Optimal cruise and braking on the approach line

At the reference speed one can coast while the near row permits it.
Once that row forces braking, any stronger braking increases the effort
and cannot reduce the required slack below the reference speed.
-/

open Set SafeAutonomyCBF.Learning

namespace Examples.RobotDisks

@[expose] public noncomputable section

def stepDecision (v a : ℝ) : Input × ℝ :=
  (!₂[0, a], 2 * (v - 1.5) * a + 10 * (v - 1.5) ^ 2)

/-- A solution either coasts at the reference speed or saturates the
near row at a nonpositive acceleration. The selected slack is unique too. -/
theorem step_optimal (t x v a : ℝ) (hx : x ≤ 15) (hv : v ∈ Icc (0 : ℝ) 1.5)
    (ha : a ∈ Icc (-0.5 : ℝ) 0) (hb : a ≤ 15 - x - 2 * v)
    (hc : (a = 0 ∧ v = 1.5) ∨ a = 15 - x - 2 * v) (z : Input × ℝ) :
    (O.problem () (t, axis x v)).IsOptimal z ↔ z = stepDecision v a := by
  have hf : (O.problem () (t, axis x v)).Feasible (stepDecision v a) := by
    refine Online.feasible_iff.mpr ⟨(inputs _).mpr ?_, ?_, ?_⟩
    · exact ⟨by norm_num [stepDecision], ha.1, ha.2.trans (by norm_num : (0 : ℝ) ≤ 0.5)⟩
    · rintro (_ | _)
      · rw [axis_row _ _ _ hx]
        exact sub_nonneg.mpr hb
      · exact far_row x v t a hx ⟨hv.1, hv.2.trans (by norm_num)⟩ ha
    · change S.clfValue O.V O.rate (axis x v) !₂[0, a] ≤ _
      rw [clf_axis]
      exact le_rfl
  let δ := (stepDecision v a).2
  have hk : 2 * (v - 1.5) ≤ 0 := by linarith [hv.2]
  have hd : 0 ≤ δ := add_nonneg (mul_nonneg_of_nonpos_of_nonpos hk ha.2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (sq_nonneg _))
  let P := O.problem () (t, axis x v)
  have gap (y : Input × ℝ) (hy : P.Feasible y) :
      P.cost (stepDecision v a) + y.1 0 ^ 2 + (y.1 1 - a) ^ 2 + (y.2 - δ) ^ 2 ≤ P.cost y := by
    obtain ⟨_, hh, hs⟩ := Online.feasible_iff.mp hy
    change S.clfValue O.V O.rate (axis x v) y.1 ≤ y.2 at hs
    rw [clf_axis] at hs
    have he : 0 ≤ a * (y.1 1 - a) ∧ δ ≤ y.2 := by
      rcases hc with ⟨ha₀, hv₀⟩ | he
      · exact ⟨by simp [ha₀], by simpa [δ, stepDecision, hv₀] using hs⟩
      · have hn := hh false
        rw [axis_row _ _ _ hx] at hn
        have hy' : y.1 1 ≤ a := by linarith
        exact ⟨mul_nonneg_of_nonpos_of_nonpos ha.2 (sub_nonpos.mpr hy'),
          le_trans (add_le_add_left (mul_le_mul_of_nonpos_left hy' hk) _) hs⟩
    change ‖(stepDecision v a).1‖ ^ 2 + 1 * δ ^ 2 + y.1 0 ^ 2 + (y.1 1 - a) ^ 2 +
      (y.2 - δ) ^ 2 ≤ ‖y.1‖ ^ 2 + 1 * y.2 ^ 2
    rw [norm_sq, norm_sq]
    change 0 ^ 2 + a ^ 2 + 1 * δ ^ 2 + y.1 0 ^ 2 + (y.1 1 - a) ^ 2 +
      (y.2 - δ) ^ 2 ≤ _
    linarith only [he.1, mul_nonneg hd (sub_nonneg.mpr he.2)]
  have ht (y : Input × ℝ) : 0 ≤ y.1 0 ^ 2 := sq_nonneg _
  have ha' (y : Input × ℝ) : 0 ≤ (y.1 1 - a) ^ 2 := sq_nonneg _
  have hδ (y : Input × ℝ) : 0 ≤ (y.2 - δ) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have he := (gap z h.1).trans (h.2 _ hf)
    have h₀ : z.1 0 = 0 := sq_eq_zero_iff.mp (by linarith only [he, ha' z, hδ z, ht z])
    have h₁ : z.1 1 = a := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith only [he, ha' z, hδ z, ht z]))
    refine Prod.ext ?_ (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith only [he, ha' z, hδ z, ht z])))
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro rfl
    refine ⟨hf, fun y hy ↦ ?_⟩
    exact le_trans (by linarith only [ht y, ha' y, hδ y]) (gap y hy)

end
end Examples.RobotDisks
