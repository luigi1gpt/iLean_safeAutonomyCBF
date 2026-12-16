module

public import Examples.ACCSafety
public import Examples.ACCTracking
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
public import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # ACC regression for the order-two QP and the first hold

Use the data from Section 3.3. For this test the tracking rate and the
slack weight are both one. There is no assumption of future feasibility.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.SampledData
open Examples.ACC.Book

namespace Examples.ACC.Held

@[expose] public noncomputable section

abbrev car := sys vp (-limit) limit

def problem (α : ℕ → ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) :=
  car.hocbfQP (output δ) α 2 (t, x) (Empty.elim : Empty → AffineConstraint ℝ)
    (car.relaxedCLFRow (tracking desiredSpeed) 1 x 0) (fun u ↦ u ^ 2) 1 zero_le_one

theorem feasible (α : ℕ → ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) (u d : ℝ) :
    (problem α t x).Feasible (u, d) ↔
      u ∈ car.hocbfInputs (output δ) α 2 (t, x) ∧
      2 * (x.1 - desiredSpeed) * u + (x.1 - desiredSpeed) ^ 2 ≤ d := by
  rw [problem, hocbfQP_feasible_iff]
  simp [relaxedCLFRow_residual, car, tracking_value]

theorem linear_possible (p t : ℝ) (x : ℝ × ℝ) :
    (problem (linear p) t x).IsFeasible ↔ -limit ≤ linearBound vp δ p x := by
  simp [problem, hocbfQP_isFeasible_iff, car, ← Set.nonempty_def, linear_feasible_iff,
    show -limit ≤ limit by norm_num [limit]]

theorem quadratic_possible (p t : ℝ) (x : ℝ × ℝ) :
    (problem (quadratic p) t x).IsFeasible ↔ -limit ≤ quadraticBound vp δ p x := by
  simp [problem, hocbfQP_isFeasible_iff, car, ← Set.nonempty_def, quadratic_feasible_iff,
    show -limit ≤ limit by norm_num [limit]]

def accel : ℝ := 128 / 65
def slack : ℝ := 16 / 65

/-- Exact solution without a numerical solver. The barrier only needs to
permit the minimizer of the relaxed speed-tracking problem. -/
theorem optimizer {α : ℕ → ℝ → ℝ}
    (ha : accel ∈ car.hocbfInputs (output δ) α 2 (0, initial)) (z : ℝ × ℝ) :
    (problem α 0 initial).IsOptimal z ↔ z = (accel, slack) := by
  have hf : (problem α 0 initial).Feasible (accel, slack) :=
    (feasible _ _ _ _ _).mpr ⟨ha, by norm_num [initial, desiredSpeed, accel, slack]⟩
  have bound (u d : ℝ) (h : (problem α 0 initial).Feasible (u, d)) :
      (u - accel) ^ 2 + (d - slack) ^ 2 + (accel ^ 2 + slack ^ 2) ≤ u ^ 2 + d ^ 2 := by
    have hr := ((feasible _ _ _ _ _).mp h).2
    change 2 * (20 - 24) * u + (20 - 24) ^ 2 ≤ d at hr
    unfold accel slack
    linarith
  have cost (y : ℝ × ℝ) : (problem α 0 initial).cost y = y.1 ^ 2 + y.2 ^ 2 :=
    congrArg (y.1 ^ 2 + ·) (one_mul (y.2 ^ 2))
  obtain ⟨u, d⟩ := z
  constructor
  · intro h
    have hle := h.2 _ hf
    rw [cost, cost] at hle
    have hzero := (bound u d h.1).trans hle
    have H : (u - accel) ^ 2 + (d - slack) ^ 2 = 0 :=
      le_antisymm (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact Prod.ext (sub_eq_zero.mp (by nlinarith [sq_nonneg (d - slack)] : u - accel = 0))
      (sub_eq_zero.mp (by nlinarith [sq_nonneg (u - accel)] : d - slack = 0))
  · intro h
    rw [h]
    refine ⟨hf, ?_⟩
    rintro ⟨v, e⟩ he
    rw [cost, cost]
    exact le_trans (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) (bound v e he)

/-- Exact flow under the frozen acceleration. -/
def run (t : ℝ) : ℝ × ℝ :=
  (20 + accel * t, 100 + (vp - 20) * t - accel * t ^ 2 / 2)

theorem start : run 0 = initial := by simp [run, initial]

theorem solution :
    IsSolutionOn (car.closedLoop (fun _ ↦ accel)) run (Icc 0 step) := by
  intro t _
  have d := hasDerivAt_id' t
  have hv := (d.const_mul accel).const_add 20
  have hz := ((d.const_mul (vp - 20)).const_add 100).sub
    (((d.fun_pow 2).const_mul accel).div_const 2)
  rw [dynamics]
  convert (hv.prodMk hz).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [rel, run]
    ring

theorem bounds {t : ℝ} (ht : t ∈ Icc 0 step) :
    gap δ (run t) ∈ Icc 89 90 ∧ -7 ≤ rel vp (run t) := by
  have h₁ := ht.1
  have h₂ := ht.2
  unfold step at h₂
  have h₃ := pow_le_pow_left₀ h₁ h₂ 2
  unfold gap rel run vp δ accel
  dsimp
  exact ⟨⟨by linarith, by linarith [sq_nonneg t]⟩, by linarith⟩

theorem both_inputs {t : ℝ} (ht : t ∈ Icc 0 step) :
    accel ∈ car.hocbfInputs (output δ) (linear 1) 2 (t, run t) ∧
    accel ∈ car.hocbfInputs (output δ) (quadratic (1 / 50)) 2 (t, run t) := by
  obtain ⟨⟨hl, hu⟩, hr⟩ := bounds ht
  have h₁ : 150 ≤ rel vp (run t) + 1 / 50 * (gap δ (run t)) ^ 2 := by
    nlinarith [sq_nonneg (gap δ (run t) - 89)]
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ 2
  have h₃ := mul_le_mul_of_nonneg_left hr (show 0 ≤ gap δ (run t) by linarith)
  have ha : accel ∈ Icc (-limit) limit := by norm_num [accel, limit]
  have ha' : accel ≤ 2 := by norm_num [accel]
  rw [linear_inputs, quadratic_inputs]
  exact ⟨⟨ha.1, le_min ha.2 (by unfold linearBound; linarith)⟩,
    ⟨ha.1, le_min ha.2 (by unfold quadraticBound; linarith)⟩⟩

theorem first_optima (z : ℝ × ℝ) :
    ((problem (linear 1) 0 initial).IsOptimal z ↔ z = (accel, slack)) ∧
    ((problem (quadratic (1 / 50)) 0 initial).IsOptimal z ↔ z = (accel, slack)) := by
  have h := both_inputs (t := 0) (by norm_num [step])
  rw [start] at h
  exact ⟨optimizer h.1 z, optimizer h.2 z⟩

theorem first_safe (t : ℝ) (ht : t ∈ Icc 0 step) :
    run t ∈ car.hocbfRegion (output δ) (linear 1) 2 t ∧
    run t ∈ car.hocbfRegion (output δ) (quadratic (1 / 50)) 2 t := by
  constructor
  · apply linear_mem_on (by norm_num) solution _ (fun _ h ↦ (both_inputs h).1) t ht
    rw [start, linear_region]
    norm_num [initial, gap, rel, vp, δ]
  · apply quadratic_mem_on solution _ (fun _ h ↦ (both_inputs h).2) t ht
    rw [start, quadratic_region]
    norm_num [initial, gap, rel, vp, δ]

/-- A reusable all-segment result for the quadratic gains. Each segment
requires its own bound on deterioration of the actual held row. -/
theorem quadratic_sampled {τ : Schedule} {u : ℕ → ℝ} {x : ℕ → ℝ → ℝ × ℝ}
    {I : Set ℝ} {p : ℝ} (hx : IsHeldExecution τ car u x) (hc : τ.Covers I)
    (h₀ : x 0 (τ.tick 0) ∈ car.hocbfRegion (output δ) (quadratic p) 2 (τ.tick 0))
    {L : ℕ → ℝ} (hL : ∀ n, 0 ≤ L n)
    (hm : ∀ n, L n * (τ.tick (n + 1) - τ.tick n) ≤
      quadraticBound vp δ p (x n (τ.tick n)) - u n)
    (hd : ∀ n, ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)),
      quadraticBound vp δ p (x n (τ.tick n)) - L n * (t - τ.tick n) ≤
      quadraticBound vp δ p (x n t)) :
    ∀ t ∈ I, τ.stitch x t ∈ car.hocbfRegion (output δ) (quadratic p) 2 t := by
  refine hx.safe_of_hocbf_margin hc h₀ (fun n hn hu ↦
    quadratic_mem_on (hx.execution.solution n) hn hu) hL ?_ ?_
  · intro n
    rw [quadratic_value]
    exact hm n
  · intro n t ht
    rw [quadratic_value, quadratic_value]
    linarith only [hd n t ht]

end
end Examples.ACC.Held
