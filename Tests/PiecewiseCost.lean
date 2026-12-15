module

import ILeanSafeAutonomyCBF.OptimalControl.PiecewiseCost
import Examples.SingleIntegrator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two feasible pieces with distinct running costs and a nonzero terminal penalty -/

open MeasureTheory Set SafeAutonomyCBF SafeAutonomyCBF.SampledData Examples.SingleIntegrator

example (τ : Schedule) {g : ℝ → ℝ} {N : ℕ}
    (hg : IntervalIntegrable g volume (τ.tick 0) (τ.tick (N + 1))) :
    (∫ t in (τ.tick 0)..(τ.tick (N + 1)), g t) =
      ∑ i ∈ Finset.range (N + 1), ∫ t in (τ.tick i)..(τ.tick (i + 1)), g t :=
  τ.integral_prefix_sum (τ.integrable_prefix_iff.mp hg)

namespace PiecewiseCostTest

noncomputable section

def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-1) 1
  sys := { integrator with
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := (InputBox.scalar (-1) 1).isClosed_inputs }
  inputs_eq := rfl
  T := 2
  T_pos := zero_lt_two
  initial := 0
  target := 0
  b := id
  smooth := contDiff_id
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ h ↦ mul_self_pos.mpr h

def clock := Schedule.periodic 0 1 zero_lt_one
def x (i : ℕ) (t : ℝ) : ℝ := if i = 0 then t else 1
def u (i : ℕ) (_ : ℝ) : ℝ := if i = 0 then 1 else 0
def δ (i : ℕ) (_ : ℝ) : ℝ := if i = 0 then 4 else 2

theorem admissible : P.PiecewiseAdmissible clock 1 x u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [clock, Schedule.periodic]
  · norm_num [clock, Schedule.periodic, P]
  · simp [clock, Schedule.periodic, x, P]
  · intro i hi
    have : i = 0 := Nat.lt_one_iff.mp hi
    simp [this, clock, Schedule.periodic, x]
  · intro i _ t _
    change HasDerivWithinAt (x i) (0 + u i t) _ t
    cases i with
    | zero =>
      rw [zero_add]
      exact (hasDerivAt_id' t).hasDerivWithinAt
    | succ i =>
      rw [zero_add]
      exact hasDerivWithinAt_const _ _ _
  · intro i _ t _
    change u i t ∈ (InputBox.scalar (-1) 1).inputs
    cases i <;> norm_num [u]

/-- The first piece has CLF value 2t + 2t² ≤ 4, the second has value 2. -/
theorem feasible : D.PiecewiseFeasible clock 1 x u δ := by
  refine ⟨admissible, ?_, ?_⟩
  · intro i _ t ht
    change 0 ≤ integrator.cbfValue id id (x i t) (u i t)
    rw [value]
    cases i with
    | zero =>
      have ht₀ : 0 ≤ t := by simpa [clock, Schedule.periodic] using ht.1
      exact add_nonneg zero_le_one ht₀
    | succ i => norm_num [x, u]
  · intro i _ t ht
    have hV : D.V = quadratic := by
      ext z
      simp [OCP.CBFData.V, D, P, quadratic, sq]
    rw [hV]
    change integrator.clfValue quadratic 2 (x i t) (u i t) ≤ δ i t
    rw [quadratic_value]
    cases i with
    | zero =>
      have hs : t ∈ Icc (0 : ℝ) 1 := by simpa [clock, Schedule.periodic] using ht
      change (t + t) * 1 + 2 * t ^ 2 ≤ 4
      nlinarith [hs.2, mul_self_le_mul_self hs.1 hs.2]
    | succ i => norm_num [x, u, δ]

example : P.PiecewiseFeasible clock 1 x u := feasible.toOCP le_rfl (fun _ h ↦ h.le)

/-- Running costs 1 and 0, then one terminal charge of 1. -/
theorem original_cost :
    P.CostIntegrable (clock.prefixStitch 1 u) ∧
    P.cost (clock.prefixStitch 1 x) (clock.prefixStitch 1 u) = 2 := by
  have hI (i : ℕ) (_ : i ≤ 1) :
      IntervalIntegrable (fun _ ↦ P.running ‖u i 0‖) volume (clock.tick i) (clock.tick (i + 1)) :=
    intervalIntegrable_const
  refine ⟨admissible.costIntegrable_iff.mpr hI, ?_⟩
  rw [admissible.cost_eq_sum hI]
  norm_num [Finset.sum_range_succ, P, u, x, clock, Schedule.periodic,
    intervalIntegral.integral_const]

/-- The running costs become 1 + 4² and 0 + 2². No terminal charge remains. -/
theorem cbf_cost :
    D.CostIntegrable (clock.prefixStitch 1 u) (clock.prefixStitch 1 δ) ∧
    D.cost (clock.prefixStitch 1 u) (clock.prefixStitch 1 δ) = 21 := by
  have hI (i : ℕ) (_ : i ≤ 1) :
      IntervalIntegrable (fun _ ↦ P.running ‖u i 0‖ + P.weight * δ i 0 ^ 2) volume
        (clock.tick i) (clock.tick (i + 1)) :=
    intervalIntegrable_const
  refine ⟨(admissible.cbfCostIntegrable_iff D δ).mpr hI, ?_⟩
  rw [admissible.cbfCost_eq_sum D δ hI]
  norm_num [Finset.sum_range_succ, P, u, δ, clock, Schedule.periodic,
    intervalIntegral.integral_const]

end

end PiecewiseCostTest
