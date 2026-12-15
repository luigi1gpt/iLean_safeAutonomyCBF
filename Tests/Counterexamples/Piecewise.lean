module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two feasible pieces need not give a classical OCP solution

The scalar integrator starts at 2 and reaches the target 1 at the switch.
Only the first two pieces are valid. The data after the horizon deliberately
fail both the join and the input box.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.SampledData Examples.SingleIntegrator

namespace PiecewiseCounterexample

noncomputable section

def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-1) 1
  sys := { integrator with
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := (InputBox.scalar (-1) 1).isClosed_inputs }
  inputs_eq := rfl
  T := 2
  T_pos := zero_lt_two
  initial := 2
  target := 1
  b := id
  smooth := contDiff_id
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ h ↦ mul_self_pos.mpr h

def τ := Schedule.periodic 0 1 zero_lt_one

theorem tick (i : ℕ) : τ.tick i = i := by simp [τ, Schedule.periodic]

def x : ℕ → ℝ → ℝ
  | 0 => fun t ↦ 2 - t
  | 1 => fun _ ↦ 1
  | _ + 2 => fun _ ↦ 99

def u : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ -1
  | 1 => fun _ ↦ 0
  | _ + 2 => fun _ ↦ 7

theorem solution (i : ℕ) (hi : i ≤ 1) :
    IsSolutionOn (P.sys.closedLoop fun p ↦ u i p.1) (x i) (Icc (τ.tick i) (τ.tick (i + 1))) := by
  intro t _
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hi
  · change HasDerivWithinAt (fun s ↦ 2 - s) (0 + -1) _ t
    rw [zero_add]
    exact ((hasDerivAt_id' t).const_sub 2).hasDerivWithinAt
  · change HasDerivWithinAt (fun _ ↦ (1 : ℝ)) (0 + 0) _ t
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _

theorem clf_row (z v : ℝ) :
    P.sys.clfValue D.V D.ε z v = ((z - 1) + (z - 1)) * v + (z - 1) * (z - 1) := by
  have h := (hasDerivAt_id' z).sub_const 1
  have hd : HasDerivAt D.V ((z - 1) + (z - 1)) z := by
    change HasDerivAt (fun s : ℝ ↦ (s - 1) * (s - 1)) _ z
    simpa only [one_mul, mul_one, Pi.mul_def] using h.mul h
  change fderiv ℝ D.V z 0 + fderiv ℝ D.V z v + 1 * D.V z = _
  rw [map_zero, zero_add, fderiv_eq_deriv_mul, hd.deriv, one_mul]
  rfl

theorem rows (i : ℕ) (hi : i ≤ 1) (t : ℝ) (ht : t ∈ Icc (τ.tick i) (τ.tick (i + 1))) :
    u i t ∈ P.sys.inputs ∧ 0 ≤ P.sys.cbfValue P.b D.α (x i t) (u i t) ∧
      P.sys.clfValue D.V D.ε (x i t) (u i t) ≤ 0 := by
  rw [clf_row]
  change u i t ∈ (InputBox.scalar (-1) 1).inputs ∧
    0 ≤ integrator.cbfValue id id (x i t) (u i t) ∧ _
  rw [value, InputBox.mem_scalar]
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hi
  · norm_num [tick] at ht
    refine ⟨by norm_num [u], ?_, ?_⟩
    · change 0 ≤ -1 + (2 - t)
      linarith [ht.2]
    · have hq : 0 ≤ (1 - t) * (1 + t) :=
        mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg zero_le_one ht.1)
      norm_num [u, x]
      linarith
  · norm_num [u, x]

/-- The failure below concerns this trajectory. Both classical problems admit
another feasible path, constant at the initial state with slack 1. -/
theorem classical_alternative : P.IsFeasible ∧ D.IsFeasible := by
  have h : D.Feasible (fun _ ↦ 2) (fun _ ↦ 0) (fun _ ↦ 1) := by
    refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro t _
      change HasDerivWithinAt (fun _ ↦ (2 : ℝ)) (0 + 0) _ t
      rw [zero_add]
      exact hasDerivWithinAt_const _ _ _
    · intro t _
      change (0 : ℝ) ∈ (InputBox.scalar (-1) 1).inputs
      simp
    · intro t _
      change 0 ≤ integrator.cbfValue id id 2 0
      norm_num [value]
    · intro t _
      norm_num [clf_row]
  exact ⟨⟨_, _, h.toOCP zero_le_two (fun _ hr ↦ hr.le)⟩, ⟨_, _, _, h⟩⟩

theorem piecewiseCBF : D.PiecewiseFeasible τ 1 x u 0 := by
  refine ⟨⟨by norm_num [tick], by norm_num [tick, P], by norm_num [x, tick, P],
    ?_, solution, fun i hi t ht ↦ (rows i hi t ht).1⟩,
    fun i hi t ht ↦ (rows i hi t ht).2.1, fun i hi t ht ↦ (rows i hi t ht).2.2⟩
  intro i hi
  obtain rfl := Nat.lt_one_iff.mp hi
  norm_num [x, tick]

theorem piecewiseOCP : P.PiecewiseFeasible τ 1 x u :=
  piecewiseCBF.toOCP zero_le_two (fun _ hr ↦ hr.le)

theorem switch_input :
    u 0 1 = -1 ∧ τ.prefixStitch 1 u 1 = 0 := by
  refine ⟨rfl, ?_⟩
  rw [τ.prefixStitch_eq (i := 1) le_rfl (by norm_num [tick])]
  rfl

theorem terminal :
    τ.prefixStitch 1 u P.T = 0 ∧ τ.prefixStitch 1 x P.T = 1 ∧
    u 2 P.T ∉ P.sys.inputs ∧ x 2 P.T ≠ x 1 P.T := by
  rw [← piecewiseCBF.finish, τ.prefixStitch_end, τ.prefixStitch_end]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (7 : ℝ) ∉ (InputBox.scalar (-1) 1).inputs
    norm_num [InputBox.mem_scalar]
  · norm_num [x]

theorem corner : ¬ DifferentiableAt ℝ (τ.prefixStitch 1 x) 1 := by
  have h₁ : IsSolutionOn (fun _ ↦ (-1 : ℝ)) (τ.prefixStitch 1 x) (Icc 0 1) := by
    simpa [IsSolutionOn, tick, P, u, closedLoop, integrator] using
      piecewiseCBF.toPiecewiseAdmissible.solution_stitch 0 zero_le_one
  have h₂ : IsSolutionOn (fun _ ↦ (0 : ℝ)) (τ.prefixStitch 1 x) (Icc 1 2) := by
    simpa [IsSolutionOn, tick, P, u, closedLoop, integrator] using
      piecewiseCBF.toPiecewiseAdmissible.solution_stitch 1 le_rfl
  intro hd
  have l := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 1 (by norm_num)
  have r := uniqueDiffOn_Icc (show (1 : ℝ) < 2 by norm_num) 1 (by norm_num)
  have hl := (hd.hasDerivAt.hasDerivWithinAt.derivWithin l).symm.trans
    ((h₁ 1 (by norm_num)).derivWithin l)
  have hr := (hd.hasDerivAt.hasDerivWithinAt.derivWithin r).symm.trans
    ((h₂ 1 (by norm_num)).derivWithin r)
  exact neg_ne_zero.mpr one_ne_zero (hl.symm.trans hr)

theorem no_solution (F : ℝ × ℝ → ℝ) :
    ¬ IsSolutionOn F (τ.prefixStitch 1 x) (Icc 0 2) := by
  intro h
  have hd := (h 1 (by norm_num)).hasDerivAt (Icc_mem_nhds zero_lt_one one_lt_two)
  exact corner hd.differentiableAt

/-- Counterexample 24. The same path satisfies both piecewise formulations.
Even changing the control or slack cannot make it a classical witness. -/
theorem piecewise_not_classical :
    D.PiecewiseFeasible τ 1 x u 0 ∧ P.PiecewiseFeasible τ 1 x u ∧
    (∀ v, ¬ P.Admissible (τ.prefixStitch 1 x) v) ∧
    (∀ v, ¬ P.Feasible (τ.prefixStitch 1 x) v) ∧
    (∀ v d, ¬ D.Feasible (τ.prefixStitch 1 x) v d) ∧
    P.IsFeasible ∧ D.IsFeasible :=
  ⟨piecewiseCBF, piecewiseOCP, fun _ h ↦ no_solution _ h.solution,
    fun _ h ↦ no_solution _ h.solution, fun _ _ h ↦ no_solution _ h.solution,
    classical_alternative⟩

-- Continuity, the actual rows, and both cost integrals survive the corner.
example : ContinuousOn (τ.prefixStitch 1 x) (Icc 0 P.T) ∧
    ¬ P.MatchingVelocities τ 1 x u :=
  ⟨piecewiseCBF.toPiecewiseAdmissible.continuousOn, fun hm ↦
    piecewise_not_classical.2.2.1 _ (piecewiseCBF.toPiecewiseAdmissible.admissible_iff.mpr hm)⟩

example (t : ℝ) (ht : t ∈ Icc 0 P.T) :
    0 ≤ P.sys.cbfValue P.b D.α (τ.prefixStitch 1 x t) (τ.prefixStitch 1 u t) ∧
    P.sys.clfValue D.V D.ε (τ.prefixStitch 1 x t) (τ.prefixStitch 1 u t) ≤ 0 :=
  piecewiseCBF.rows t ht

theorem corner_costs :
    P.CostIntegrable (τ.prefixStitch 1 u) ∧ D.CostIntegrable (τ.prefixStitch 1 u) 0 ∧
    P.cost (τ.prefixStitch 1 x) (τ.prefixStitch 1 u) = 1 ∧ D.cost (τ.prefixStitch 1 u) 0 = 1 := by
  have ha := piecewiseCBF.toPiecewiseAdmissible
  have hI (i : ℕ) (hi : i ≤ 1) :
      IntervalIntegrable (fun t ↦ P.running ‖u i t‖) MeasureTheory.volume
        (τ.tick i) (τ.tick (i + 1)) := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hi <;>
      simp only [u] <;> exact intervalIntegrable_const
  have hJ (i : ℕ) (hi : i ≤ 1) :
      IntervalIntegrable (fun t ↦ P.running ‖u i t‖ + P.weight * (0 : ℝ) ^ 2)
        MeasureTheory.volume (τ.tick i) (τ.tick (i + 1)) := by
    simpa using hI i hi
  refine ⟨ha.costIntegrable_iff.mpr hI, (ha.cbfCostIntegrable_iff D 0).mpr hJ,
    (ha.cost_eq_sum hI).trans ?_, (ha.cbfCost_eq_sum D 0 hJ).trans ?_⟩ <;>
    norm_num [Finset.sum_range_succ, P, tick, u, x, intervalIntegral.integral_const]

end

end PiecewiseCounterexample
