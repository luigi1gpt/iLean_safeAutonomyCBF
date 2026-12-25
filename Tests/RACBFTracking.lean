module

import ILeanSafeAutonomyCBF.Adaptive.RelaxationTracking
import Examples.SingleIntegrator
import Examples.DoubleIntegrator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The limits of the tracking argument in (6.31)–(6.32)

These tests concern the auxiliary subsystem. They make no optimality claim
about the coefficients or the chosen control.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.RACBF

namespace Tests.RACBFTracking

noncomputable section

section Direct

abbrev A := Examples.SingleIntegrator.integrator

def direct (target : ℝ) : ℝ → ℝ := error (n := 0) (fun _ ↦ id) (fun _ ↦ 0) target

theorem normal (r : ℝ) : NormalAt A (n := 0) (fun _ ↦ id) r := by
  refine ⟨fun _ ↦ differentiableAt_id, fun j ↦ Fin.elim0 j, fun ν ↦ ?_⟩
  simp [A, Examples.SingleIntegrator.integrator, fderiv_id]

theorem scalar (r target ν : ℝ) :
    A.clfValue (fun x ↦ direct target x ^ 2) 1 r ν =
      2 * (r - target) * ν + (r - target) ^ 2 := by
  simpa [direct, error_one] using (normal r).residual (fun _ ↦ 0) target 1 ν

/-- On the target the input coefficient vanishes. Off the target it does not. -/
example (r : ℝ) : A.lieG (fun x ↦ direct 2 x ^ 2) r = 0 ↔ r = 2 := by
  simpa [direct, error_one, sub_eq_zero] using (normal r).degenerate_iff (fun _ ↦ 0) 2

/-- The constant path r = 1, with reference 2 and ν = 0, satisfies (6.32)
with δ = 1. The hard auxiliary row ν + r ≥ 0 also holds. -/
theorem persistent_slack :
    IsSolution (A.closedLoop (fun _ ↦ 0)) (fun _ ↦ 1) ∧
    A.clfValue (fun r ↦ direct 2 r ^ 2) 1 1 0 = 1 ∧ A.cbfValue id id 1 0 ≥ 0 ∧
    ¬ Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 2) := by
  refine ⟨?_, by norm_num [scalar], by norm_num [A, Examples.SingleIntegrator.value], ?_⟩
  · intro t _
    simpa [closedLoop, A, Examples.SingleIntegrator.integrator] using
      (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt (s := Ici 0)
  · intro h
    have := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at this

/-- With vanishing slack the direct target is reached asymptotically. -/
example {x δ : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (h : A.RelaxedAlong (fun r ↦ direct 2 r ^ 2) 1 v x δ (Ici 0))
    (hs : Tendsto δ atTop (𝓝 0)) : Tendsto x atTop (𝓝 2) := by
  simpa [direct, error_one] using (error_tendsto (e := direct 2) h hs).add_const 2

end Direct

section Second

def pair (j : Fin 2) (z : ℝ × ℝ) := if j.val = 0 then z.1 else z.2

theorem normal_pair (z : ℝ × ℝ) : NormalAt Examples.DoubleIntegrator.integrator pair z := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold pair
    by_cases h : j.val = 0
    · simp only [ite_eq_left h]
      exact differentiableAt_fst
    · simp only [ite_eq_right h]
      exact differentiableAt_snd
  · intro j ν
    fin_cases j
    change fderiv ℝ Prod.fst z ((z.2, 0) + ((0, ν) : ℝ × ℝ)) = z.2
    simp [fderiv_fst]
  · intro ν
    change fderiv ℝ Prod.snd z ((z.2, 0) + ((0, ν) : ℝ × ℝ)) = ν
    simp [fderiv_snd]

/-- The moving target has nonzero derivative even when ν = 0. -/
example : Examples.DoubleIntegrator.integrator.clfValue
    (fun z ↦ error pair (fun _ ↦ 1) 1 z ^ 2) 1 (1, 1) 0 = 3 := by
  rw [(normal_pair _).residual]
  norm_num [error_eq (by decide : 0 < 1), pair, Fin.last]

/-- For order two the second coordinate is the derivative of the first. -/
example {r v : ℝ → ℝ} {k target : ℝ} (hk : 0 < k)
    (hd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt r (v t) (Ici 0) t)
    (h : Tendsto (fun t ↦ error pair (fun _ ↦ k) target (r t, v t)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 target) := by
  apply filter_tendsto (a := 0) hk _ h
  intro t ht
  simpa [error_eq (by decide : 0 < 1), pair, Fin.last] using hd t ht

end Second

section Fourth

open Real

abbrev State := (ℝ × ℝ) × (ℝ × ℝ)

def first := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
def second := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
def coord (j : Fin 4) : State →L[ℝ] ℝ :=
  let l := ContinuousLinearMap.fst ℝ ℝ ℝ
  let r := ContinuousLinearMap.snd ℝ ℝ ℝ
  match j.val with
  | 0 => l.comp first
  | 1 => r.comp first
  | 2 => l.comp second
  | _ => r.comp second

def block : ControlAffineSystem State ℝ where
  f z := ((z.1.2, z.2.1), (z.2.2, 0))
  g _ := (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := by
    let L : State →L[ℝ] State := ((coord 1).prod (coord 2)).prod
      ((coord 3).prod (0 : State →L[ℝ] ℝ))
    exact L.lipschitzWith.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem normal_block (z : State) : NormalAt block (fun j ↦ coord j) z := by
  refine ⟨fun j ↦ (coord j).differentiableAt, ?_, ?_⟩
  · intro j ν
    rw [(coord j.castSucc).hasFDerivAt.fderiv]
    fin_cases j
    · exact add_zero z.1.2
    · exact add_zero z.2.1
    · exact add_zero z.2.2
  · intro ν
    rw [(coord (Fin.last 3)).hasFDerivAt.fderiv]
    exact zero_add ν

def cycle (t : ℝ) : State := ((5 + cos t, -sin t), (-cos t, sin t))
def feedback (p : ℝ × State) := cos p.1
def surface := error (n := 3) (fun j ↦ coord j) (fun _ ↦ 1) 5

theorem cycle_solution : IsSolution (block.closedLoop feedback) cycle := by
  intro t _
  have hc := hasDerivAt_cos t
  have hs := hasDerivAt_sin t
  have hd := (((hc.const_add 5).prodMk hs.neg).prodMk (hc.neg.prodMk hs))
  convert! hd.hasDerivWithinAt (s := Ici 0) using 1
  change ((-sin t, -cos t), (sin t, 0)) + (((0, 0), (0, cos t)) : State) = _
  simp

theorem cycle_error (t : ℝ) : surface (cycle t) = 0 := by
  rw [surface, error_eq (by decide : 0 < 3), Fin.sum_univ_three]
  change sin t + (1 * ((5 + cos t) - 5) + 1 * (-sin t - 0) + 1 * (-cos t - 0)) = 0
  ring

/-- Positive gains (1,1,1) lead to the lower polynomial (s+1)(s²+1).
Even with zero last error and zero slack in (6.32), r stays positive
and does not converge to its target. -/
theorem positive_gains_insufficient :
    IsSolution (block.closedLoop feedback) cycle ∧
    (∀ t : ℝ, 0 < (cycle t).1.1 ∧ surface (cycle t) = 0 ∧
      block.clfValue (fun z ↦ surface z ^ 2) 1 (cycle t) (feedback (t, cycle t)) = 0) ∧
    ¬ Tendsto (fun t ↦ (cycle t).1.1) atTop (𝓝 5) := by
  refine ⟨cycle_solution, fun t ↦ ⟨?_, cycle_error t, ?_⟩, ?_⟩
  · change 0 < 5 + cos t
    linarith [neg_one_le_cos t]
  · rw [surface, (normal_block _).residual, ← surface, cycle_error]
    ring
  · intro ht
    have ht' : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * π)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos zero_lt_two pi_pos)
    obtain ⟨n, hn⟩ := ((ht.comp ht').eventually_lt_const (by norm_num : (5 : ℝ) < 6)).exists
    simp [cycle, cos_nat_mul_two_pi] at hn
    norm_num at hn

/-- The choice (1,3,3) factors the lower dynamics as (s+1)³. -/
def stableSurface := error (n := 3) (fun j ↦ coord j) (fun j ↦ if j.val = 0 then 1 else 3) 5

private theorem stable_eq (z : State) :
    stableSurface z = z.1.1 - 5 + 3 * z.1.2 + 3 * z.2.1 + z.2.2 := by
  rw [stableSurface, error_eq (by decide : 0 < 3), Fin.sum_univ_three]
  change z.2.2 + (1 * (z.1.1 - 5) + 3 * (z.1.2 - 0) + 3 * (z.2.1 - 0)) = _
  ring

/-- On the same fourth-order integrator, this choice yields position
tracking for every actual trajectory with vanishing slack in (6.32). -/
theorem stable_gains {x : ℝ → State} {v : ℝ × State → ℝ} {δ : ℝ → ℝ}
    (h : block.RelaxedAlong (fun z ↦ stableSurface z ^ 2) 1 v x δ (Ici 0))
    (hs : Tendsto δ atTop (𝓝 0)) : Tendsto (fun t ↦ (x t).1.1) atTop (𝓝 5) := by
  let w : ℕ → ℝ → ℝ := fun i t ↦ match i with
    | 0 => (x t).1.1 - 5
    | 1 => (x t).1.1 - 5 + (x t).1.2
    | 2 => (x t).1.1 - 5 + 2 * (x t).1.2 + (x t).2.1
    | _ => stableSurface (x t)
  have hd : ∀ i < 3, ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt (w i) (w (i + 1) t - 1 * w i t) (Ici 0) t := by
    intro i hi t ht
    have d (j : Fin 3) : HasDerivWithinAt (fun s ↦ coord j.castSucc (x s))
        (coord j.succ (x t)) (Ici 0) t := by
      have du := (coord j.castSucc).hasFDerivAt.comp_hasDerivWithinAt t (h.solution t ht)
      rw [← (normal_block (x t)).lower j (v (t, x t)), (coord j.castSucc).hasFDerivAt.fderiv]
      exact du
    have dr : HasDerivWithinAt (fun s ↦ (x s).1.1 - 5) (x t).1.2 (Ici 0) t :=
      HasDerivWithinAt.sub_const 5 (d 0)
    have dv : HasDerivWithinAt (fun s ↦ (x s).1.2) (x t).2.1 (Ici 0) t := d 1
    have da : HasDerivWithinAt (fun s ↦ (x s).2.1) (x t).2.2 (Ici 0) t := d 2
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · convert! dr using 1
      change (x t).1.1 - 5 + (x t).1.2 - 1 * ((x t).1.1 - 5) = _
      ring
    · convert! dr.add dv using 1
      change (x t).1.1 - 5 + 2 * (x t).1.2 + (x t).2.1 -
        1 * ((x t).1.1 - 5 + (x t).1.2) = _
      ring
    · convert! (dr.add (dv.const_mul 2)).add da using 1
      change stableSurface (x t) - 1 * ((x t).1.1 - 5 + 2 * (x t).1.2 + (x t).2.1) = _
      rw [stable_eq]
      ring
  have hh : Tendsto (w 0) atTop (𝓝 0) :=
    cascade_tendsto w (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) hd
      (error_tendsto (e := stableSurface) h hs)
  simpa [w] using hh.add_const 5

end Fourth

end
end Tests.RACBFTracking
