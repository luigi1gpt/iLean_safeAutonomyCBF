module

import ILeanSafeAutonomyCBF.Feasibility.Endpoint
import all Tests.Counterexamples.HighOrderPlant
import all Tests.HighOrderControl
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Numerical rows versus admissible commands on the plant of counterexample 65

Under the out-of-range command −2 the state follows an exact affine path.
The HOCBF value and the residual both equal 2t + r + 2, while the maximum
over physical inputs is 2t + r + 1. Varying r isolates the initial condition.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open HighOrderPlant HighOrderControlTests

namespace EndpointValues

noncomputable section

def path (r t : ℝ) : State := (12 * t + 6 * r - 72, 2 * t + r)

theorem solution (r : ℝ) (I : Set ℝ) :
    IsSolutionOn (S.closedLoop fun _ ↦ -2) (path r) I := by
  intro t _
  have hx := (((hasDerivAt_id' t).const_mul 12).add_const (6 * r)).sub_const 72
  have hy := ((hasDerivAt_id' t).const_mul 2).add_const r
  rw [dynamics]
  convert! (hx.prodMk hy).hasDerivWithinAt using 1
  ext <;> dsimp [path] <;> ring

theorem rows {r t : ℝ} (hr : -2 ≤ r) (ht : 0 ≤ t) :
    0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (t, path r t) (-2) ∧
      0 ≤ S.highFeasibilityResidual b α 1 (-1) αf (path r t) (-2) := by
  rw [value, ← exact_residual]
  dsimp [φ, path]
  constructor <;> linarith

theorem inadmissible (r t : ℝ) :
    (-2 : ℝ) ∉ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path r t) := by
  intro h
  exact (by norm_num [S] : (-2 : ℝ) ∉ S.inputs) h.1

theorem initial {r : ℝ} (hr : -1 ≤ r) :
    0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path r 0) := by
  rw [level]
  dsimp [B, path]
  linarith

theorem candidate_values {r t : ℝ} (hr : -2 ≤ r) (ht : 0 ≤ t) :
    0 ≤ φ (path r t) ∧ 0 ≤ S.cbfValue φ id (path r t) (-2) := by
  rw [candidate_row]
  dsimp [φ, path]
  constructor <;> linarith

theorem left_limit (r : ℝ) : ContinuousWithinAt (path r) (Ico 0 1) 1 :=
  (solution r univ 1 (mem_univ _)).continuousWithinAt.mono (subset_univ _)

/-- The numerical conditions hold from the boundary r = −1 upwards.
The recovered witness −1 is legal, whereas the applied command −2 never is. -/
theorem strictly_weaker {r : ℝ} (hr : -1 ≤ r) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path r t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path r t) ∧
      (-2 : ℝ) ∉ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path r t) := by
  have h : -2 ≤ r := by linarith
  have hs := highBarrier_of_values corner.1 (solution r (Icc 0 1)) (initial hr) smooth sign
    (fun _ ht ↦ (rows h ht.1).1) (fun _ ht ↦ (rows h ht.1).2)
  exact fun t ht ↦ ⟨(hs t ht).1, (hs t ht).2, inadmissible _ _⟩

/-- Only the two numerical rows on [0,1) are used for this call. -/
theorem endpoint {r : ℝ} (hr : -1 ≤ r) :
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (1, path r 1) := by
  have h : -2 ≤ r := by linarith
  exact (highBarrier_of_values_Ico corner.1 (solution r (Ico 0 1)) (left_limit r)
    (initial hr) smooth sign (fun _ ht ↦ (rows h ht.1).1) (fun _ ht ↦ (rows h ht.1).2)
    1 (right_mem_Icc.mpr zero_le_one)).2

/-- The candidate row provides the residual bound through a separate comparison. -/
theorem candidate_endpoint {r : ℝ} (hr : -1 ≤ r) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ (path r t) ∧
      0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path r t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path r t) := by
  have h : -2 ≤ r := by linarith
  exact candidate.high_preserve_of_values_Ico corner.1 (solution r (Ico 0 1))
    (left_limit r) (fun _ _ ↦ mem_univ _) (initial hr) (candidate_values h le_rfl).1
    smooth candidate_certificate.smooth sign (αu := id) (fun _ hs ↦ hs.le)
    (fun _ ht ↦ (rows h ht.1).1) (fun _ ht ↦ (candidate_values h ht.1).2)

/-- Removing the initial bound fails even at a strictly positive time
with strictly positive numerical rows and an actual ODE solution. -/
theorem missing_initial :
    IsSolutionOn (S.closedLoop fun _ ↦ -2) (path (-2)) (Icc 0 (1 / 4)) ∧
      S.highFeasibilityBarrier b α 1 (-1) (path (-2) 0) < 0 ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4),
        0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (t, path (-2) t) (-2) ∧
        0 ≤ S.highFeasibilityResidual b α 1 (-1) αf (path (-2) t) (-2) ∧
        0 ≤ φ (path (-2) t) ∧ 0 ≤ S.cbfValue φ id (path (-2) t) (-2)) ∧
      let t : ℝ := 1 / 4
      let z := path (-2) t
      0 < S.hocbfValue (b ∘ Prod.snd) α 2 (t, z) (-2) ∧
        0 < S.highFeasibilityResidual b α 1 (-1) αf z (-2) ∧
        S.highFeasibilityBarrier b α 1 (-1) z = -1 / 2 ∧
        ¬ (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z)).Nonempty := by
  refine ⟨solution _ _, by norm_num [level, B, path], ?_, ?_⟩
  · intro t ht
    have h := rows (r := -2) le_rfl ht.1
    exact ⟨h.1, h.2, candidate_values le_rfl ht.1⟩
  dsimp only
  rw [value, ← exact_residual, highCorner.high_iff (mem_univ _), level]
  norm_num [φ, B, path]

def slow (t : ℝ) : State := (24 - 3 * t, 1 - (1 / 2) * t)

private theorem upper_level :
    S.highFeasibilityBarrier b α 1 1 = fun z ↦ z.2 - 1 := by
  funext z
  rw [highFeasibilityBarrier, first, feasibilityBarrier]
  exact safety_row z 1

private theorem upper_residual (t : ℝ) :
    S.highFeasibilityResidual b α 1 1 αf (slow t) (1 / 2) = -1 - t / 2 := by
  have hd : fderiv ℝ (fun z : State ↦ z.2 - 1) (slow t) = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (hasFDerivAt_snd.sub_const 1).fderiv
  rw [eq_sub_of_add_eq' (hocbfValue_add_highResidual (t := t)), value, upper_level]
  simp [cbfValue, lieF, lieG, hd, S, αf]
  dsimp [slow]
  ring

/-- Here the fixed witness 1 is physical but does not maximize the row.
Dropping the residual loses that witness. The actual input 1/2 remains feasible. -/
theorem missing_residual :
    IsSolutionOn (S.closedLoop fun _ ↦ 1 / 2) slow (Icc 0 1) ∧
      ContDiff ℝ 1 (S.highFeasibilityBarrier b α 1 1) ∧
      S.highFeasibilityBarrier b α 1 1 (slow 0) = 0 ∧
      (1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (0, slow 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, slow t) ∧
          S.highFeasibilityResidual b α 1 1 αf (slow t) (1 / 2) < 0) ∧
      (1 : ℝ) ∉ S.hocbfInputs (b ∘ Prod.snd) α 2 (1, slow 1) := by
  refine ⟨?_, ?_, by norm_num [upper_level, slow], ?_, ?_, ?_⟩
  · intro t _
    have hx := ((hasDerivAt_id' t).const_mul 3).const_sub 24
    have hy := ((hasDerivAt_id' t).const_mul (1 / 2)).const_sub 1
    rw [dynamics]
    convert! (hx.prodMk hy).hasDerivWithinAt using 1
    ext <;> dsimp [slow] <;> ring
  · rw [upper_level]
    exact contDiff_snd.sub contDiff_const
  · exact ⟨by norm_num [S], by rw [value]; norm_num [slow]⟩
  · intro t ht
    rw [upper_residual]
    refine ⟨⟨by norm_num [S], ?_⟩, by linarith [ht.1]⟩
    rw [value]
    dsimp [slow]
    linarith [ht.2]
  · intro h
    have hv := h.2
    rw [value] at hv
    norm_num [slow] at hv

end

end EndpointValues
