module

import ILeanSafeAutonomyCBF.Feasibility.CertifiedHold
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 74: two legal holds with the same endpoints and duration

The stationary input and a complete rotation both return (1,0) after 2π.
Only the stationary trace satisfies the auxiliary inequality throughout.
The level tested here is the first coordinate. No global CBF hypothesis
or optimality assertion is needed for the endpoint relation.
-/

open Set Real SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.RotationHold

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f _ := 0
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight ((-z.2, z.1) : State)
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := by
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
    exact L.lipschitzWith.locallyLipschitz.comp
      (LipschitzWith.prod_snd.locallyLipschitz.neg.prodMk
        LipschitzWith.prod_fst.locallyLipschitz)

def start : State := (1, 0)

def still (_ : ℝ) : State := start

def turn (t : ℝ) : State := (cos t, sin t)

def b : State → ℝ := Prod.fst

theorem field (z : State) (u : ℝ) :
    S.f z + S.g z u = (-(u * z.2), u * z.1) := by
  ext <;> simp [S]

theorem row (z : State) (u : ℝ) : S.cbfValue b id z u = z.1 - u * z.2 := by
  simp [cbfValue, lieF, lieG, b, fderiv_fst, S, sub_eq_add_neg, add_comm]

/-- The level is smooth. At the origin the control coefficient vanishes,
so this example concerns the hold relation rather than Definition 2.3. -/
theorem level_scope : ContDiff ℝ 1 b ∧ ¬ S.IsCBF b := by
  refine ⟨contDiff_fst, ?_⟩
  rintro ⟨_, h⟩
  apply h.regular (0, 0) rfl
  ext
  simp [lieG, b, S, fderiv_fst]

theorem still_margin (t : ℝ) : b (still t) = 1 ∧ S.cbfValue b id (still t) 0 = 1 := by
  rw [row]
  norm_num [still, start, b]

theorem still_solution : IsSolutionOn (S.closedLoop fun _ ↦ 0) still (Icc 0 (2 * π)) := by
  intro t _
  rw [closedLoop, field, zero_mul, zero_mul, neg_zero]
  exact hasDerivWithinAt_const t (Icc 0 (2 * π)) start

theorem turn_solution : IsSolutionOn (S.closedLoop fun _ ↦ 1) turn (Icc 0 (2 * π)) := by
  intro t _
  rw [closedLoop, field, one_mul, one_mul]
  exact ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).hasDerivWithinAt

theorem endpoints : turn 0 = start ∧ turn (2 * π) = start := by
  simp [turn, start]

/-- Checking even both endpoints of the applied row misses the violation. -/
theorem endpoints_pass :
    S.cbfValue b id (turn 0) 1 = 1 ∧ S.cbfValue b id (turn (2 * π)) 1 = 1 := by
  simp [endpoints.1, endpoints.2, row, start]

theorem halfway :
    π ∈ Ioo (0 : ℝ) (2 * π) ∧ turn π ∉ ({start} : Set State) ∧
    b (turn π) = -1 ∧ S.cbfValue b id (turn π) 1 = -1 := by
  refine ⟨⟨pi_pos, by linarith [pi_pos]⟩, ?_⟩
  rw [row]
  norm_num [turn, b, start]

theorem minimum : IsLeast ((b ∘ turn) '' Icc (0 : ℝ) (2 * π)) (-1) := by
  refine ⟨⟨π, Ioo_subset_Icc_self halfway.1, halfway.2.2.1⟩, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact Real.neg_one_le_cos t

theorem stationary {X : Set State} (hx : start ∈ X) :
    S.IsCertifiedHoldOn b id X 0 (2 * π) 0 still := by
  refine ⟨mul_pos zero_lt_two pi_pos, ⟨le_rfl, zero_le_one⟩, still_solution,
    fun _ _ ↦ hx, fun t _ ↦ zero_le_one.trans (still_margin t).2.ge⟩

theorem turn_not_certified (X : Set State) :
    ¬ S.IsCertifiedHoldOn b id X 0 (2 * π) 1 turn := by
  intro h
  have hr := h.row π (Ioo_subset_Icc_self halfway.1)
  rw [halfway.2.2.2] at hr
  exact not_le.mpr neg_one_lt_zero hr

/-- The implication fails on the singleton, where the rotation also leaves
the domain, and on the full space, where only the row fails. -/
theorem same_endpoints {X : Set State} (hx : start ∈ X) :
    S.HasCertifiedHold b id X (turn 0) (turn (2 * π)) ∧
      ¬ S.IsCertifiedHoldOn b id X 0 (2 * π) 1 turn := by
  refine ⟨?_, turn_not_certified X⟩
  rw [endpoints.1, endpoints.2]
  exact (stationary hx).forget

theorem counterexample74 :
    S.IsCertifiedHoldOn b id {start} 0 (2 * π) 0 still ∧
    (1 : ℝ) ∈ S.inputs ∧ IsSolutionOn (S.closedLoop fun _ ↦ 1) turn (Icc 0 (2 * π)) ∧
    turn 0 = still 0 ∧ turn (2 * π) = still (2 * π) ∧
    (∀ t, b (still t) = 1 ∧ S.cbfValue b id (still t) 0 = 1) ∧
    S.cbfValue b id (turn 0) 1 = 1 ∧ S.cbfValue b id (turn (2 * π)) 1 = 1 ∧
    π ∈ Ioo (0 : ℝ) (2 * π) ∧ turn π ∉ ({start} : Set State) ∧
    b (turn π) = -1 ∧ S.cbfValue b id (turn π) 1 = -1 ∧
    (S.HasCertifiedHold b id {start} (turn 0) (turn (2 * π)) ∧
      ¬ S.IsCertifiedHoldOn b id {start} 0 (2 * π) 1 turn) ∧
    (S.HasCertifiedHold b id univ (turn 0) (turn (2 * π)) ∧
      ¬ S.IsCertifiedHoldOn b id univ 0 (2 * π) 1 turn) := by
  exact ⟨stationary rfl, ⟨zero_le_one, le_rfl⟩, turn_solution, endpoints.1, endpoints.2,
    still_margin, endpoints_pass.1, endpoints_pass.2, halfway.1, halfway.2.1, halfway.2.2.1,
    halfway.2.2.2, same_endpoints rfl, same_endpoints (mem_univ _)⟩

end

end Counterexamples.RotationHold
