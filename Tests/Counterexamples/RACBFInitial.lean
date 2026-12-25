module

import Examples.RACBFSecondOrder
import ILeanSafeAutonomyCBF.Adaptive.Relaxation
import all Tests.Counterexamples.PACBFInitial
import all Tests.AuxiliaryInitial
import all Tests.Counterexamples.AuxiliaryBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 125. Missing auxiliary levels in the initial condition of Theorem 6.4

The auxiliary flow is the one from counterexample 118. The same joint
feedback works on the whole state space. It preserves the main chain
even when the physical output becomes negative. The strict variant
starts in the interior of both main inequalities.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open AuxiliaryInitial (orbit initial solution original_path)
open Examples.DoubleIntegrator (integrator)
open AuxiliaryBoundsCounterexample (path)
open Examples.RACBFSecondOrder

namespace Counterexamples.RACBFInitial

noncomputable section

/-- Reuse counterexample 118 on the second factor. -/
theorem lipschitz : ∃ K, LipschitzWith K k := by
  obtain ⟨_, h⟩ := PACBFInitial.lipschitz
  have haux : LipschitzWith 1 (fun p : ℝ × State ↦ (p.1, p.2.2)) := by
    simpa using (LipschitzWith.prod_fst.prodMk
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd) :
        LipschitzWith _ (fun p : ℝ × State ↦ (p.1, p.2.2)))
  exact ⟨_, (LipschitzWith.const (0 : ℝ)).prodMk (h.comp haux)⟩

/-- Both closed-loop factors have the same flow for any pair of initial states. -/
def trajectory (y : State) (t : ℝ) : State := (orbit y.1 t, orbit y.2 t)

theorem start (y : State) : trajectory y 0 = y := by simp [trajectory, initial]

theorem physical (z : ℝ × ℝ) : IsSolution (S.closedLoop (fun _ ↦ 0)) (orbit z) := by
  intro t ht
  simpa [closedLoop, S, integrator, AuxiliaryBoundsCounterexample.feedback]
    using solution z t ht

theorem joint_solution (y : State) :
    IsSolution ((joint S A).closedLoop k) (trajectory y) := by
  intro t ht
  unfold trajectory
  simpa [closedLoop, S, joint, k, A, integrator, augment,
      AuxiliaryBoundsCounterexample.feedback]
    using (physical y.1 t ht).prodMk (solution y.2 t ht)

theorem complete : IsForwardComplete ((joint S A).closedLoop k) :=
  fun y ↦ ⟨_, joint_solution y, start y⟩

def bad (t : ℝ) : State := (path t, path t)

theorem bad_solution : IsSolution ((joint S A).closedLoop k) bad := by
  have h : bad = trajectory ((1, -3), (1, -3)) := by
    funext t
    simp [bad, trajectory, original_path]
  rw [h]
  exact joint_solution _

/-- Every point satisfies both execution rows, not just the supremum test. -/
theorem both_zero (t : ℝ) (y : State) :
    A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) (k (t, y)).2 = 0 ∧
      value S A D t y (k (t, y)) = 0 := by
  rw [aux_value, main_value]
  dsimp [k]
  constructor <;> ring

theorem bad_start : bad 0 = ((1, -3), (1, -3)) := by
  simp [bad, ← original_path, initial]

theorem bad_level :
    A.hocbfPsi (D.r ∘ Prod.snd) D.β 1 (0, (bad 0).2) = -2 ∧
    (bad 0).2 ∉ auxRegion A D 0 := by
  rw [aux_first, aux_iff, bad_start]
  norm_num

/-- The lower levels of the main chain vanish even after loss of physical safety. -/
theorem diagonal (z : ℝ × ℝ) (t : ℝ) : (z, z) ∈ region S A D t := by
  simp [region_iff]

/-- The physical output on the bad orbit crosses zero after half a second. -/
theorem crossing (t : ℝ) : D.b (bad t).1 < 0 ↔ 1 / 2 < t :=
  PACBFInitial.crossing t

/-- Even the time signal on the counterexample is globally Lipschitz
on [0,∞), in addition to the state-feedback law. -/
theorem signal_lipschitz :
    LipschitzOnWith 7 (fun t ↦ k (t, bad t)) (Ici (0 : ℝ)) := by
  have he : (fun t ↦ k (t, bad t)) =
      (fun t ↦ ((0 : ℝ), (5 - 2 * t) * Real.exp (-t))) := by
    funext t
    refine Prod.ext rfl ?_
    dsimp [bad, k, AuxiliaryBoundsCounterexample.path]
    ring
  rw [he]
  refine (convex_Ici _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t ↦ ((0 : ℝ), (2 * t - 7) * Real.exp (-t))) ?_ ?_
  · intro t _
    have h := (((hasDerivAt_id' t).const_mul 2).const_sub 5).mul (hasDerivAt_id' t).neg.exp
    have hd : HasDerivAt (fun t ↦ (5 - 2 * t) * Real.exp (-t)) ((2 * t - 7) * Real.exp (-t)) t := by
      convert h using 1
      simp only [Pi.neg_apply]
      ring
    exact ((hasDerivAt_const t (0 : ℝ)).prodMk hd).hasDerivWithinAt
  · intro t ht
    rw [← NNReal.coe_le_coe]
    change ‖((0 : ℝ), (2 * t - 7) * Real.exp (-t))‖ ≤ _
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.exp_neg, ← div_eq_mul_inv,
      abs_div, abs_of_pos (Real.exp_pos t)]
    norm_num only [NNReal.coe_ofNat, max_le_iff]
    refine ⟨by norm_num, (div_le_iff₀ (Real.exp_pos t)).mpr ?_⟩
    rw [abs_le]
    constructor <;> linarith [Real.add_one_le_exp t, mem_Ici.mp ht]

theorem expanded_zero (y : State) (t : ℝ) :
    A.autonomousValue D.r D.β D.m y.2 (k (t, y)).2 = 0 ∧
    (joint S A).autonomousValue (fun z ↦ D.b z.1 - D.r z.2) D.α D.m y (k (t, y)) = 0 := by
  rw [(expansion y (k (t, y))).1, (expansion y (k (t, y))).2]
  dsimp [k]
  constructor <;> ring

/-- Counterexample 125 to inferring physical safety from just the initial
intersection (6.29) and r(0) > 0. The main intersection remains invariant
along this solution. -/
theorem counterexample125 :
    IsRACBFWith S A D 0 ∧ Signs D ∧
    (∃ K, LipschitzWith K k) ∧ IsForwardComplete ((joint S A).closedLoop k) ∧
    LipschitzOnWith 7 (fun t ↦ k (t, bad t)) (Ici (0 : ℝ)) ∧
    (∀ t y, k (t, y) ∈ inputs S A D t y) ∧
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (region S A D) 0 ∧
    IsSolution ((joint S A).closedLoop k) bad ∧
    IsSolution (S.closedLoop (fun _ ↦ 0)) (fun t ↦ (bad t).1) ∧
    bad 0 = ((1, -3), (1, -3)) ∧ 0 < D.r (bad 0).2 ∧
    bad 0 ∈ region S A D 0 ∧ (bad 0).2 ∉ auxRegion A D 0 ∧
    (∀ t ≥ (0 : ℝ), bad t ∈ region S A D t) ∧
    D.b (bad 1).1 = -Real.exp (-1) ∧ D.b (bad 1).1 < 0 := by
  refine ⟨certificate, signs, lipschitz, complete, signal_lipschitz, admissible,
    certificate.region_invariant signs.main (fun y _ _ t _ ↦ admissible t (y t)),
    bad_solution, ?_, bad_start, ?_, diagonal _ _, bad_level.2, fun t _ ↦ diagonal _ t, ?_,
    (crossing 1).mpr (by norm_num)⟩
  · change IsSolution (S.closedLoop (fun _ ↦ 0)) path
    rw [← original_path]
    exact physical _
  · rw [bad_start]
    exact zero_lt_one
  · norm_num [D, bad, AuxiliaryBoundsCounterexample.path]

/-- The issue persists for strict initial inequalities and a strictly
positive main margin at every finite time. -/
def interior : ℝ → State := trajectory ((2, -3), (1, -3))

theorem strict_levels (t : ℝ) :
    D.margin (t, interior t) = (1 + t) * Real.exp (-t) ∧
    psi S A D 1 (t, interior t) = Real.exp (-t) ∧
    D.b (interior t).1 = (2 - t) * Real.exp (-t) := by
  rw [first]
  dsimp [interior, trajectory, orbit, D, Data.margin]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem strict_variant :
    IsSolution ((joint S A).closedLoop k) interior ∧
    0 < D.r (interior 0).2 ∧ (interior 0).2 ∉ auxRegion A D 0 ∧
    (∀ t ≥ (0 : ℝ), k (t, interior t) ∈ inputs S A D t (interior t) ∧
      0 < D.margin (t, interior t) ∧ 0 < psi S A D 1 (t, interior t)) ∧
    D.b (interior 3).1 < 0 := by
  refine ⟨joint_solution _, ?_, ?_, ?_, ?_⟩
  · rw [interior, start]
    exact zero_lt_one
  · rw [interior, start, aux_iff]
    norm_num
  · intro t ht
    rw [(strict_levels t).1, (strict_levels t).2.1]
    exact ⟨admissible _ _, mul_pos (by linarith) (Real.exp_pos _), Real.exp_pos _⟩
  · rw [(strict_levels 3).2.2]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)

/-- For this feedback and diagonal starts the exact condition is membership
in the *full* auxiliary region. Necessity uses the same escape time as 118.
No claim of necessity is made for arbitrary plants or feedbacks. -/
theorem diagonal_iff (z : ℝ × ℝ) :
    (∀ y, IsSolution ((joint S A).closedLoop k) y → y 0 = (z, z) →
      ∀ t ≥ (0 : ℝ), 0 ≤ D.b (y t).1) ↔ z ∈ auxRegion A D 0 := by
  constructor
  · intro h
    have hflow := h _ (joint_solution (z, z)) (start _)
    have hp : 0 ≤ z.1 := by
      have h₀ := hflow 0 le_rfl
      rw [start] at h₀
      exact h₀
    refine (aux_iff 0 z).mpr ⟨hp, le_of_not_gt fun hn ↦ ?_⟩
    obtain ⟨t, ht, he⟩ := PACBFInitial.leaves hp (by linarith)
    exact he.not_ge (hflow t ht)
  · intro hz y hy h₀ t ht
    have hinit : y 0 ∈ safe S A D 0 := by rw [h₀]; exact ⟨diagonal _ _, hz⟩
    exact certificate.physical signs hy hinit (fun s _ ↦ admissible s _) t ht

/-- A positive control case with a nonzero, strictly positive main margin.
The auxiliary and main first levels begin on their admissible boundaries. -/
def good : ℝ → State := trajectory ((2, -2), (1, -1))

theorem good_initial : good 0 ∈ safe S A D 0 := by
  rw [good, start]
  exact ⟨(region_iff _ _).mpr (by norm_num), (aux_iff _ _).mpr (by norm_num)⟩

theorem positive_example :
    IsSolution ((joint S A).closedLoop k) good ∧ good 0 ∈ safe S A D 0 ∧
    ∀ t ≥ (0 : ℝ), good t ∈ safe S A D t ∧
      D.r (good t).2 = Real.exp (-t) ∧ D.b (good t).1 = 2 * Real.exp (-t) ∧
      0 < D.r (good t).2 ∧ D.r (good t).2 < D.b (good t).1 := by
  have hinv := certificate.forwardInvariant_of_feedback (k := k) signs
    (fun s _ z ↦ admissible s z)
  refine ⟨joint_solution _, good_initial, fun t ht ↦
    ⟨hinv good (joint_solution _) good_initial t ht, ?_⟩⟩
  norm_num [good, trajectory, orbit, D]
  constructor <;> linarith [Real.exp_pos (-t)]

end

end Counterexamples.RACBFInitial
