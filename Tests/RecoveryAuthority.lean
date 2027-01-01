module

import ILeanSafeAutonomyCBF.Recovery.Authority
import all Tests.Counterexamples.RecoveryAuthority
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Input headroom for counterexample 180

With cap 3 and disturbance radius 1, the input 3 guarantees a rate of 1.
A constant downward disturbance realizes this bound along a recovering solution.
Increasing the radius to 2 exhausts the entire acceleration budget.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Recovery
open Counterexamples.RecoveryAuthority

namespace RecoveryAuthorityTests

noncomputable section

theorem boundary (z : ℝ × ℝ) :
    RobustLower (plant 3) ((plant 3).iteratedLieF Prod.fst (2 - 1)) z 3 {w | ‖w‖ ≤ 2} 0 ∧
    ¬ (∃ ε > 0, RobustLower (plant 3) ((plant 3).iteratedLieF Prod.fst (2 - 1)) z 3
      {w | ‖w‖ ≤ 2} ε) ∧
    ‖((0, -2) : ℝ × ℝ)‖ ≤ 2 ∧
    actual (plant 3) ((plant 3).iteratedLieF Prod.fst (2 - 1)) z 3 (0, -2) = 0 := by
  rw [robust_top_iff (m := 2) (by norm_num : (0 : ℝ) ≤ 2),
    positive_top_iff (m := 2) (by norm_num : (0 : ℝ) ≤ 2), acceleration, slack]
  norm_num [Prod.norm_def]

theorem threshold (z : ℝ × ℝ) {cap W : ℝ} (hc : 0 ≤ cap) (hw : 0 ≤ W) :
    0 < (topRow (plant cap) Prod.fst 2 z W).margin (plant cap).inputs ↔ 1 + W < cap := by
  have hcomp : IsCompact (plant cap).inputs := isCompact_Icc
  have hne : (plant cap).inputs.Nonempty := nonempty_Icc.mpr hc
  rw [← positive_margin_iff hcomp hne hw]
  constructor
  · rintro ⟨v, hv, hp⟩
    rw [positive_top_iff (m := 2) hw, slack] at hp
    linarith [show v ≤ cap from hv.2]
  · intro hp
    refine ⟨cap, ⟨hc, le_rfl⟩, ?_⟩
    rw [positive_top_iff (m := 2) hw, slack]
    linarith

def outputs : Bool → ℝ × ℝ → ℝ := fun i ↦ if i then Prod.fst else Prod.snd

def orders : Bool → ℕ := fun i ↦ if i then 2 else 1

theorem common (z : ℝ × ℝ) :
    ∃ v ∈ (plant 3).inputs, ∃ ε > 0, ∀ i, RobustLower (plant 3)
      ((plant 3).iteratedLieF (outputs i) (orders i - 1)) z v {w | ‖w‖ ≤ 1} ε := by
  rw [common_top_iff outputs orders zero_le_one]
  refine ⟨3, ⟨by norm_num, le_rfl⟩, ?_⟩
  have hp : 0 < (topRow (plant 3) Prod.fst 2 z 1).slack 3 := by rw [slack]; norm_num
  intro i
  cases i
  · have he : (plant 3).iteratedLieF Prod.fst (2 - 1) = Prod.snd := position 3
    simp only [topRow, he] at hp
    exact hp
  · exact hp

def path (t : ℝ) : ℝ × ℝ := (-1 + t * t / 2, t)

def push (_ : ℝ × (ℝ × ℝ)) : ℝ := 3

def down (_ : ℝ) : ℝ × ℝ := (0, -1)

theorem solution :
    IsSolutionOn (fun q ↦ (plant 3).closedLoop push q + down q.1) path (Icc 0 2) := by
  intro t _
  have ht := hasDerivAt_id' t
  have hx := ((ht.mul ht).div_const 2).const_add (-1)
  have h : (plant 3).closedLoop push (t, path t) + down t = (t, 1) := by
    norm_num [ControlAffineSystem.closedLoop, plant, push, path, down]
  change HasDerivWithinAt path ((plant 3).closedLoop push (t, path t) + down t) _ _
  rw [h]
  rw [show (1 * t + t * 1) / 2 = t by ring] at hx
  exact (hx.prodMk ht).hasDerivWithinAt

theorem recovered :
    JetOn 2 (executedJet (plant 3) Prod.fst 2 path push down) 0 2 ∧
    (∀ t ∈ Icc 0 2, push (t, path t) ∈ (plant 3).inputs ∧
      1 ≤ executedJet (plant 3) Prod.fst 2 path push down 2 t) ∧
    path 0 = (-1, 0) ∧ path 2 = (1, 2) := by
  refine ⟨jetOn_of_zero_lower (degree 3) solution (fun _ _ ↦ mem_univ _) ?_, ?_, ?_⟩
  · intro i hi t _
    obtain rfl : i = 0 := by omega
    rw [ControlAffineSystem.iteratedLieF_zero, fderiv_fst]
    rfl
  · have hw : ∀ t ∈ Icc (0 : ℝ) 2, ‖down t‖ ≤ (fun _ : ℝ ↦ (1 : ℝ)) t := by
      intro t _
      norm_num [down, Prod.norm_def]
    intro t ht
    refine ⟨⟨by norm_num [push], le_rfl⟩, jet_top_lower hw ?_ t ht⟩
    intro s _
    rw [slack]
    norm_num [push]
  · norm_num [path]

/-- A disturbance of the same norm in the first coordinate already spoils
the first derivative's identification with velocity. -/
theorem lower_projection :
    ‖((1, 0) : ℝ × ℝ)‖ ≤ 1 ∧
    actual (plant 3) Prod.fst (-1, 0) 3 (1, 0) = 1 ∧
    (plant 3).iteratedLieF Prod.fst 1 (-1, 0) = 0 := by
  rw [actual, nominal_eq, position, ControlAffineSystem.lieG, fderiv_fst,
    show (plant 3).iteratedLieF Prod.fst 1 = Prod.snd from position 3]
  norm_num [Prod.norm_def, plant]

end

end RecoveryAuthorityTests
