module

import ILeanSafeAutonomyCBF.Dynamics.ChannelDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Definition 3.4 on q' = v + u₁, v' = u₂

The isolated second channel has order two for q. With both active the
second derivative is u₂ + u₁', so dropping the first channel is unsound.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace ChannelDegreeTests

noncomputable section

abbrev Pair := ℝ × ℝ

def plant : ControlAffineSystem Pair Pair where
  f := fun z ↦ (z.2, 0)
  g := fun _ ↦ ContinuousLinearMap.id ℝ Pair
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def axis (j : Fin 2) : Pair := if j = 0 then (1, 0) else (0, 1)
def order (j : Fin 2) : ℕ := if j = 0 then 1 else 2

theorem drift_q : plant.iteratedLieF Prod.fst 1 = Prod.snd := by
  funext z
  change plant.lieF Prod.fst z = _
  rw [lieF, fderiv_fst]
  rfl

theorem drift_v : plant.lieF Prod.snd = 0 := by
  funext z
  rw [lieF, fderiv_snd]
  rfl

theorem first : plant.HasChannelDegreeOn Prod.fst univ (1, 0) 1 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_fst
  · intro i hi
    omega
  · intro z _
    simp [lieG, fderiv_fst, plant]

theorem second : plant.HasChannelDegreeOn Prod.fst univ (0, 1) 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · rw [drift_q]
      exact differentiableAt_snd
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    simp [lieG, fderiv_fst, plant]
  · intro z _
    rw [show 2 - 1 = 1 by decide, drift_q]
    simp [lieG, fderiv_snd, plant]

theorem pair_order : plant.HasRelativeDegreeSetOn Prod.fst univ axis order := by
  intro j
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact first
  · exact second

theorem auxiliary_orders :
    IsGreatest (range order) 2 ∧ ∀ j, order j + (2 - order j) = 2 ∧
      (0 < 2 - order j ↔ j = 0) := by
  have hm : IsGreatest (range order) 2 := by
    refine ⟨⟨1, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    unfold order
    split <;> decide
  refine ⟨hm, fun j ↦ ?_⟩
  obtain ⟨he, _, hp⟩ := pair_order.auxiliary_depth hm j
  exact ⟨he, hp.trans (by unfold order; split <;> simp_all)⟩

/-- A non-spanning selection can have a minimum above the full row order. -/
theorem restricted_inputs :
    plant.HasRelativeDegreeSetOn Prod.fst univ (fun _ : Unit ↦ (0, 1)) (fun _ ↦ 2) ∧
      ¬ plant.HasRelativeDegreeOn Prod.fst univ 2 := by
  refine ⟨fun _ ↦ second, fun h ↦ ?_⟩
  exact (by decide : ¬ 2 ≤ 1) (h.le_channel_degree first)

/-- Two distinct coordinate channels at the same order remain distinguishable. -/
theorem repeated_order :
    axis 0 ≠ axis 1 ∧
      plant.HasRelativeDegreeSetOn (fun z ↦ z.1 + z.2) univ axis (fun _ ↦ 1) := by
  refine ⟨by simp [axis], ?_⟩
  intro j
  change plant.HasChannelDegreeOn (fun z ↦ z.1 + z.2) univ (axis j) 1
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_fst.add differentiableAt_snd
  · intro i hi
    omega
  · intro z _
    change plant.lieG (fun z ↦ z.1 + z.2) z (axis j) ≠ 0
    rw [lieG, fderiv_fun_add differentiableAt_fst differentiableAt_snd]
    unfold axis
    split <;> simp [plant, fderiv_fst, fderiv_snd]

/-- No finite degree for the first axis and the velocity output. -/
theorem missing_channel (m : ℕ) :
    ¬plant.HasChannelDegreeOn Prod.snd univ (1, 0) m := by
  have hn (i : ℕ) : plant.iteratedLieF Prod.snd (i + 1) = 0 := by
    induction i with
    | zero => exact drift_v
    | succ i ih =>
      rw [iteratedLieF_succ, ih]
      funext z
      simp [lieF]
  intro h
  apply h.leading 0 (mem_univ _)
  cases m - 1 with
  | zero => simp [lieG, fderiv_snd, plant]
  | succ i => simp [hn i, lieG]

def isolated (t : ℝ) : Pair := (t * t, t + t)
def mixed (t : ℝ) : Pair := (t * t, t)

theorem isolated_solution :
    IsSolution (plant.closedLoop (fun _ ↦ (2 : ℝ) • (0, 1))) isolated := by
  intro t _
  have hd := hasDerivAt_id' t
  simpa [isolated, closedLoop, plant, one_add_one_eq_two] using!
    ((hd.mul hd).prodMk (hd.add hd)).hasDerivWithinAt (s := Ici 0)

theorem isolated_derivative (t : ℝ) (ht : 0 ≤ t) :
    iteratedDerivWithin 2 (Prod.fst ∘ isolated) (Ici 0) t = 2 := by
  rw [second.iteratedDerivWithin_leading (k := fun _ ↦ 2) isolated_solution
    (fun _ _ ↦ mem_univ _) (uniqueDiffOn_Ici 0) ht]
  change plant.lieF (plant.iteratedLieF Prod.fst 1) _ +
    plant.lieG (plant.iteratedLieF Prod.fst 1) _ (0, 1) * 2 = 2
  rw [drift_q, drift_v]
  simp [lieG, fderiv_snd, plant]

/-- The mixed input (t,1) has second component one, yet q'' is two. -/
theorem mixed_derivative :
    IsSolution (plant.closedLoop (fun p ↦ (p.1, 1))) mixed ∧
      ∀ t ≥ 0, iteratedDerivWithin 2 (Prod.fst ∘ mixed) (Ici 0) t ≠ 1 := by
  constructor
  · intro t _
    have hd := hasDerivAt_id' t
    simpa [mixed, closedLoop, plant] using!
      ((hd.mul hd).prodMk hd).hasDerivWithinAt (s := Ici 0)
  · intro t ht
    change iteratedDerivWithin 2 (Prod.fst ∘ isolated) (Ici 0) t ≠ 1
    rw [isolated_derivative t ht]
    norm_num

end

end ChannelDegreeTests
