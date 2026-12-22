module

import ILeanSafeAutonomyCBF.Learning.Generalization
import all Tests.Counterexamples.Generalization

/-! # Covered states, translated wall problems and a hidden layer -/

open Set Metric SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem
open GeneralizationCounterexamples

namespace GeneralizationChecks

noncomputable section

def score (x : State) : ℝ := x.1 - 3

theorem lip : LipschitzWith 1 score := by
  simpa using! (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).sub (LipschitzWith.const 3)

/-- At the left edge the margin is exhausted, and zero is accepted. -/
example : ∀ x ∈ closedBall ((4, 0) : State) 1, 0 ≤ score x := by
  apply score_nonneg_of_cover (samples := {(4, 0)}) (L := 1) (ρ := 1)
  · exact fun _ hx ↦ ⟨(4, 0), Finset.mem_singleton_self _, hx⟩
  · exact fun _ _ ↦ lip.lipschitzOnWith
  · intro s hs
    obtain rfl := Finset.mem_singleton.mp hs
    norm_num [score]

/-- One ball is rejected and the other has a hard-row witness. -/
example : ∀ x ∈ closedBall ((1, 0) : State) 1 ∪ closedBall (4, 0) 1,
    0 ≤ score x → (scene 0 0).HasQPPath () 1 x := by
  classical
  apply Online.sound_one_of_cover (samples := {(1, 0), (4, 0)}) (ρ := 1)
  · rintro x (hx | hx)
    · exact ⟨(1, 0), by simp, hx⟩
    · exact ⟨(4, 0), by simp, hx⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact .inl ⟨1, lip.lipschitzOnWith, by norm_num [score]⟩
    · refine .inr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rintro ⟨⟩
      refine ⟨1, ?_, by norm_num [row]⟩
      have he : (fun x ↦ (scene 0 0).value () () ((scene 0 0).τ.tick 0, x) 1) = score := by
        funext x
        rw [row, score]
        ring
      rw [he]
      exact lip.lipschitzOnWith

/-- Move the absolute drift reference together with the wall. -/
theorem shift (d a : ℝ) : (scene 0 a).Translation (scene d (a + d)) () (d, 0) where
  clock := rfl
  field := by
    intro x u
    ext <;> simp [scene]
  problem := by
    intro t x
    unfold Online.problem BarrierQP.problem
    congr 1
    · ext u
      simp only [mem_jointInputs, mem_hocbfRow_iff]
      refine and_congr_right fun _ ↦ forall_congr' ?_
      rintro ⟨⟩
      change 0 ≤ (scene d (a + d)).value () () (t, x + (d, 0)) u ↔
        0 ≤ (scene 0 a).value () () (t, x) u
      rw [row, row]
      simp only [Prod.fst_add]
      constructor <;> intro h <;> linarith
    · funext u
      rw [relaxedCLFRow_residual, relaxedCLFRow_residual]
      simp [scene, clfValue, lieF, lieG]

example (d : ℝ) :
    FitsStates (relativeState (0 + d)) score ((scene d (0 + d)).HasQPPath () 1)
      ((fun y : State ↦ y + (d, 0)) '' univ) := by
  apply (shift d 0).fitsStates
  intro x _
  simp [score, relativeState, one]

example : (scene 2 (0 + 2)).HasQPPath () 1 (6, 0) := by
  have hp := counterexample96.2.2.2.1
  have h := ((shift 2 0).hasQPPath_iff).mpr hp
  simpa [show (4 : ℝ) + 2 = 6 by norm_num] using h

example : ¬ (scene 0 0).Translation (scene 2 0) () (2, 0) := by
  intro h
  have he := h.hasQPPath_iff.mpr counterexample96.2.2.2.1
  apply counterexample96.2.2.2.2.1
  simpa [show (4 : ℝ) + 2 = 6 by norm_num] using he

def stationary : Trial State ℝ := ⟨fun _ ↦ (4, 0), fun _ ↦ (0, 0)⟩

theorem screened (c a : ℝ) : (scene c a).InitialOK () := by
  refine fun _ ↦ ⟨Nat.zero_lt_one, ?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  change 0 ≤ barrier c (c + 4, 0)
  norm_num [barrier]

theorem base : (scene 0 4).Solves () stationary where
  screened := screened 0 4
  start := by simp [stationary, scene]
  optimal := by
    intro i _
    refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
    · rintro ⟨⟩
      norm_num [row, stationary]
    · simp [scene, stationary, clfValue, lieF, lieG]
    · intro z _
      change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
      simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)
  ode := by
    intro i _ t _
    change HasDerivWithinAt (fun _ ↦ ((4, 0) : State)) (((4, 0) : State) - (4, 0) + 0) _ t
    rw [sub_self, add_zero]
    exact hasDerivWithinAt_const _ _ _

example (d : ℝ) : (scene d (4 + d)).Solves () (stationary.translate (d, 0)) := by
  apply (shift d 4).solves base rfl _ (screened _ _)
  simp [scene, add_comm]

/-- Swapping distinct output weights together with their hidden units. -/
example (a : Bool → ℝ → ℝ) (σ : ℝ → ℝ) (b : ℝ) :
    let π := Equiv.swap false true
    let w : Bool → ℝ := fun i ↦ if i then 1 else 0
    w ∘ π ≠ w ∧ (fun x ↦ b + ∑ i, w (π i) * σ (a (π i) x)) =
      (fun x ↦ b + ∑ i, w i * σ (a i x)) := by
  intro π w
  refine ⟨?_, hiddenScore_permute π a w σ b⟩
  intro h
  have he := congrFun h false
  simp [π, w] at he

end
end GeneralizationChecks
