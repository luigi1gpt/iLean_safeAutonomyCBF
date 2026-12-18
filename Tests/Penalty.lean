module

import ILeanSafeAutonomyCBF

/-! # Penalty weights and the actual hard row, through the public entry -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace PenaltyTests

noncomputable section

def identityGains (_ : ℕ) : ℝ → ℝ := id

example (p : ℕ → ℝ) (i : ℕ) :
    ClassKOn (penaltyGain p identityGains i) (Ici 0) ↔ 0 < p i := by
  have h : ClassKOn (identityGains i) (Ici 0) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, fun _ _ _ _ h ↦ h, rfl⟩
  exact h.penaltyGain_iff (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one

abbrev Channels := EuclideanSpace ℝ (Fin 1)

def actuator (l h : ℝ) : ControlAffineSystem ℝ Channels where
  f _ := 0
  g _ := EuclideanSpace.proj 0
  inputs := (InputBox.euclidean (fun _ ↦ l) (fun _ ↦ h)).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

/-- A later zero invalidates the chain regardless of the first weight. -/
example (p : ℕ → ℝ) (hp : p 1 = 0) (b : ℝ × ℝ → ℝ) :
    ¬ (actuator 0 1).HasHOCBFChain b (penaltyGain p identityGains) 2 0 :=
  not_hasHOCBFChain_of_zero_penalty (by decide : 1 < 2) hp

example (p : ℕ → ℝ) (z : ℝ × ℝ) (l h : ℝ) :
    let A := actuator l h
    let α := penaltyGain p identityGains
    let row := A.hocbfRow Prod.snd α 1 z
    (A.hocbfInputs Prod.snd α 1 z).Nonempty ↔
      l ≤ h ∧ 0 ≤ A.hocbfValue Prod.snd α 1 z (row.minCorner (fun _ ↦ l) (fun _ ↦ h)) := by
  dsimp only
  rw [hocbfInputs_euclidean_iff (l := fun _ ↦ l) (h := fun _ ↦ h) rfl]
  exact and_congr_left' ⟨fun he ↦ he 0, fun he _ ↦ he⟩

/-- A fixed zero input gives an actual endpoint, not a limiting argument. -/
example (x : ℝ) :
    let A := actuator 0 0
    A.penaltyUmin id 1 univ ≤ -A.lieG id x 0 ∧ -A.lieG id x 0 ≤ A.penaltyUmax id 1 univ := by
  let A := actuator 0 0
  have h : A.penaltyLoads id 1 univ ⊆ {0} := by
    rintro _ ⟨y, _, u, hu, rfl⟩
    have he : u = 0 := by
      ext i
      exact le_antisymm (hu i).2 (hu i).1
    simp [he]
  exact penaltyLoad_bounds (bddBelow_singleton.mono h) (bddAbove_singleton.mono h)
    (mem_univ x) (show (0 : Channels) ∈ A.inputs from fun _ ↦ ⟨le_rfl, le_rfl⟩)

end

end PenaltyTests
