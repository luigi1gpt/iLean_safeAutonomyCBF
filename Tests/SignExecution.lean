module

import all Tests.SignPlant
import all Tests.SignHolds
import all Tests.SignClocks
import ILeanSafeAutonomyCBF.EventDriven.SignSafety

/-! Instantiate both public network theorems on the whole trace of
counterexample 164, including the original first hold and every restart. -/

open Set Filter SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.RestartSign SignClockTests SignHoldsTests

namespace SignExecutionTests

noncomputable section

theorem divergence : Tendsto (fun n ↦ ∑ _k ∈ Finset.range n, (1 : ℝ) / 1) atTop atTop := by
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

def SafeRun (band : Bool) : Prop :=
  (clock band).Covers (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), ∀ _i : Unit, 0 ≤ g (p t)

theorem selected : SafeRun false :=
  selected_low (τ := clock false) (x := x) (y := fun _ : Unit ↦ y)
    (F := fun _ ↦ field A) (g := fun _ ↦ g) (u := fun _ ↦ 0)
    (ego := fun n ↦ ego (tick false n)) (peers := fun n ↦ peers (tick false n))
    (margin := fun _ ↦ 1) (speed := fun _ ↦ 1)
    (fun n _ ↦ hold (tick false n) (tick false (n + 1)))
    (fun _ _ ↦ shared _ _) (fun _ _ ↦ split_hold _ _)
    (fun _ ↦ (faces _ _).1) (fun _ _ ↦ (faces _ _).2)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) divergence (fun _ ↦ (safe 0).2.1.le)
    keep selected_dwell first_sel

theorem hysteresis : SafeRun true :=
  band_low (τ := clock true) (x := x) (y := fun _ : Unit ↦ y)
    (F := fun _ ↦ field A) (g := fun _ ↦ g) (u := fun _ ↦ 0)
    (ego := fun n ↦ ego (tick true n)) (peers := fun n ↦ peers (tick true n))
    (margin := fun _ ↦ 1) (speed := fun _ ↦ 1)
    (fun n _ ↦ hold (tick true n) (tick true (n + 1)))
    (fun _ _ ↦ shared _ _) (fun _ _ ↦ split_hold _ _)
    (fun _ ↦ (faces _ _).1) (fun _ _ ↦ (faces _ _).2)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) divergence (fun _ ↦ (safe 0).2.1.le)
    (fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ _ j ↦ (continuous_column j).continuousOn)
    (fun n _ ↦ band_gap n) (fun _ _ ↦ growth _ _) first_band

end

end SignExecutionTests
