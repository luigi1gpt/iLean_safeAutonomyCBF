module

import ILeanSafeAutonomyCBF
import all IntegralDemo.ParameterSearch
import all IntegralDemo.CertifiedRegion
import all IntegralDemo.Horizon
import all IntegralDemo.RegularDepth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Stopping tests on actual sixty-call feedback records

The mixed batch uses one plant, clock and objective for both starts.
There is one failure in 61 calls but one failure in just two draws.
A separate batch uses the integrator with its fitted model.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.Learning.Feedback
open IntegralDemo.ParameterSearch IntegralDemo.CertifiedRegion IntegralDemo.RegularDepth

namespace IntegralDemo.StoppingRate

noncomputable section

/-- On the drift plant the trajectory 3 - 2t stays above 2 for the half-second
window. The zero command is feasible and achieves the least possible cost. -/
theorem passed : drift.feedbackLabel 1 60 none 3 1 60 := by
  let r : Trial ℝ ℝ := ⟨fun t ↦ 3 - 2 * t, fun _ ↦ (0, 0)⟩
  have hw : drift.Window 1 none 3 r 60 := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [r, drift, SampledData.Schedule.periodic]
    · intro i hi
      have ht : drift.τ.tick i ≤ 1 / 2 :=
        (drift.τ.strict.monotone (show i ≤ drift.steps from hi.le)).trans_eq horizon
      have hx : 2 ≤ r.x (drift.τ.tick i) := by
        change 2 ≤ 3 - 2 * drift.τ.tick i
        linarith
      change (drift.problem 1 (drift.τ.tick i, r.x (drift.τ.tick i))).IsOptimal (0, 0)
      refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
      · intro _
        let x := r.x (drift.τ.tick i)
        change 0 ≤ fderiv ℝ Prod.snd (drift.τ.tick i, x) (1, -2) +
          powerGain 1 1 x + fderiv ℝ (fun z : ℝ ↦ z) x 0
        rw [powerGain_of_nonneg (zero_le_two.trans hx), Real.rpow_one, one_mul,
          hasFDerivAt_snd.fderiv, map_zero]
        change 0 ≤ -2 + r.x (drift.τ.tick i) + 0
        linarith
      · simp [drift, full, O, ControlAffineSystem.clfValue, ControlAffineSystem.lieF,
          ControlAffineSystem.lieG]
      · intro z _
        change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
        simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)
    · intro i _ t _
      change HasDerivWithinAt (fun s : ℝ ↦ 3 - 2 * s) ((-2 : ℝ) + 0) _ t
      simpa using (((hasDerivAt_id' t).const_mul 2).const_sub 3).hasDerivWithinAt
        (s := Icc (drift.τ.tick i) (drift.τ.tick (i + 1)))
  exact hw.label (by decide)

/-- The physically viable start 1/2 fails on the very first call. -/
theorem failed : drift.feedbackLabel 1 60 none (1 / 2) (-1) 1 := by
  refine ⟨0, by decide, rfl, ⟨fun _ ↦ 1 / 2, fun _ ↦ 0⟩, rfl, by simp, by simp,
    .inr ⟨rfl, ?_⟩⟩
  intro h
  change (drift.problem 1 (drift.τ.tick 0, 1 / 2)).IsFeasible at h
  obtain ⟨u, hu, hrow⟩ := Online.isFeasible_iff.mp h
  apply fails (1 / 2) (by norm_num [D])
  exact Online.hasQPPath_one_iff.mpr (Online.isolated_feasible_iff.mpr ⟨u, hu, hrow ()⟩)

def mixed : Batch Bool ℝ where
  pool := {false, true}
  rows := {false, true}
  state i := if i then 3 else 1 / 2
  sign i := if i then 1 else -1
  queries i := if i then 60 else 1

def protocol : Protocol Bool ℝ (StateClassifier ℝ Unit) :=
  drift.feedbackProtocol 1 60 (fun x ↦ 0 ≤ x) (fun _ _ _ ↦ False)
    (fun _ _ ↦ False) (1 / 50) (by norm_num)

theorem recorded : protocol.Recorded none mixed := by
  refine ⟨fun _ hi _ ↦ hi, ?_⟩
  intro i hi
  refine ⟨hi, Feedback.admitted_none.mpr ?_, ?_, ?_, ?_⟩
  · change 0 ≤ mixed.state i
    cases i <;> norm_num [mixed]
  · cases i <;> norm_num [mixed]
  · cases i <;> decide
  · cases i
    · exact failed
    · exact passed

theorem depth : mixed.AtDepth 60 := by
  have hd (i : Bool) (hi : i ∈ mixed.rows) :
      drift.feedbackLabel 1 60 none (mixed.state i) (mixed.sign i) (mixed.queries i) :=
    (recorded.valid i hi).2.2.2.2
  exact Batch.atDepth_of_feedbackLabel (by decide : 0 < 60) hd

theorem rates : mixed.HasRate (1 / 61) ∧ mixed.HasSampleRate (1 / 2) := by
  norm_num [Batch.HasRate, Batch.HasSampleRate, Batch.failures, Batch.calls, mixed,
    Finset.filter_insert, Finset.filter_singleton]

/-- All failures were immediate, so the sharp lower bound is attained. -/
theorem bounds :
    60 * ((1 : ℝ) / 61) / (1 + (60 - 1) * (1 / 61)) = 1 / 2 ∧
      (1 : ℝ) / 2 ≤ min 1 (60 * (1 / 61)) := by
  have he := (depth.lower_eq_iff rates.1 rates.2).mpr (by
    intro i hi
    cases i
    · rfl
    · norm_num [Batch.failures, mixed] at hi)
  simpa only [Nat.cast_ofNat] using And.intro he (depth.rate_bounds rates.1 rates.2).2

/-- The original rule stops. The threshold scaled to bound the sample
failure rate rejects precisely this low call rate. -/
theorem changed_stop : mixed.Stops (1 / 50) ∧ ¬ mixed.Stops ((1 / 50) / 60) := by
  refine ⟨⟨_, rates.1, by norm_num⟩, fun hs ↦ ?_⟩
  have h := depth.sample_lt_of_stops (δ := 1 / 50) rates.2 (by
    simpa only [Nat.cast_ofNat] using hs)
  norm_num at h

/-- The separate fitted integrator reaches all sixty successful decisions. -/
def fitted : Batch Unit ℝ := ⟨{()}, {()}, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 60⟩

theorem fitted_rates : fitted.HasRate 0 ∧ fitted.HasSampleRate 0 := by
  norm_num [Batch.HasRate, Batch.HasSampleRate, Batch.calls, Batch.failures, fitted,
    Finset.filter_singleton]

theorem corrected_stop : fitted.Stops ((1 / 50) / 60) ∧
    ∀ f, fitted.HasSampleRate f → f < 1 / 50 := by
  have labels (i : Unit) (_ : i ∈ fitted.rows) :
      O.feedbackLabel 1 60 (some C) (fitted.state i) (fitted.sign i) (fitted.queries i) :=
    (Horizon.sixty 1).2
  have hd : fitted.AtDepth 60 := Batch.atDepth_of_feedbackLabel (by decide : 0 < 60) labels
  have hs : fitted.Stops ((1 / 50) / 60) := ⟨_, fitted_rates.1, by norm_num⟩
  exact ⟨hs, fun _ hf ↦ hd.sample_lt_of_stops hf (by simpa only [Nat.cast_ofNat] using hs)⟩

end
end IntegralDemo.StoppingRate
