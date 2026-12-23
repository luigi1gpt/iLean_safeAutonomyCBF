module

import all IntegralDemo.ParameterSearch
import all IntegralDemo.ActivationScore
import all IntegralDemo.SearchPriority
import all IntegralDemo.CertifiedRegion
import all IntegralDemo.HighOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-! # Direct reuse of (5.4) and (5.21) along downstream solutions -/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.PowerRegularity

noncomputable section

section OnlineTrial
open ParameterSearch

/-- For this one-step experiment the power test supplies the regularity
used in the actual held derivative, including at the switching endpoints. -/
theorem regular {p : ℝ} (hp : 0 < p) : O.Regular p (trial p) := by
  have hv : O.Valid p := (verified hp).1.1
  refine hv.regular_of_le_two (fun _ ↦ Nat.le_succ _) (fun _ _ _ ↦ contDiffAt_snd)
    (fun _ _ _ ↦ contDiffAt_const) ?_
  intro j i hi
  change i + 1 < 1 at hi
  omega

theorem boundary_rate {p t : ℝ} (hp : 0 < p) (ht : t ∈ Icc (O.τ.tick 0) (O.τ.tick 1)) :
    HasDerivWithinAt (trial p).x 0 (Icc (O.τ.tick 0) (O.τ.tick 1)) t := by
  have h := (solves p).hasDerivWithinAt_value (regular hp) () Nat.one_pos ht
  change HasDerivWithinAt (trial p).x
    (O.value p () (t, 0) 0 - powerGain p 1 0) (Icc (O.τ.tick 0) (O.τ.tick 1)) t at h
  simpa only [row, powerGain_of_nonneg le_rfl, Real.rpow_one, mul_zero, sub_zero] using h

/-- Joint P2-01 to P2-03 validation. The slope of the actual measured
score is obtained from its local realization, independently of the
stopping rule. The rate of the physical output uses the returned gain. -/
theorem joint {p : ℝ} (hp : 0 < p) :
    ∃ z, SearchPriority.L.StrictRun A SearchPriority.axis SearchPriority.perturb 2 (p, 0) z ∧
      z = (p, 0) ∧ A.Verified z ∧
      (∀ D, A.RealizesNear D z.1 → DifferentiableAt ℝ D z.1 ∧ deriv D z.1 = 0) ∧
      O.Regular z.1 (trial z.1) ∧ O.Safe (trial z.1) ∧
      ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick 1),
        HasDerivWithinAt (trial z.1).x 0 (Icc (O.τ.tick 0) (O.τ.tick 1)) t := by
  obtain ⟨z, hr, unique⟩ := SearchPriority.unique 1 hp
  have hz := (hr.verified (verified hp)).1
  have hzpos : 0 < z.1 := (hz.1.1 () 0 Nat.one_pos).1
  have hreg := regular hzpos
  have hsafe := (solves z.1).safe_of_rows hreg (fun _ _ _ _ _ ↦ (row z.1 _).ge)
  exact ⟨z, hr, (unique _ (SearchPriority.skip_then_stop hp)).symm, hz,
    fun _ h ↦ ActivationScore.flat h, hreg, hsafe, fun _ ht ↦ boundary_rate hzpos ht⟩

end OnlineTrial

section MovingOutput
open HighOrder CertifiedRegion

/-- For the second-order example the first recursive level is the
velocity t. Its derivative is one, even when taken from within [0,T]. -/
theorem expanded_iff {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    (-1 : ℝ) ∈ second.inputs S () (path t) ↔ 0 ≤ 1 + t := by
  have reg : second.Regular S := by
    refine ⟨fun _ ↦ chain, ?_, fun _ _ _ _ h ↦ h.le⟩
    intro j i l hi
    change i + l + 1 < 2 at hi
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
    exact differentiable_fst
  have hu := uniqueDiffOn_Icc hT _ ht
  have h := reg.mem_inputs_iff_rate () (solution T) ht ht.1 hu
  change (-1 : ℝ) ∈ second.inputs S () (path t) ↔ (-1 : ℝ) ∈ S.inputs ∧
    0 ≤ derivWithin (S.autonomousPsi b α 1 ∘ path) (Icc 0 T) t +
      S.autonomousPsi b α 1 (path t) at h
  rw [h, first]
  have hd : derivWithin (Prod.snd ∘ path) (Icc 0 T) t = 1 :=
    (hasDerivWithinAt_id t (Icc 0 T)).derivWithin hu
  rw [hd, and_iff_right (show (-1 : ℝ) ∈ S.inputs from (controller t ht.1).2.1.1.1)]
  rfl

end MovingOutput

/-- A noninteger first gain of order 5/2 has the two derivatives needed
at a third-order zero level. The exponent 7/10 requires a nonzero base. -/
example (p : ℝ) : ContDiff ℝ 2 (powerGain p (5 / 2)) := by
  exact contDiff_powerGain_of_lt (k := 2) (by norm_num)

example (p r : ℝ) (hr : r ≠ 0) : ContDiffAt ℝ 2 (powerGain p (7 / 10)) r :=
  contDiffAt_powerGain_of_ne hr

end
end IntegralDemo.PowerRegularity
