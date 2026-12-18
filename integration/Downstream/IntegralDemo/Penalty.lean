module

import IntegralDemo.Model

/-! # Section 4.1 applied to the original plant x' = u, 0 ≤ u ≤ 1

All library declarations come through the public entry imported by Model.
The two existence proofs use different witnesses for their hypotheses.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.Penalty

private theorem degree : plant.HasRelativeDegreeOn id univ 1 := by
  refine ⟨univ_nonempty, by decide, ?_, fun _ hi ↦ by omega, ?_⟩
  · intro i hi x _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_id
  · intro x _ he
    have h := DFunLike.congr_fun he 1
    change plant.lieG id x 1 = 0 at h
    simp [lieG, plant, fderiv_id] at h

private theorem drift (x : ℝ) : plant.iteratedLieF id 1 x = 0 := by
  change plant.lieF id x = _
  simp [lieF, plant]

private theorem load (x u : ℝ) : -plant.lieG (plant.iteratedLieF id (1 - 1)) x u = -u := by
  change -plant.lieG id x u = _
  simp [lieG, plant, fderiv_id]

private theorem comparison :
    BddAbove (plant.penaltyLoads id 1 univ) ∧ BddBelow (plant.penaltyDrifts id 1 univ) ∧
      plant.penaltyUmax id 1 univ ≤ plant.penaltyFmin id 1 univ := by
  have hu : BddAbove (plant.penaltyLoads id 1 univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, u, hu, rfl⟩
    rw [load]
    exact neg_nonpos.mpr hu.1
  have hf : BddBelow (plant.penaltyDrifts id 1 univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact (drift x).ge
  refine ⟨hu, hf, (penaltyUmax_le_Fmin_iff (S := plant) univ_nonempty
    ⟨0, le_rfl, zero_le_one⟩ hu hf).mpr ?_⟩
  intro x _ u hi y _
  rw [load, drift]
  exact neg_nonpos.mpr hi.1

theorem via_extrema {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ → ℝ, (∀ i < 1, p i ∈ Ico 0 ε) ∧ plant.PenaltyCompatibleOn id gains 1 univ p :=
  exists_nonneg_penalty_of_extrema degree ⟨0, le_rfl, zero_le_one⟩
    comparison.1 comparison.2.1 comparison.2.2 gains hε

theorem via_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ → ℝ, (∀ i < 1, p i ∈ Ico 0 ε) ∧ plant.PenaltyCompatibleOn id gains 1 univ p :=
  exists_nonneg_penalty_of_zero_input degree ⟨le_rfl, zero_le_one⟩
    (fun x _ ↦ (drift x).ge) gains hε

/-- The one-row maximal slack test is reusable independently of the proof above. -/
theorem margin (t x : ℝ) (p : ℕ → ℝ) :
    (plant.hocbfInputs (id ∘ Prod.snd) (penaltyGain p gains) 1 (t, x)).Nonempty ↔
      0 ≤ (plant.hocbfRow (id ∘ Prod.snd) (penaltyGain p gains) 1 (t, x)).margin plant.inputs :=
  hocbfInputs_nonempty_iff_margin isCompact_Icc ⟨0, le_rfl, zero_le_one⟩

end IntegralDemo.Penalty
