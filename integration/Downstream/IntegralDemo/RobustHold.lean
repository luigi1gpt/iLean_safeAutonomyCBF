module

import ILeanSafeAutonomyCBF

/-! # The first robust hold of a scalar integrator

The plant and the model start at zero and use the unit command. The
robust inequality is tight because the uncertainty box includes a rate
error of −1. Only the model displacement triggers the first event.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.RobustHold

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def C : Cell ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := 0
  w _ := 1
  v _ := 1
  s _ := 1
  b := id

def R : Envelope Unit := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩

def M := observe C.c (field S) S id id 1 0 C.w C.v C.s

theorem matched : MatchesOutput (field S) S C.b univ univ 1 := by
  have hd : S.HasRelativeDegreeOn id univ 1 := by
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro z _ he
    rw [lieG, fderiv_id] at he
    exact one_ne_zero (DFunLike.congr_fun he 1)
  exact ⟨hasInputDegreeOn_field_iff.mpr hd, hd⟩

theorem run : IsJointRunOn (field S) S (fun _ ↦ 1) id id (Icc 0 1) := by
  refine ⟨fun _ _ ↦ by change (1 : ℝ) ∈ Icc (-2) 2; norm_num, ?_, ?_⟩ <;>
    intro t _ <;> change HasDerivWithinAt id ((0 : ℝ) + 1) _ t <;>
    rw [zero_add] <;> exact (hasDerivAt_id t).hasDerivWithinAt

theorem inside {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : M.Inside t := by
  simpa [Monitor.Inside, M, observe, C, stateError, errorRate, abs_of_nonneg ht.1] using ht.2

theorem first : FirstAfter M.Hit 0 1 := by
  refine ⟨zero_lt_one, Or.inr (Or.inr ⟨(), ?_⟩), ?_⟩
  · change |(1 : ℝ) - 0| = 1
    norm_num
  · exact fun _ ht ↦ (inside ⟨ht.1.le, ht.2⟩).not_hit

/-- Every bound is attained at the same triple (model, error, error rate). -/
theorem extrema : Exact C S id (fun _ ↦ 1) R := by
  let p : ℝ × ℝ × ℝ := (0, 0, -1)
  have hp : p ∈ C.points := by
    norm_num [Cell.points, C, p, modelBox]
  have hf (q : ℝ × ℝ × ℝ) : C.drift S q = 0 :=
    map_zero (fderiv ℝ id (q.1 + q.2.1))
  have hn (q : ℝ × ℝ × ℝ) : C.noise q = q.2.2 := by
    simp [Cell.noise, C, fderiv_id]
  have hg (q : ℝ × ℝ × ℝ) : C.col S 1 q = 1 := by
    simp [Cell.col, C, S, fderiv_id]
  refine ⟨⟨⟨p, hp, hf p⟩, ?_⟩, ⟨⟨p, hp, ?_⟩, ?_⟩, ⟨⟨p, hp, hn p⟩, ?_⟩,
    fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩, fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · exact zero_add _
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.1
  · rintro _ ⟨q, hq, rfl⟩
    rw [hn]
    exact (abs_le.mp (hq.2.2.2 ())).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).le

theorem unit_command : command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
  simp [command]

theorem tight : R.row (fun _ ↦ 1) = 0 := by
  norm_num [R, Envelope.row, Robust.robustRow, Robust.signedTerm]

/-- Apply the one-hold theorem on the closed interval, including the event. -/
theorem confirmed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ t ∧ 0 ≤ 1 + t := by
  have h := theorem71_on_hold (x := id) (y := id) (a := 0) (b := 1)
    extrema tight.ge rfl rfl matched (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    le_rfl (by rw [unit_command]; exact run)
    (by simp only [field, S, unit_command]; exact continuousOn_const)
    (by rw [unit_command]; exact inside ⟨le_rfl, zero_lt_one⟩)
    (by rw [unit_command]; exact first) t ht
  simpa [C, rate, field, S, unit_command] using h

/-- The model degree is certified just at zero. The plant stays in [0,1]
and the model stays in C.X, but every later model state lies outside the
degree certificate's domain. The old force still certifies the endpoint. -/
theorem distinct_domains :
    (∀ t ∈ Ioc (0 : ℝ) 1, id t ∉ ({0} : Set ℝ)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ C.b (id t) ∧
      0 ≤ rate (field S) C.b (id t) 1 + C.b (id t) := by
  have degrees : MatchesOutput (field S) S C.b (Icc 0 1) {0} 1 :=
    ⟨hasInputDegreeOn_field_iff.mpr
      (matched.2.mono (subset_univ _) (nonempty_Icc.mpr zero_le_one)),
      matched.2.mono (subset_univ _) (singleton_nonempty _)⟩
  refine ⟨fun _ ht h ↦ ht.1.ne' (mem_singleton_iff.mp h), ?_⟩
  have h := theorem71_on_hold (x := id) (y := id) (a := 0) (b := 1)
    extrema tight.ge rfl rfl degrees (fun _ ht ↦ ht) (fun _ _ ↦ mem_univ _)
    le_rfl (by rw [unit_command]; exact run)
    (by simp only [field, S, unit_command]; exact continuousOn_const)
    (by rw [unit_command]; exact inside ⟨le_rfl, zero_lt_one⟩)
    (by rw [unit_command]; exact first)
  rw [unit_command] at h
  exact h

end

end IntegralDemo.RobustHold
