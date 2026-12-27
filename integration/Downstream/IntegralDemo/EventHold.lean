module

import ILeanSafeAutonomyCBF

/-! # Testing two choices at a reset through the public entry point

The plant is x' = u. Before the update the model is y' = 1 + 2u and
both use u = 0. The model reaches 1 at t = 0, from a common zero at t = -1.
Synchronization and drift correction give y' = 2u. The next command
either leads to a first contact at t = 1 or to an indefinite hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.EventHold

noncomputable section

def plant (_ u : ℝ) : ℝ := u

def old : ControlAffineSystem ℝ ℝ where
  f _ := 1
  g _ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def updated := shiftDrift old 0 1 (-1)

def coord (_ : Unit) : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

theorem before :
    IsJointRunOn plant old (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ t + 1) (Icc (-1) 0) ∧
    errorRate plant old 0 1 0 = -1 := by
  refine ⟨⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
  · intro t _
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt (fun t : ℝ ↦ t + 1) (1 + 2 * 0) _ t
    rw [mul_zero, add_zero]
    exact ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt
  · norm_num [errorRate, plant, field, old]

theorem reset : IsModelReset old updated 0 1 0 (-1) := shiftDrift_reset old 0 1 (-1)

def x (u t : ℝ) := u * t
def y (u t : ℝ) := (2 * u) * t

def trace (u : ℝ) :=
  observe coord plant updated (x u) (y u) u 0 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 3)

theorem segment {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (T : Set ℝ) :
    IsJointRunOn plant updated (fun _ ↦ u) (x u) (y u) T := by
  refine ⟨fun _ _ ↦ hu, ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt (fun s ↦ u * s) u T t
    simpa using ((hasDerivAt_id' t).const_mul u).hasDerivWithinAt (s := T)
  · intro t _
    change HasDerivWithinAt (fun s ↦ (2 * u) * s) (1 + (1 + -1 - 1) + 2 * u) T t
    simpa using ((hasDerivAt_id' t).const_mul (2 * u)).hasDerivWithinAt (s := T)

private theorem sync (u : ℝ) : IsModelReset old updated (x u 0) 1 (y u 0) (-1) := by
  simpa [x, y] using reset

private theorem margins {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (trace u).Inside 0 := by
  unfold trace
  apply (inside_reset_iff (sync u) (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)).mpr
  intro i
  change |u - (1 + (1 + -1 - 1) + 2 * u)| < 2
  rw [abs_lt]
  constructor <;> linarith [hu.1, hu.2]

theorem first : FirstAfter (trace 1).Hit 0 1 := by
  refine ⟨zero_lt_one, .inl ⟨(), ?_⟩, ?_⟩
  · change |1 * (1 : ℝ) - 2 * 1 * 1| = 1
    norm_num
  · intro t ht
    apply Monitor.Inside.not_hit
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change |1 * t - 2 * 1 * t| < 1
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · exact (margins (right_mem_Icc.mpr zero_le_one)).2.1
    · intro i
      change |2 * 1 * t - 2 * 1 * 0| < 3
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]

/-- In particular the closed terminal bound is for the actual derivative. -/
theorem confirmed {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |x 1 t - y 1 t| ≤ 1 ∧
    |derivWithin (stateError (x 1) (y 1)) (Icc 0 1) t| ≤ 2 ∧
    y 1 t ∈ modelBox coord univ (y 1 0) (fun _ ↦ 3) := by
  have h := bounds_after_reset (old := 0) (sync 1) (fun _ ↦ zero_lt_one)
    (fun _ ↦ by norm_num : ∀ _ : Unit, (0 : ℝ) < 3)
    (c := coord) (v := fun _ ↦ 2)
    (by intro i; norm_num [plant, field, coord, old, updated, shiftDrift, resetMismatch])
    (segment (right_mem_Icc.mpr zero_le_one) (Icc 0 1))
    continuousOn_const (fun _ _ ↦ mem_univ _) first ht
  exact ⟨h.1 (), h.2.1 (), h.2.2⟩

/-- Under the zero command there is no positive-time contact at all. -/
theorem permanent :
    (¬ ∃ t, FirstAfter (trace 0).Hit 0 t) ∧ ∀ t ≥ 0, (trace 0).Inside t := by
  have hr : (trace 0).Regular (Ici 0) :=
    regular_observe (segment (left_mem_Icc.mpr zero_le_one) _) continuousOn_const
  have hn : ¬ ∃ t, FirstAfter (trace 0).Hit 0 t := by
    rintro ⟨t, _, hh, _⟩
    have he : (trace 0).Inside t := by
      norm_num [Monitor.Inside, trace, observe, coord, stateError, x, y, errorRate, plant,
        field, updated, shiftDrift, old]
    exact he.not_hit hh
  exact ⟨hn, (Monitor.first_or_forever hr (margins (left_mem_Icc.mpr zero_le_one))).resolve_left
    (fun h ↦ hn h.exists)⟩

end

end IntegralDemo.EventHold
