module

public import Examples.PACBFActivation
public import ILeanSafeAutonomyCBF.Adaptive.Objective
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
import Mathlib.Tactic.NormNum

/-!
# Physical comparison horizon for the sampled PACBF example

The admissible physical policy may differ from the sampled optimizer.
The initial position is strictly interior and the constant trajectory has
finite cost on every finite prefix, including the comparison horizon 2.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.PACBF

namespace Examples.PACBFActivation

@[expose] public noncomputable section

theorem interior_start : (path 0).1 ∈ interior {x | 0 ≤ D.b x} := by
  have ho : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hs : {x : ℝ × ℝ | 0 < x.1} ⊆ {x | 0 ≤ D.b x} :=
    fun x h ↦ (show 0 < x.1 from h).le
  apply interior_maximal hs ho
  norm_num [path]

/-- Scalar physical control with a constant Lipschitz box, and one auxiliary
control coordinate. Only physical restrictions enter OriginalFeasible. -/
def physicalProblem (T : ℝ) (hT : 0 < T) : TimedProblem (ℝ × ℝ) ℝ ℝ Unit 1 where
  S := S
  A := {
    f := A.f
    g := fun _ ↦ ContinuousLinearMap.proj 0
    inputs := univ
    closed_inputs := isClosed_univ
    drift_lip := A.drift_lip
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  box := {
    coord := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    lower := fun _ _ ↦ 0
    upper := fun _ _ ↦ 1
    lower_lip := fun _ ↦ ⟨_, LipschitzWith.const _⟩
    upper_lip := fun _ ↦ ⟨_, LipschitzWith.const _⟩ }
  T := T
  T_pos := hT
  initial := path 0
  b := D.b
  hard := fun t y w ↦
    (w.1.1, w.1.2 0) ∈ PACBF.inputs S A D (value S A D) t y w.2.1

/-- Use the physical constraints directly so the empty-duration prefix
is meaningful as well. The positive-duration equivalence follows below. -/
def physical (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (x : ℝ → ℝ × ℝ) (u : ℝ → ℝ), x 0 = (path 0).1 ∧
    IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 t) ∧
    (∀ s ∈ Icc 0 t, u s ∈ Icc 0 1) ∧ (∀ s ∈ Icc 0 t, 0 ≤ D.b (x s)) ∧
    IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 t

theorem physical_iff {t : ℝ} (ht : 0 < t) :
    physical t ↔ ∃ x u, (physicalProblem t ht).OriginalFeasible x u ∧
      IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 t := by
  constructor
  · rintro ⟨_, x, u, hx, hs, hu, hb, hi⟩
    exact ⟨x, u, ⟨⟨hx, hs, fun s h ↦ ⟨hu s h, fun _ ↦ hu s h⟩⟩, hb⟩, hi⟩
  · rintro ⟨x, u, h, hi⟩
    exact ⟨ht.le, x, u, h.start, h.solution, fun s hs ↦ (h.inputs s hs).1, h.safe, hi⟩

theorem original_const {t : ℝ} (ht : 0 < t) :
    (physicalProblem t ht).OriginalFeasible (fun _ ↦ (1, 0)) (fun _ ↦ 1) ∧
      IntervalIntegrable (fun _ ↦ ‖(1 : ℝ)‖ ^ 2) volume 0 t := by
  have hu : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨⟨⟨?_, ?_, fun _ _ ↦ ⟨hu, fun _ ↦ hu⟩⟩, fun _ _ ↦ zero_le_one⟩,
    intervalIntegrable_const⟩
  · norm_num [physicalProblem, path]
  · exact IsSolutionOn.mono constant_solution (fun _ h ↦ h.1)

theorem physical_of_nonneg {t : ℝ} (ht : 0 ≤ t) : physical t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    exact ⟨le_rfl, fun _ ↦ (1, 0), fun _ ↦ 1, by norm_num [path],
      IsSolutionOn.mono constant_solution (fun _ hs ↦ hs.1),
      fun _ _ ↦ right_mem_Icc.mpr zero_le_one, fun _ _ ↦ zero_le_one, intervalIntegrable_const⟩
  · exact (physical_iff h).mpr ⟨_, _, original_const h⟩

theorem last_prefix {T : ℝ} (hT : 0 ≤ T) : LastPrefix physical T T :=
  ⟨⟨right_mem_Icc.mpr hT, physical_of_nonneg hT⟩, fun _ ht ↦ ht.1.2⟩

theorem last_two : LastPrefix physical 2 2 := last_prefix (by norm_num)

end

end Examples.PACBFActivation
