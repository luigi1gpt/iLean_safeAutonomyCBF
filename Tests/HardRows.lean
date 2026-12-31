module

import ILeanSafeAutonomyCBF.OptimalControl.HardSafety
import ILeanSafeAutonomyCBF.OptimalControl.HardFeasibility
import all Tests.Counterexamples.HardSafety
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Printed rows, exact margins, and preservation of the feasible interval -/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP Counterexamples.HardSafety

namespace HardRowTests

noncomputable section

abbrev R : HardSpec Unit Unit := HardSpec.unitLinear

theorem gain (j : HardRow Unit Unit) (i : ℕ) : ClassKOn (R.α j i) (Ici 0) :=
  R.weighted_classK ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, fun _ _ _ _ h ↦ h, rfl⟩

theorem first (j : HardRow Unit Unit) : 0 < R.order j ∧ R.order j = 1 :=
  ⟨R.order_pos j, HardSpec.unitLinear_order j⟩

theorem slopes (j : HardRow Unit Unit) (t x : ℝ) : P.hardSlope R j t x ≠ 0 := by
  apply P.hardSlope_ne_zero R j t (mem_univ x) _ (expansion j t x)
  rw [R, HardSpec.unitLinear_order]
  exact degree j

theorem spatial (j : HardRow Unit Unit) : Differentiable ℝ (P.hardBarrier j) :=
  P.hardBarrier_differentiable j

theorem initial : ∀ j, 0 ≤ P.hardBarrier j P.initial :=
  (P.hardBarrier_iff _).mpr ⟨fun _ ↦ by norm_num [P],
    InputBox.mem_scalar.mpr (by norm_num [P])⟩

theorem chain (p : Plan ℝ ℝ) : P.HardChainOn R p :=
  P.unitLinear_chain p ((P.hardBarrier_iff _).mp initial).1 ((P.hardBarrier_iff _).mp initial).2

theorem vacuous (p : Plan ℝ ℝ) (w : ℝ → ℝ) : P.LowerProjections R p w := by
  intro j i hi
  rw [R, HardSpec.unitLinear_order] at hi
  omega

def calm : P.Tracking := { D with w := 0 }

theorem nominal_execution : calm.Execution nominal := by
  refine ⟨rfl, reference_feasible.start, ?_⟩
  intro t ht
  simpa only [Tracking.field, calm, Pi.zero_apply, add_zero] using reference_feasible.solution t ht

theorem nominal_safety : calm.Physical nominal := by
  refine nominal_execution.physical_of_printed (chain _) (fun _ _ ↦ mem_univ _)
    (fun _ _ ↦ rfl) (fun t _ j ↦ expansion j t _) ?_
  intro t ht
  apply (P.mem_hardInputs_zero_iff R _ _ _ (fun j ↦ expansion j t _)).mp
  rw [R, inputs_iff]
  change t ∈ Icc (0 : ℝ) 1 at ht
  simp only [nominal]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith [ht.1, ht.2]

theorem scalar_app (M t : ℝ) (hM : M ≤ 1) :
    (P.hardInputs R M t 1).Nonempty := by
  have he := scalar_hardInputs_iff R P (l := -1) (h := 1)
    (Set.ext fun _ ↦ InputBox.mem_scalar) M t 1
  apply he.mpr
  have h (i : HardRow Unit Unit) : ‖P.hardGradient R i t 1‖ * M ≤ P.hardValue R i t 1 0 := by
    rw [(computed ..).1, (computed i t 1 0).2, one_mul]
    rcases i with _ | _ | _ <;> simp only [Counterexamples.HardSafety.residual] <;> linarith
  dsimp only
  refine ⟨by norm_num, fun i _ ↦ h i, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i j hi hj ↦ ?_⟩
  · linarith [h i]
  · linarith [h i]
  · linarith only [mul_le_mul_of_nonneg_left (h j) hi.le, mul_le_mul_of_nonpos_left (h i) hj.le]

theorem affine_at_one (j : HardRow Unit Unit) (x : ℝ) :
    P.hardValue R j 0 x 1 = P.hardSlope R j 0 x 1 + P.hardValue R j 0 x 0 :=
  P.hardValue_affine _ _ _ _ _

theorem monotone (M t x : ℝ) (hM : M ≤ 1) :
    P.hardInputs R 1 t x ⊆ P.hardInputs R M t x := P.hardInputs_antitone R t x hM

theorem symmetric (L : ℝ →L[ℝ] ℝ) :
    (∀ z : ℝ, ‖z‖ ≤ 1 → 0 ≤ L z) ↔ L = 0 := lower_projection_iff_zero one_pos

theorem all_noise (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : ‖z‖ ≤ 1) :
    ∀ j, 0 ≤ P.hardValue R j t (repaired.x t) (repaired.u t) +
      P.hardGradient R j t (repaired.x t) z :=
  ((P.mem_hardInputs_iff_forall R zero_le_one t _ _).mp (repaired_robust t ht)).2 z hz

/-- The comparison uses the three residuals before using admissibility of u.
Along every supplied solution this proves continued joint feasibility. -/
theorem persistent {A : P.Tracking} {p : Plan ℝ ℝ} (hp : A.Execution p)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖A.w t‖ ≤ 1)
    (hu : ∀ t ∈ Icc P.t₀ p.T, p.u t = 1 - p.x t) :
    A.Physical p ∧ ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.hardInputs R 1 t (p.x t) := by
  have hr (t : ℝ) (ht : t ∈ Icc P.t₀ p.T) (j : HardRow Unit Unit) :
      0 ≤ P.hardValue R j t (p.x t) (p.u t) + P.hardGradient R j t (p.x t) (A.w t) := by
    refine (ControlAffineSystem.margin_iff_forall_add_nonneg zero_le_one).mp ?_ _ (hw t ht)
    rw [R, (computed ..).1, (computed j t (p.x t) 0).2, hu t ht]
    rcases j with _ | _ | _ <;> simp only [Counterexamples.HardSafety.residual] <;> linarith
  have bounds := hp.bounds_of_projected (chain p) (vacuous p A.w) hr
  have accepted (t : ℝ) (ht : t ∈ Icc P.t₀ p.T) : p.u t ∈ P.hardInputs R 1 t (p.x t) :=
    (feedback_iff _ _ _ ⟨(bounds t ht).1 (), (InputBox.mem_scalar.mp (bounds t ht).2).2⟩).mpr
      (hu t ht)
  exact ⟨hp.physical_of_projected (chain p) (fun _ _ ↦ mem_univ _)
    (fun t ht ↦ (accepted t ht).1) (vacuous p A.w) hr, accepted⟩

theorem robust (A : P.Tracking) (p : Plan ℝ ℝ) (hp : A.Execution p)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖A.w t‖ ≤ 1)
    (hu : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.hardInputs R 1 t (p.x t)) :
    A.Physical p :=
  hp.physical_of_hardInputs (M := fun _ ↦ 1) (chain _) (fun _ _ ↦ mem_univ _) (vacuous p A.w) hw hu

theorem repaired_safe : D.Physical repaired :=
  repaired_execution.physical_of_unitLinear (M := fun _ ↦ 1)
    (fun _ ↦ by norm_num [P]) (InputBox.mem_scalar.mpr (by norm_num [P]))
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ by norm_num [D]) repaired_robust

end

end HardRowTests
