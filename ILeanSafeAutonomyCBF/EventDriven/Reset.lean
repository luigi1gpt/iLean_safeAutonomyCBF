module

public import ILeanSafeAutonomyCBF.Dynamics.InputDegree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# State synchronization and drift update at an event

At one event the physical state is `x`, the old model state is `y` and the
new one is `z`. The input may switch from `u` to `v` *after* the drift is
updated. Velocity differences always refer to their respective segments.
No derivative across a jump of the model state is used.
-/

@[expose] public noncomputable section

open SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Equations (7.19) and (7.20) at one event with correction `δ`.
Only the drift value at the new state is prescribed. -/
structure IsModelReset (A B : ControlAffineSystem E U) (x y z δ : E) : Prop where
  state : z = x
  drift : B.f z = A.f y + δ

/-- A realization by a constant translation of the old drift, retaining the gain
function and the input set. The gain *values* at `x` and `y` may still differ. -/
def shiftDrift (A : ControlAffineSystem E U) (x y δ : E) : ControlAffineSystem E U :=
  { A with
    f := fun p ↦ A.f p + (A.f y + δ - A.f x)
    drift_lip := A.drift_lip.add (LipschitzWith.const _).locallyLipschitz }

/-- The pointwise prescription always has a locally Lipschitz realization. -/
theorem shiftDrift_reset (A : ControlAffineSystem E U) (x y δ : E) :
    IsModelReset A (shiftDrift A x y δ) x y x δ :=
  ⟨rfl, by change A.f x + (A.f y + δ - A.f x) = _; abel⟩

/-- Literal sum in (7.20), with the current sample at index `k`.
Index zero must be supplied explicitly, including when it represents a zero
padding for a sequence of events that begins at index one. -/
def driftSum (d : ℕ → E) (k : ℕ) : E := ∑ i ∈ Finset.range (k + 1), d i

/-- Change in plant velocity minus the change in the input contribution of
the model. Both the new command and a changed gain value matter. -/
def resetMismatch (F : E → U → E) (A B : ControlAffineSystem E U) (x y : E) (u v : U) : E :=
  (F x v - F x u) - (B.g x v - A.g y u)

namespace IsModelReset

variable {A B : ControlAffineSystem E U} {x y z δ : E}

/-- Synchronization sets the state error to zero. -/
theorem zero_error (h : IsModelReset A B x y z δ) : x - z = 0 := by
  rw [h.state, sub_self]

/-- The new velocity error consists of the uncorrected part of the previous
error plus the mismatch due to switching and the change of gain value. -/
theorem residual (h : IsModelReset A B x y z δ) (F : E → U → E) (u v : U) :
    F x v - field B z v =
      (F x u - field A y u - δ) + resetMismatch F A B x y u v := by
  rw [field, h.drift, h.state, field, resetMismatch]
  abel

/-- If the final sample is the old velocity error, adding the whole sum to
the previous drift leaves a signed contribution from all earlier samples. -/
theorem residual_sum {d : ℕ → E} {k : ℕ} (h : IsModelReset A B x y z (driftSum d k))
    (F : E → U → E) (u v : U) (hd : d k = F x u - field A y u) :
    F x v - field B z v = resetMismatch F A B x y u v - ∑ i ∈ Finset.range k, d i := by
  rw [h.residual F u v, driftSum, Finset.sum_range_succ, hd]
  abel

/-- Exact open intervals for the correction, tested against the input
actually selected for the next segment. -/
theorem strict_iff (h : IsModelReset A B x y z δ) (F : E → U → E)
    (c : ι → E →L[ℝ] ℝ) (ν : ι → ℝ) (u v : U) :
    (∀ i, |c i (F x v - field B z v)| < ν i) ↔
      ∀ i, c i δ ∈ Set.Ioo
        (c i (F x u - field A y u + resetMismatch F A B x y u v) - ν i)
        (c i (F x u - field A y u + resetMismatch F A B x y u v) + ν i) := by
  refine forall_congr' fun i ↦ ?_
  rw [h.residual F u v, sub_add_eq_add_sub, map_sub, Set.mem_Ioo, abs_sub_lt_iff]
  exact and_congr sub_lt_comm (sub_lt_iff_lt_add'.trans (by rw [add_comm]))

/-- A sufficient margin for a given new command. This test does not rely
on cancellation between the two terms in the residual. -/
theorem strict_of_budget (h : IsModelReset A B x y z δ) (F : E → U → E)
    (c : ι → E →L[ℝ] ℝ) (ν : ι → ℝ) (u v : U)
    (hb : ∀ i, |c i (F x u - field A y u - δ)| + |c i (resetMismatch F A B x y u v)| < ν i) :
    ∀ i, |c i (F x v - field B z v)| < ν i := by
  intro i
  rw [h.residual F u v, map_add]
  exact lt_of_le_of_lt (abs_add_le _ _) (hb i)

/-- A uniform mismatch bound allows a check before the new command is chosen
in Algorithm 1. This does not establish existence of an admissible command. -/
theorem strict_for_inputs (h : IsModelReset A B x y z δ) (F : E → U → E)
    (c : ι → E →L[ℝ] ℝ) (ν r : ι → ℝ) (u : U)
    (hr : ∀ v ∈ B.inputs, ∀ i, |c i (resetMismatch F A B x y u v)| ≤ r i)
    (hb : ∀ i, |c i (F x u - field A y u - δ)| + r i < ν i) :
    ∀ v ∈ B.inputs, ∀ i, |c i (F x v - field B z v)| < ν i := by
  intro v hv
  apply h.strict_of_budget F c ν u v
  intro i
  exact lt_of_le_of_lt (add_le_add le_rfl (hr v hv i)) (hb i)

end IsModelReset

end SafeAutonomyCBF.EventDriven
