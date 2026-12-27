module

public import ILeanSafeAutonomyCBF.EventDriven.Error
public import ILeanSafeAutonomyCBF.EventDriven.Reset
public import ILeanSafeAutonomyCBF.EventDriven.Trigger
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

set_option linter.style.header false

/-!
# From one model reset to the next boundary contact

Use the same held command on the measured plant and on the affine model.
At the left endpoint the error velocity uses the new command. At the right
endpoint it still uses that command, before any further reset.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The model box in (7.10)–(7.11) in the prescribed state coordinates. -/
def modelBox (c : ι → E →L[ℝ] ℝ) (X : Set E) (z : E) (s : ι → ℝ) : Set E :=
  {p ∈ X | ∀ i, c i z - s i ≤ c i p ∧ c i p ≤ c i z + s i}

/-- Displacement monitoring accounts for the box faces. Membership of the
model state in the ambient domain is a separate requirement. -/
theorem mem_modelBox_iff {c : ι → E →L[ℝ] ℝ} {X : Set E} {p z : E} {s : ι → ℝ} :
    p ∈ modelBox c X z s ↔ p ∈ X ∧ ∀ i, |c i (p - z)| ≤ s i := by
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [map_sub, abs_sub_le_iff, and_comm, sub_le_comm, sub_le_iff_le_add', sub_le_iff_le_add']

/-- A monitor built from actual states and velocities on a single hold.
The start time fixes the center of the model box. -/
def observe (c : ι → E →L[ℝ] ℝ) (F : E → U → E) (A : ControlAffineSystem E U)
    (x y : ℝ → E) (u : U) (a : ℝ) (w v s : ι → ℝ) : Monitor ι where
  e t i := c i (stateError x y t)
  de t i := c i (errorRate F A (x t) (y t) u)
  shift t i := c i (y t - y a)
  w := w
  v := v
  s := s

variable {c : ι → E →L[ℝ] ℝ} {F : E → U → E} {A B : ControlAffineSystem E U}
  {x y : ℝ → E} {u : U} {a b t : ℝ} {w v s : ι → ℝ} {T : Set ℝ}

/-- The ODE supplies continuous states. Continuity of the plant velocity
along the hold still needs justification for a general unknown field. -/
theorem regular_observe (run : IsJointRunOn F A (fun _ ↦ u) x y T)
    (hv : ContinuousOn (fun t ↦ F (x t) u) T) :
    (observe c F A x y u a w v s).Regular T := by
  have hx : ContinuousOn x T := fun t ht ↦ (run.plant t ht).continuousWithinAt
  have hy : ContinuousOn y T := fun t ht ↦ (run.model t ht).continuousWithinAt
  have hm : ContinuousOn (fun t ↦ field A (y t) u) T :=
    (A.drift_lip.continuous.comp_continuousOn hy).add
      ((A.gain_lip.continuous.comp_continuousOn hy).clm_apply continuousOn_const)
  exact ⟨fun i ↦ (c i).continuous.comp_continuousOn (hx.sub hy),
    fun i ↦ (c i).continuous.comp_continuousOn (hv.sub hm),
    fun i ↦ (c i).continuous.comp_continuousOn (hy.sub continuousOn_const)⟩

/-- A synchronized state and positive radii reduce the initial test exactly
to the velocity error under the new command. -/
theorem inside_reset_iff {z δ : E} (hr : IsModelReset A B (x a) z (y a) δ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < s i) :
    (observe c F B x y u a w v s).Inside a ↔
      ∀ i, |c i (errorRate F B (x a) (y a) u)| < v i := by
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨?_, h, ?_⟩⟩
  · intro i
    change |c i (x a - y a)| < w i
    rw [hr.zero_error, map_zero, abs_zero]
    exact hw i
  · intro i
    change |c i (y a - y a)| < s i
    rw [sub_self, map_zero, abs_zero]
    exact hs i

/-- The closed bounds are precisely (7.9) and model-box membership along
an actual joint segment. The derivative is taken within that segment. -/
theorem within_observe_iff {X : Set E} (run : IsJointRunOn F A (fun _ ↦ u) x y T)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) (hy : y t ∈ X) :
    (observe c F A x y u a w v s).Within t ↔
      (∀ i, |c i (stateError x y t)| ≤ w i) ∧
      (∀ i, |c i (derivWithin (stateError x y) T t)| ≤ v i) ∧ y t ∈ modelBox c X (y a) s := by
  rw [derivWithin_stateError run hT ht, mem_modelBox_iff, and_iff_right hy]
  rfl

/-- One full segment of Algorithm 1 with a checked post-reset velocity
margin. No claim of QP feasibility, safety or a uniform dwell time is made. -/
theorem bounds_after_reset {X : Set E} {z δ : E} {old : U}
    (hr : IsModelReset A B (x a) z (y a) δ) (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < s i)
    (budget : ∀ i, |c i (F (x a) old - field A z old - δ)| +
      |c i (resetMismatch F A B (x a) z old u)| < v i)
    (run : IsJointRunOn F B (fun _ ↦ u) x y (Icc a b))
    (hv : ContinuousOn (fun q ↦ F (x q) u) (Icc a b)) (hy : MapsTo y (Icc a b) X)
    (first : FirstAfter (observe c F B x y u a w v s).Hit a b) (ht : t ∈ Icc a b) :
    (∀ i, |c i (stateError x y t)| ≤ w i) ∧
      (∀ i, |c i (derivWithin (stateError x y) (Icc a b) t)| ≤ v i) ∧
      y t ∈ modelBox c X (y a) s := by
  have hi : (observe c F B x y u a w v s).Inside a :=
    (inside_reset_iff hr hw hs).mpr (hr.strict_of_budget F c v old u budget)
  have h := (Monitor.bounds_until_first (regular_observe run hv) hi first).2 t ht
  exact (within_observe_iff run (uniqueDiffOn_Icc first.1) ht (hy ht)).mp h

end SafeAutonomyCBF.EventDriven
