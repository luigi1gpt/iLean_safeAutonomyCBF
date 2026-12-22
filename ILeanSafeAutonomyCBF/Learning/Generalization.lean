module

public import ILeanSafeAutonomyCBF.Learning.StateLabels
import Mathlib.Analysis.Calculus.Deriv.Add

set_option linter.style.header false

/-!
# Generalization to unseen states and translated obstacles (§5.2.5)

The discussion of extrapolation in the book is qualitative. The covering
and symmetry hypotheses below are additional sufficient conditions.
Bounds on learned scores control predictions. Separate bounds on physical
rows can certify the first decision. Translation of a multistep label
must also account for the actual optimizer choices and held trajectories.
-/

@[expose] public noncomputable section

open Set Metric
open scoped NNReal

namespace SafeAutonomyCBF.Learning

section Cover

variable {E : Type*} [PseudoMetricSpace E] {H : E → ℝ} {L : ℝ≥0} {ρ : ℝ}

private theorem nonneg_on_ball {s x : E} (hlip : LipschitzOnWith L H (closedBall s ρ))
    (hm : L * ρ ≤ H s) (hx : x ∈ closedBall s ρ) : 0 ≤ H x := by
  have hd := mem_closedBall.mp hx
  have h := hlip.le_add_mul (mem_closedBall_self (dist_nonneg.trans hd)) hx
  rw [dist_comm] at h
  exact (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hd L.property).trans hm)).trans
    (sub_le_iff_le_add.mpr h)

/-- A finite cover by positive samples with sufficient score margin
extends acceptance to the covered region. This proves no physical label. -/
theorem score_nonneg_of_cover {samples : Finset E} {D : Set E}
    (hcover : ∀ x ∈ D, ∃ s ∈ samples, x ∈ closedBall s ρ)
    (hlip : ∀ s ∈ samples, LipschitzOnWith L H (closedBall s ρ))
    (hm : ∀ s ∈ samples, L * ρ ≤ H s) : ∀ x ∈ D, 0 ≤ H x := by
  intro x hx
  obtain ⟨s, hs, hd⟩ := hcover x hx
  exact nonneg_on_ball (hlip s hs) (hm s hs) hd

end Cover

/-- Reordering a finite hidden layer, including its outgoing weights,
leaves the entire scalar function unchanged for any activation. -/
theorem hiddenScore_permute {E ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (a : ι → E → ℝ) (w : ι → ℝ) (σ : ℝ → ℝ) (b : ℝ) :
    (fun x ↦ b + ∑ i, w (π i) * σ (a (π i) x)) =
      (fun x ↦ b + ∑ i, w i * σ (a i x)) := by
  funext x
  exact congrArg (b + ·) (Equiv.sum_comp π fun i ↦ w i * σ (a i x))

/-- Translate the whole physical trajectory and keep every input and slack. -/
def Trial.translate {E U : Type*} [Add E] (r : Trial E U) (d : E) : Trial E U :=
  ⟨fun t ↦ r.x t + d, r.z⟩

namespace Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {O O' : Online P E U J} {θ : P}

/-- A common admissible control at a center, with a separate Lipschitz
budget for each hard row, witnesses a true one-step label throughout the
ball. The free CLF slack may be chosen anew at each point. -/
theorem hasQPPath_one_of_margin {s x : E} {ρ : ℝ} {u : U}
    (hu : u ∈ O.S.inputs)
    (hm : ∀ j, ∃ K : ℝ≥0,
      LipschitzOnWith K (fun y ↦ O.value θ j (O.τ.tick 0, y) u) (closedBall s ρ) ∧
      K * ρ ≤ O.value θ j (O.τ.tick 0, s) u)
    (hx : x ∈ closedBall s ρ) : O.HasQPPath θ 1 x := by
  refine hasQPPath_one_iff.mpr (isFeasible_iff.mpr ⟨u, hu, ?_⟩)
  intro j
  obtain ⟨_, hlip, h⟩ := hm j
  exact nonneg_on_ball (H := fun y ↦ O.value θ j (O.τ.tick 0, y) u) hlip h hx

/-- Rule out false positives on a finite cover. Each ball must either
be strictly rejected or have an independent physical witness. The first
test is strict since a zero score is accepted. -/
theorem sound_one_of_cover {H : E → ℝ} {samples : Finset E} {D : Set E} {ρ : ℝ}
    (hcover : ∀ x ∈ D, ∃ s ∈ samples, x ∈ closedBall s ρ)
    (hcheck : ∀ s ∈ samples,
      (∃ L : ℝ≥0, LipschitzOnWith L H (closedBall s ρ) ∧ H s + L * ρ < 0) ∨
      ∃ u ∈ O.S.inputs, ∀ j, ∃ K : ℝ≥0,
        LipschitzOnWith K (fun y ↦ O.value θ j (O.τ.tick 0, y) u) (closedBall s ρ) ∧
        K * ρ ≤ O.value θ j (O.τ.tick 0, s) u) :
    ∀ x ∈ D, 0 ≤ H x → O.HasQPPath θ 1 x := by
  intro x hx ha
  obtain ⟨s, hs, hd⟩ := hcover x hx
  rcases hcheck s hs with ⟨L, hlip, h⟩ | ⟨u, hu, hm⟩
  · have he := mem_closedBall.mp hd
    have hle := hlip.le_add_mul hd (mem_closedBall_self (dist_nonneg.trans he))
    exact (h.not_ge (ha.trans (hle.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left he L.property) _)))).elim
  · exact hasQPPath_one_of_margin hu hm hd

/-- Sufficient physical symmetry for a fixed parameter. Equality of the
full point problems includes the CLF, effort, weight and admissible inputs.
It is stronger than agreement of hard feasibility at the first sample. -/
structure Translation (O O' : Online P E U J) (θ : P) (d : E) : Prop where
  clock : O'.τ = O.τ
  field : ∀ x u, O'.S.f (x + d) + O'.S.g (x + d) u = O.S.f x + O.S.g x u
  problem : ∀ t x, O'.problem θ (t, x + d) = O.problem θ (t, x)

namespace Translation

variable {d x : E} {r : Trial E U} {n : ℕ} {ℓ : ℤ}

/-- Translation preserves every optimal decision of a prefix and its
closed-interval solution, including the derivatives at either endpoint. -/
theorem replaysTo_iff (h : O.Translation O' θ d) :
    O'.ReplaysTo θ (x + d) (r.translate d) n ↔ O.ReplaysTo θ x r n := by
  have he (i : ℕ) :
      IsSolutionOn (O'.S.closedLoop fun _ ↦ (r.z i).1) (r.translate d).x
        (Icc (O'.τ.tick i) (O'.τ.tick (i + 1))) ↔
      IsSolutionOn (O.S.closedLoop fun _ ↦ (r.z i).1) r.x
        (Icc (O.τ.tick i) (O.τ.tick (i + 1))) := by
    simp only [IsSolutionOn, h.clock, ControlAffineSystem.closedLoop, Trial.translate, h.field,
      hasDerivWithinAt_add_const_iff]
  constructor
  · intro hp
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ (he i).mp (hp.ode i hi)⟩
    · simpa only [Trial.translate, h.clock, add_left_inj] using hp.start
    · simpa only [Trial.translate, h.clock, h.problem] using hp.optimal i hi
  · intro hp
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ (he i).mpr (hp.ode i hi)⟩
    · simp only [Trial.translate, h.clock, hp.start]
    · simpa only [Trial.translate, h.clock, h.problem] using hp.optimal i hi

/-- Both signs transfer for this same sequence of decisions. A negative
label still requires an actual failure after a valid prefix. -/
theorem qpLabel_iff (h : O.Translation O' θ d) :
    O'.QPLabel θ n (x + d) (r.translate d) ℓ ↔ O.QPLabel θ n x r ℓ := by
  unfold QPLabel
  simp only [h.replaysTo_iff, h.clock, show ∀ t, (r.translate d).x t = r.x t + d from
    fun _ ↦ rfl, h.problem]

/-- The inverse shift recovers a witness from the target problem, so
existence is preserved even when an optimizer is not unique. -/
theorem hasQPPath_iff (h : O.Translation O' θ d) :
    O'.HasQPPath θ n (x + d) ↔ O.HasQPPath θ n x := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q.translate (-d), h.qpLabel_iff.mp ?_⟩
    have he : (q.translate (-d)).translate d = q := by
      simp [Trial.translate]
    rwa [he]
  · rintro ⟨q, hq⟩
    exact ⟨q.translate d, h.qpLabel_iff.mpr hq⟩

/-- Full SP1 execution also needs the same horizon, the translated start
and the target's initial high-order tests. No intersample safety is inferred. -/
theorem solves (h : O.Translation O' θ d) (hr : O.Solves θ r)
    (hn : O'.steps = O.steps) (hx : O'.initial = O.initial + d)
    (h0 : O'.InitialOK θ) : O'.Solves θ (r.translate d) := by
  have hp : O.ReplaysTo θ O.initial r O.steps := ⟨hr.start, hr.optimal, hr.ode⟩
  have hq := h.replaysTo_iff.mpr hp
  rw [← hn, ← hx] at hq
  exact ⟨h0, hq.start, hq.optimal, hq.ode⟩

/-- Reuse a relative-position classifier on a translated domain.
The feature identity controls the score and physical symmetry controls
the true label, for the same decision depth. -/
theorem fitsStates {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {M M' : Online P (A × B) U J}
    {c a : A} {H : A × B → ℝ} {D : Set (A × B)}
    (h : M.Translation M' θ (a, 0))
    (hf : FitsStates (relativeState c) H (M.HasQPPath θ n) D) :
    FitsStates (relativeState (c + a)) H (M'.HasQPPath θ n)
      ((fun y ↦ y + (a, 0)) '' D) := by
  rintro _ ⟨y, hy, rfl⟩
  dsimp only
  rw [h.hasQPPath_iff]
  have he : y + (a, 0) = (y.1 + a, y.2) := Prod.ext rfl (add_zero _)
  rw [he, relativeState_translate]
  exact hf y hy

end Translation
end Online
end SafeAutonomyCBF.Learning
