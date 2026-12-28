module

public import ILeanSafeAutonomyCBF.Dynamics.ModelMatching
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option linter.style.header false

/-!
# Restricted inputs and boundary rates in §7.1

For a differentiable scalar output at level zero, the instantaneous boundary
test is a nonnegative output rate. The algebraic sets below are defined at any
state. Transferring a witness may change the input. Using (7.1) with the same
signal requires a test on that signal, or inclusion of the command sets.
These pointwise tests give no existence or invariance assertion for solutions.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ModelMatching

variable {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Velocities attainable with inputs in the specified set. -/
def velocitySet (F : E → U → E) (z : E) (S : Set U) : Set E := F z '' S

/-- Attainable output rates, retaining the actual image even if it is open. -/
def rateSet (F : E → U → E) (b : E → ℝ) (z : E) (S : Set U) : Set ℝ :=
  rate F b z '' S

/-- Admissible inputs satisfying the first-order boundary row. -/
def boundaryInputs (F : E → U → E) (b : E → ℝ) (z : E) (S : Set U) : Set U :=
  {u ∈ S | 0 ≤ rate F b z u}

section Witness

variable {F : E → V → E} {G : E → U → E} {b : E → ℝ} {x y z : E}
  {S : Set U} {T : Set V}

/-- At a common evaluation point the same covector acts on both velocity sets. -/
theorem rateSet_subset_of_velocity_subset (h : velocitySet G z S ⊆ velocitySet F z T) :
    rateSet G b z S ⊆ rateSet F b z T := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, he⟩ := h ⟨u, hu, rfl⟩
  exact ⟨v, hv, congrArg (fderiv ℝ b z) he⟩

/-- A plant may dominate the model in just the output direction, even at
different states. Each comparison needs an attainable plant rate. -/
theorem boundary_nonempty_of_rate_dominance
    (h : ∀ r ∈ rateSet G b y S, ∃ d ∈ rateSet F b x T, r ≤ d)
    (hm : (boundaryInputs G b y S).Nonempty) : (boundaryInputs F b x T).Nonempty := by
  obtain ⟨u, hu, hr⟩ := hm
  obtain ⟨_, ⟨v, hv, rfl⟩, he⟩ := h _ ⟨u, hu, rfl⟩
  exact ⟨v, hv, hr.trans he⟩

/-- Inclusion of restricted velocities transfers existence, allowing a new input. -/
theorem boundary_nonempty_of_velocity_subset (h : velocitySet G z S ⊆ velocitySet F z T)
    (hm : (boundaryInputs G b z S).Nonempty) : (boundaryInputs F b z T).Nonempty :=
  boundary_nonempty_of_rate_dominance
    (fun r hr ↦ ⟨r, rateSet_subset_of_velocity_subset h hr, le_rfl⟩) hm

/-- When the supremum is zero, an actual zero rate is indispensable.
Nonemptiness and boundedness give the real supremum its order meaning. -/
theorem boundary_nonempty_iff_sup (ht : T.Nonempty) (hb : BddAbove (rateSet F b x T)) :
    (boundaryInputs F b x T).Nonempty ↔
      0 < sSup (rateSet F b x T) ∨ 0 ∈ rateSet F b x T := by
  constructor
  · rintro ⟨v, hv, hr⟩
    rcases hr.eq_or_lt with he | hp
    · exact Or.inr ⟨v, hv, he.symm⟩
    · exact Or.inl (hp.trans_le (le_csSup hb ⟨v, hv, rfl⟩))
  · rintro (hp | ⟨v, hv, he⟩)
    · by_contra hn
      apply hp.not_ge
      refine csSup_le (ht.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact le_of_not_gt fun hr ↦ hn ⟨u, hu, hr.le⟩
    · exact ⟨v, hv, he.ge⟩

/-- A greatest rate includes a witness, so non-strict comparison suffices. -/
theorem boundary_nonempty_iff_max {m : ℝ} (h : IsGreatest (rateSet F b x T) m) :
    (boundaryInputs F b x T).Nonempty ↔ 0 ≤ m := by
  constructor
  · rintro ⟨u, hu, hr⟩
    exact hr.trans (h.2 ⟨u, hu, rfl⟩)
  · intro hm
    obtain ⟨v, hv, rfl⟩ := h.1
    exact ⟨v, hv, hm⟩

/-- Compact admissible inputs and continuity in the input at this state
give an attained rate supremum. The field can be nonlinear. -/
theorem rateSet_isGreatest [TopologicalSpace V] (ht : T.Nonempty) (hc : IsCompact T)
    (hf : ContinuousOn (F x) T) (b : E → ℝ) :
    IsGreatest (rateSet F b x T) (sSup (rateSet F b x T)) := by
  have hr : ContinuousOn (rate F b x) T :=
    (fderiv ℝ b x).continuous.comp_continuousOn hf
  exact (hc.image_of_continuousOn hr).isGreatest_sSup (ht.image _)

/-- Only the plant needs to attain its supremum. Model feasibility is given
by a witness, and the model rates need only be bounded above. -/
theorem boundary_nonempty_of_compact [TopologicalSpace V] (ht : T.Nonempty) (hc : IsCompact T)
    (hf : ContinuousOn (F x) T) (hb : BddAbove (rateSet G b y S))
    (h : sSup (rateSet G b y S) ≤ sSup (rateSet F b x T))
    (hm : (boundaryInputs G b y S).Nonempty) : (boundaryInputs F b x T).Nonempty := by
  obtain ⟨u, hu, hr⟩ := hm
  exact (boundary_nonempty_iff_max (rateSet_isGreatest ht hc hf b)).mpr
    (hr.trans ((le_csSup hb ⟨u, hu, rfl⟩).trans h))

end Witness

section Command

variable {F G : E → U → E} {b : E → ℝ} {x y : E} {S T : Set U}

/-- Exact test for reusing every model command, including physical admissibility. -/
theorem boundaryInputs_subset_iff :
    boundaryInputs G b y S ⊆ boundaryInputs F b x T ↔
      ∀ u ∈ S, 0 ≤ rate G b y u → u ∈ T ∧ 0 ≤ rate F b x u :=
  ⟨fun h _ hu hr ↦ h ⟨hu, hr⟩, fun h u hu ↦ h u hu.1 hu.2⟩

/-- Pointwise domination is needed here only on model commands that pass. -/
theorem boundaryInputs_subset_of_rate (hadm : S ⊆ T)
    (h : ∀ u ∈ boundaryInputs G b y S, rate G b y u ≤ rate F b x u) :
    boundaryInputs G b y S ⊆ boundaryInputs F b x T :=
  fun u hu ↦ ⟨hadm hu.1, hu.2.trans (h u hu)⟩

/-- A bound on the velocity mismatch can instead be paid for by a positive
model margin at the selected command. Both rates use the same output derivative. -/
theorem mem_boundaryInputs_of_margin {z : E} {u : U} {ε : ℝ} (hu : u ∈ T)
    (he : ‖G z u - F z u‖ ≤ ε) (hm : ‖fderiv ℝ b z‖ * ε ≤ rate G b z u) :
    u ∈ boundaryInputs F b z T := by
  refine ⟨hu, (sub_le_self_iff (rate G b z u)).mp ?_⟩
  have hd := (fderiv ℝ b z).le_opNorm (G z u - F z u)
  rw [map_sub] at hd
  exact (le_abs_self _).trans (hd.trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans hm))

end Command

/-- Under (7.1), set inclusion transfers the derivative test on two given
solutions using the same command. The states need not coincide. -/
theorem IsJointRunOn.boundary_deriv [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F : E → U → E} {A : ControlAffineSystem E U} {u : ℝ → U} {x y : ℝ → E}
    {I : Set ℝ} {t : ℝ} {b : E → ℝ} (run : IsJointRunOn F A u x y I)
    (ht : t ∈ I) (hd : UniqueDiffWithinAt ℝ I t)
    (hx : DifferentiableAt ℝ b (x t)) (hy : DifferentiableAt ℝ b (y t))
    (h : boundaryInputs (field A) b (y t) A.inputs ⊆ boundaryInputs F b (x t) A.inputs)
    (hm : 0 ≤ derivWithin (b ∘ y) I t) : 0 ≤ derivWithin (b ∘ x) I t := by
  rw [(hy.hasFDerivAt.comp_hasDerivWithinAt t (run.model t ht)).derivWithin hd] at hm
  rw [(hx.hasFDerivAt.comp_hasDerivWithinAt t (run.plant t ht)).derivWithin hd]
  exact (h (show u t ∈ boundaryInputs (field A) b (y t) A.inputs from
    ⟨run.admissible t ht, hm⟩)).2

end SafeAutonomyCBF.ModelMatching
