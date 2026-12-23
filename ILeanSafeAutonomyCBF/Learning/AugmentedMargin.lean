module

public import ILeanSafeAutonomyCBF.Learning.AugmentedQP
public import ILeanSafeAutonomyCBF.Learning.Generalization
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.OrderClosed

set_option linter.style.header false

/-!
# Generalizing feasibility of the augmented point problem (5.22)

A center needs a single actuator command with enough margin in both
physical and learned rows. A second route uses compact actuators and
continuity to transfer feasible labels to limits. The model and time
are held fixed. Neither argument certifies a subsequent decision.
-/

@[expose] public noncomputable section

open Set Metric
open scoped NNReal

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {O : Online P E U J} {θ : P} {C : StateClassifier E J} {t : ℝ}

/-- The two lower bounds may have different Lipschitz constants at every center. -/
def AugmentedMargin (O : Online P E U J) (θ : P) (C : StateClassifier E J)
    (t : ℝ) (s : E) (ρ : ℝ) (u : U) : Prop :=
  u ∈ O.S.inputs ∧
  (∀ j, ∃ L : ℝ≥0,
    LipschitzOnWith L (fun x ↦ O.value θ j (t, x) u) (closedBall s ρ) ∧
      L * ρ ≤ O.value θ j (t, s) u) ∧
  (∀ j, ∃ L : ℝ≥0,
    LipschitzOnWith L (fun x ↦ O.S.autonomousValue (C.H j) (C.gain j) (C.order j) x u)
      (closedBall s ρ) ∧ L * ρ ≤ O.S.autonomousValue (C.H j) (C.gain j) (C.order j) s u)

omit [NormedSpace ℝ E] in
private theorem protected_row {f : E → ℝ} {s x : E} {ρ : ℝ}
    (h : ∃ L : ℝ≥0, LipschitzOnWith L f (closedBall s ρ) ∧ L * ρ ≤ f s)
    (hx : x ∈ closedBall s ρ) : 0 ≤ f x := by
  obtain ⟨L, hL, hm⟩ := h
  exact score_nonneg_of_cover (samples := {s}) (D := closedBall s ρ) (H := f) (L := L)
    (ρ := ρ) (fun y hy ↦ ⟨s, Finset.mem_singleton_self _, hy⟩)
    (by simpa) (by simpa) x hx

/-- The center input works throughout the ball, with CLF slack reselected at x. -/
theorem AugmentedMargin.feasible {s x : E} {ρ : ℝ} {u : U}
    (h : O.AugmentedMargin θ C t s ρ u) (hx : x ∈ closedBall s ρ) :
    (O.augmented θ C (t, x)).IsFeasible := by
  refine augmented_isFeasible_iff.mpr ⟨u, ⟨h.1, fun j ↦ ⟨h.1, ?_⟩⟩, fun j ↦ ?_⟩
  · exact protected_row (f := fun y ↦ O.S.autonomousValue (C.H j) (C.gain j)
      (C.order j) y u) (h.2.2 j) hx
  · exact protected_row (f := fun y ↦ O.value θ j (t, y) u) (h.2.1 j) hx

/-- Every center can have its own radius and witness. No claim on uncovered points. -/
theorem augmented_of_cover {I : Type*} {centers : Finset I} {s : I → E} {ρ : I → ℝ}
    {D : Set E} (hcover : ∀ x ∈ D, ∃ i ∈ centers, x ∈ closedBall (s i) (ρ i))
    (hcheck : ∀ i ∈ centers, ∃ u, O.AugmentedMargin θ C t (s i) (ρ i) u) :
    ∀ x ∈ D, (O.augmented θ C (t, x)).IsFeasible := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := hcover x hx
  obtain ⟨_, hm⟩ := hcheck i hi
  exact hm.feasible hxi

/-- Eliminate the unbounded slack first. Projecting the closed set of common
hard-row witnesses is then legitimate because the input space is compact. -/
theorem isClosed_augmented_feasible (hu : IsCompact O.S.inputs)
    (hp : ∀ j, Continuous (fun p : E × U ↦ O.value θ j (t, p.1) p.2))
    (hl : ∀ j, Continuous (fun p : E × U ↦
      O.S.autonomousValue (C.H j) (C.gain j) (C.order j) p.1 p.2)) :
    IsClosed {x | (O.augmented θ C (t, x)).IsFeasible} := by
  let : CompactSpace O.S.inputs := isCompact_iff_compactSpace.mp hu
  let A : Set (E × O.S.inputs) := {p | ∀ j, 0 ≤ O.value θ j (t, p.1) p.2 ∧
    0 ≤ O.S.autonomousValue (C.H j) (C.gain j) (C.order j) p.1 p.2}
  have hc : Continuous (fun p : E × O.S.inputs ↦ (p.1, (p.2 : U))) :=
    continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have ha : IsClosed A := by
    unfold A
    rw [ofPred_forall]
    exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const ((hp j).comp hc)).inter
        (isClosed_le continuous_const ((hl j).comp hc))
  have he : {x | (O.augmented θ C (t, x)).IsFeasible} = Prod.fst '' A := by
    ext x
    rw [mem_ofPred, augmented_isFeasible_iff]
    constructor
    · rintro ⟨u, ⟨hu', hL⟩, hP⟩
      exact ⟨(x, ⟨u, hu'⟩), fun j ↦ ⟨hP j, (hL j).2⟩, rfl⟩
    · rintro ⟨⟨_, u⟩, hf, rfl⟩
      exact ⟨u, ⟨u.property, fun j ↦ ⟨u.property, (hf j).2⟩⟩, fun j ↦ (hf j).1⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace A ha

/-- Positive decisions of this model extend to the closure of their states.
The hypothesis on the samples can come from several batches with the same model. -/
theorem augmented_of_dense {A D : Set E} (hu : IsCompact O.S.inputs)
    (hp : ∀ j, Continuous (fun p : E × U ↦ O.value θ j (t, p.1) p.2))
    (hl : ∀ j, Continuous (fun p : E × U ↦
      O.S.autonomousValue (C.H j) (C.gain j) (C.order j) p.1 p.2))
    (ha : ∀ x ∈ A, (O.augmented θ C (t, x)).IsFeasible)
    (hd : D ⊆ closure A) : ∀ x ∈ D, (O.augmented θ C (t, x)).IsFeasible :=
  fun _ hx ↦ closure_minimal (show A ⊆ {x | (O.augmented θ C (t, x)).IsFeasible} from
    fun x h ↦ ha x h) (isClosed_augmented_feasible hu hp hl) (hd hx)

end SafeAutonomyCBF.Learning.Online
