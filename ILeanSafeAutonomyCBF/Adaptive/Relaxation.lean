module

public import ILeanSafeAutonomyCBF.Adaptive.RACBF

set_option linter.style.header false

/-! # Theorem 6.4: two chains driven by a single input pair

Keeping (6.29) requires only the main initial levels. Physical safety
additionally uses nonnegativity of the auxiliary output. Here that property
is derived from its own complete set of initial levels. All finite-interval
statements are conditional on a solution on that interval.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V} {D : Data E Z}
  {a d t : ℝ} {x : E × Z} {y : ℝ → E × Z} {k : ℝ × (E × Z) → U × V}

/-- Read the two zeroth levels and project to the physical inequality. -/
theorem safe_outputs (hm : 0 < D.m) (hx : x ∈ safe S A D t) :
    0 ≤ D.r x.2 ∧ D.r x.2 ≤ D.b x.1 ∧ 0 ≤ D.b x.1 := by
  have hr : 0 ≤ D.r x.2 := hx.2 0 hm
  have hg : 0 ≤ D.b x.1 - D.r x.2 := hx.1 0 hm
  exact ⟨hr, sub_nonneg.mp hg, hr.trans (sub_nonneg.mp hg)⟩

/-- First conclusion of Theorem 6.4, even without the auxiliary initial levels. -/
theorem IsRACBFWith.region_on (h : IsRACBFWith S A D a)
    (hs : ∀ i < D.m, ∀ r < (0 : ℝ), D.α i r ≤ 0)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ region S A D a)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D t (y t)) :
    ∀ t ∈ Icc a d, y t ∈ region S A D t :=
  h.main.mem_on le_rfl hx ha (fun i hi _ _ ↦ hs i hi _)
    (fun s ht _ ↦ (hu s ht).2)

/-- The lower bound has its own dynamics and its own high-order initial set.
The selected auxiliary feedback sees the physical trajectory. -/
theorem IsRACBFWith.aux_on (h : IsRACBFWith S A D a)
    (hs : ∀ i < D.m, ∀ r < (0 : ℝ), D.β i r ≤ 0)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : (y a).2 ∈ auxRegion A D a)
    (hu : ∀ t ∈ Icc a d, (k (t, y t)).2 ∈ auxInputs A D t (y t).2) :
    ∀ t ∈ Icc a d, (y t).2 ∈ auxRegion A D t := by
  have hz := solutionOn_augment_snd (S := S) (A := A) (Un := S.inputs)
    (R := ContinuousLinearMap.id ℝ U) (J := 0) (hUn := S.closed_inputs) hx
  exact h.aux.chain.mem_on le_rfl hz ha (fun i hi _ _ ↦ hs i hi _)
    (fun s ht _ ↦ (hu s ht).2)

/-- Finite-interval repair of Theorem 6.4. No input is reselected. -/
theorem IsRACBFWith.mem_on (h : IsRACBFWith S A D a) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D t (y t)) :
    ∀ t ∈ Icc a d, y t ∈ safe S A D t :=
  fun t ht ↦ ⟨h.region_on hs.main hx ha.1 hu t ht,
    h.aux_on hs.aux hx ha.2 (fun s hst ↦ (hu s hst).1.2) t ht⟩

/-- An alternative if nonnegativity of r is established independently.
This does not assert invariance of every higher auxiliary level. -/
theorem IsRACBFWith.physical_of_aux_nonneg (h : IsRACBFWith S A D a)
    (hs : ∀ i < D.m, ∀ r < (0 : ℝ), D.α i r ≤ 0)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ region S A D a)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D t (y t))
    (hr : ∀ t ∈ Icc a d, 0 ≤ D.r (y t).2) :
    ∀ t ∈ Icc a d, 0 ≤ D.b (y t).1 := by
  intro t ht
  have hg : 0 ≤ D.b (y t).1 - D.r (y t).2 := h.region_on hs hx ha hu t ht 0 h.degree.pos
  exact (hr t ht).trans (sub_nonneg.mp hg)

/-- Project the actual joint solution to (2.11) and bound its output from below. -/
theorem IsRACBFWith.project_on (h : IsRACBFWith S A D a) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D t (y t)) :
    IsSolutionOn (S.closedLoop (liftedInput (ContinuousLinearMap.id ℝ U) 0 k y))
        (fun s ↦ (y s).1) (Icc a d) ∧
    ∀ t ∈ Icc a d, 0 ≤ D.r (y t).2 ∧ D.r (y t).2 ≤ D.b (y t).1 ∧ 0 ≤ D.b (y t).1 :=
  ⟨solutionOn_augment_fst (A := A) (Un := S.inputs) (hUn := S.closed_inputs) hx,
    fun t ht ↦ safe_outputs h.degree.pos (h.mem_on hs hx ha hu t ht)⟩

/-- Forward invariance of exactly (6.29), without a claim on the sign of r. -/
theorem IsRACBFWith.region_invariant (h : IsRACBFWith S A D a)
    (hs : ∀ i < D.m, ∀ r < (0 : ℝ), D.α i r ≤ 0)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ region S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D t (y t)) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (region S A D) a :=
  h.main.forwardInvariant hs (fun y hx ha t ht ↦ (mem_inputs_iff.mp (hu y hx ha t ht)).1)

/-- Forward invariance of both intersections along all given solutions from a. -/
theorem IsRACBFWith.forwardInvariant (h : IsRACBFWith S A D a) (hs : Signs D)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D t (y t)) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) a := by
  intro y hx ha t ht
  exact h.mem_on hs (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self) ha
    (fun s hst ↦ hu y hx ha s hst.1) t (right_mem_Icc.mpr ht)

/-- Statewise feedback admissibility suffices for both chains. -/
theorem IsRACBFWith.forwardInvariant_of_feedback (h : IsRACBFWith S A D a) (hs : Signs D)
    (hu : ∀ t ≥ a, ∀ y, k (t, y) ∈ inputs S A D t y) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) a :=
  h.forwardInvariant hs (fun y _ _ t ht ↦ hu t ht (y t))

/-- Physical safety for all future times of the supplied joint solution. -/
theorem IsRACBFWith.physical (h : IsRACBFWith S A D a) (hs : Signs D)
    (hx : IsSolutionFrom ((joint S A).closedLoop k) y a)
    (ha : y a ∈ safe S A D a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ inputs S A D t (y t)) :
    ∀ t ≥ a, 0 ≤ D.b (y t).1 := by
  intro t ht
  exact (h.project_on hs (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self) ha
    (fun s hst ↦ hu s hst.1)).2 t (right_mem_Icc.mpr ht) |>.2.2

end SafeAutonomyCBF.RACBF
