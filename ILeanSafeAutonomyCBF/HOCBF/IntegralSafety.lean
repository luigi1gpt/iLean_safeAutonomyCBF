module

public import ILeanSafeAutonomyCBF.HOCBF.Integral

set_option linter.style.header false

/-!
# Theorem 3.3: joint invariance, admissibility and projection

The augmented initial condition includes every main level. Preservation of
actuator bounds also needs both auxiliary chains initialized. Projecting
one solution proves safety of that path. Invariance for an independently
specified plant feedback needs coverage of its solutions by such lifts.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.IntegralExtension

open ControlAffineSystem

variable {E U Z N V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ControlAffineSystem E U}
  {W : IntegralExtension S Z N V ι} {b : E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {a : ℝ}
  {k : ℝ × E × Z → N × V} {y : ℝ → E × Z}

/-- The main intersection, without any claim on the actuator bounds. -/
def region (W : IntegralExtension S Z N V ι) (b : E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (t : ℝ) : Set (E × Z) :=
  W.system.hocbfRegion (integralOutput b) α m t

/-- Joint initialization for both the plant and the integrated input limits. -/
def jointRegion (W : IntegralExtension S Z N V ι) (b : E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (t : ℝ) : Set (E × Z) :=
  {w ∈ W.region b α m t | w.2 ∈ W.bounds.region W.aux t}

/-- The main part of Theorem 3.3. Actual selections are checked along every
existing solution starting in the main intersection, even beyond that set. -/
theorem IsIHOCBFWith.forwardInvariant (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hu : ∀ x, IsSolutionFrom (W.system.closedLoop k) x a → x a ∈ W.region b α m a →
      ∀ t ≥ a, k (t, x t) ∈ W.inputs b α m (t, x t)) :
    IsTimeVaryingInvariantFrom (W.system.closedLoop k) (W.region b α m) a :=
  h.chain.forwardInvariant hs fun x hx ha t ht ↦ inputs_subset (hu x hx ha t ht)

/-- Simultaneous safety on a given trajectory. Here it suffices to test
the controller along this solution. In particular no global feasibility
or solution existence is deduced from the supremum. -/
theorem IsIHOCBFWith.stays (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hy : IsSolutionFrom (W.system.closedLoop k) y a) (ha : y a ∈ W.jointRegion b α m a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ W.inputs b α m (t, y t)) :
    ∀ t ≥ a, y t ∈ W.jointRegion b α m t := by
  intro t ht
  refine ⟨h.chain.mem_on le_rfl (IsSolutionOn.mono (T := Ici a) hy Icc_subset_Ici_self)
    ha.1 (fun i hi _ _ ↦ hs i hi _) (fun s hst _ ↦ (hu s hst.1).2) t
      (right_mem_Icc.mpr ht), ?_⟩
  have hz : IsSolutionFrom (W.aux.closedLoop (auxFeedback k y)) (fun s ↦ (y s).2) a :=
    solutionOn_augment_snd (S := S) (A := W.aux) (R := W.R) (J := W.J)
      (hUn := W.closed) hy
  exact h.bounds.stays hb hz ha.2 (fun s hst ↦ (hu s hst).1.2) t ht

/-- Joint invariance only requires control on paths with compatible
auxiliary initial conditions. -/
theorem IsIHOCBFWith.jointInvariant (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hu : ∀ x, IsSolutionFrom (W.system.closedLoop k) x a → x a ∈ W.jointRegion b α m a →
      ∀ t ≥ a, k (t, x t) ∈ W.inputs b α m (t, x t)) :
    IsTimeVaryingInvariantFrom (W.system.closedLoop k) (W.jointRegion b α m) a :=
  fun x hx ha ↦ h.stays hs hb hx ha (hu x hx ha)

/-- Project the very same joint solution to (2.11). Both C₁ and the original
input restrictions hold at every time, including the initial time. -/
theorem IsIHOCBFWith.project (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hy : IsSolutionFrom (W.system.closedLoop k) y a) (ha : y a ∈ W.jointRegion b α m a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ W.inputs b α m (t, y t)) :
    IsSolutionFrom (S.closedLoop (liftedInput W.R W.J k y)) (fun t ↦ (y t).1) a ∧
    ∀ t ≥ a, (y t).1 ∈ safeSet b ∧ liftedInput W.R W.J k y (t, (y t).1) ∈ S.inputs := by
  refine ⟨solutionOn_augment_fst (A := W.aux) (hUn := W.closed) hy, ?_⟩
  intro t ht
  have hh := h.stays hs hb hy ha hu t ht
  have hz := AuxiliaryBounds.region_subset_box
    (fun j ↦ (h.bounds j false).degree.pos) hh.2
  exact ⟨hh.1 0 h.chain.degree.pos, W.admissible _ (hu t ht).1.1 _ hz⟩

/-- To infer ordinary forward invariance for a fixed plant controller,
require that each of its safe-start solutions has a compatible lift.
Equality of the paths is only needed on the time ray. -/
theorem IsIHOCBFWith.forwardInvariant_of_lifts (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    {u : ℝ × E → U}
    (hlift : ∀ x, IsSolutionFrom (S.closedLoop u) x a → x a ∈ safeSet b →
      ∃ y, IsSolutionFrom (W.system.closedLoop k) y a ∧ y a ∈ W.jointRegion b α m a ∧
        ∀ t ≥ a, (y t).1 = x t ∧ liftedInput W.R W.J k y (t, (y t).1) = u (t, x t) ∧
          k (t, y t) ∈ W.inputs b α m (t, y t)) :
    IsForwardInvariantFrom (S.closedLoop u) (safeSet b) a ∧
    ∀ x, IsSolutionFrom (S.closedLoop u) x a → x a ∈ safeSet b →
      ∀ t ≥ a, u (t, x t) ∈ S.inputs := by
  have hall (x) (hx : IsSolutionFrom (S.closedLoop u) x a) (ha : x a ∈ safeSet b)
      (t : ℝ) (ht : a ≤ t) : x t ∈ safeSet b ∧ u (t, x t) ∈ S.inputs := by
    obtain ⟨z, hz, h₀, hu⟩ := hlift x hx ha
    have hp := (h.project hs hb hz h₀ (fun s hst ↦ (hu s hst).2.2)).2 t ht
    exact ⟨(hu t ht).1 ▸ hp.1, (hu t ht).2.1 ▸ hp.2⟩
  exact ⟨fun x hx ha t ht ↦ (hall x hx ha t ht).1, fun x hx ha t ht ↦ (hall x hx ha t ht).2⟩

end SafeAutonomyCBF.IntegralExtension
