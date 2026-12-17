module

public import ILeanSafeAutonomyCBF.Dynamics.Boundedness
public import ILeanSafeAutonomyCBF.HOCBF.IntegralSafety
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Physical bounds and bounds on the entire auxiliary state

The box in (3.17) constrains only the selected coordinates. For paired linear
gains the two margins at each constrained level add to a constant. The lower
levels therefore take values in a compact product of intervals. Continuous
reconstruction from this product is an additional sufficient condition for
boundedness of the whole auxiliary state.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {Z V ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace AuxiliaryBounds

/-- A bound uniform in time for each physical coordinate separately. -/
def CoordinatesBoundedFrom (B : AuxiliaryBounds Z ι) (y : ℝ → Z) (a : ℝ) : Prop :=
  ∀ j, IsStateBoundedFrom (fun t ↦ B.coord j (y t)) a

variable {B : AuxiliaryBounds Z ι} {A : ControlAffineSystem Z V}
  {a t : ℝ} {y : ℝ → Z} {k : ℝ × Z → V}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- The same fixed box at every time bounds each component it monitors. -/
theorem coordinatesBoundedFrom_of_box (h : ∀ t ≥ a, y t ∈ B.box) :
    B.CoordinatesBoundedFrom y a :=
  fun j ↦ isStateBoundedFrom_of_compact isCompact_Icc (fun t ht ↦ h t ht j)

/-- The high-order test uses all initial levels on both sides of each bound. -/
theorem HasChains.coordinatesBoundedFrom (h : B.HasChains A a) (hs : B.SignCondition)
    (hy : IsSolutionFrom (A.closedLoop k) y a) (ha : y a ∈ B.region A a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ B.inputs A (t, y t)) :
    B.CoordinatesBoundedFrom y a :=
  coordinatesBoundedFrom_of_box (h.bounds hs hy ha hu)

/-- The gains used to build a constrained level are linear with equal slopes
on the two sides. Neither side's terminal gain is restricted here. -/
def HasPairedLinearGains (B : AuxiliaryBounds Z ι) (c : ι → ℕ → ℝ) : Prop :=
  ∀ j s i, i + 1 < B.order j → ∀ r, B.gain j s i r = c j i * r

/-- Successive widths, starting from the physical interval. -/
def levelWidth (B : AuxiliaryBounds Z ι) (c : ι → ℕ → ℝ) (j : ι) : ℕ → ℝ
  | 0 => B.hi j - B.lo j
  | i + 1 => c j i * B.levelWidth c j i

/-- Lower margins at all constrained levels, excluding the terminal row. -/
def levels (B : AuxiliaryBounds Z ι) (A : ControlAffineSystem Z V) (p : ℝ × Z) :
    (Σ j, Fin (B.order j)) → ℝ :=
  fun r ↦ A.hocbfPsi (B.margin r.1 false) (B.gain r.1 false) r.2.val p

/-- A box in the space of level values, not a set of physical states. -/
def levelBox (B : AuxiliaryBounds Z ι) (c : ι → ℕ → ℝ) :
    Set ((Σ j, Fin (B.order j)) → ℝ) :=
  univ.pi fun r ↦ Icc 0 (B.levelWidth c r.1 r.2.val)

variable {c : ι → ℕ → ℝ}

/-- The upper margin is the complement of the lower one at each level. -/
theorem HasPairedLinearGains.upper_eq (h : B.HasPairedLinearGains c)
    (A : ControlAffineSystem Z V) (j : ι) {i : ℕ} (hi : i < B.order j) :
    A.hocbfPsi (B.margin j true) (B.gain j true) i =
      fun p ↦ B.levelWidth c j i - A.hocbfPsi (B.margin j false) (B.gain j false) i p := by
  induction i with
  | zero =>
    funext p
    simp only [ControlAffineSystem.hocbfPsi_zero, levelWidth, margin, ↓reduceIte,
      Bool.false_eq_true]
    ring
  | succ i ih =>
    rw [ControlAffineSystem.hocbfPsi_succ, ih (by omega)]
    funext p
    rw [ControlAffineSystem.hocbfPsi_succ, levelWidth]
    simp only [h j true i hi, h j false i hi, totalDerivative, fderiv_const_sub,
      neg_apply]
    ring

/-- Exact description of the original two-sided high-order intersection. -/
theorem HasPairedLinearGains.mem_region_iff (h : B.HasPairedLinearGains c) {z : Z} :
    z ∈ B.region A t ↔ B.levels A (t, z) ∈ B.levelBox c := by
  constructor
  · intro hz r _
    obtain ⟨j, i, hi⟩ := r
    have hu : 0 ≤ A.hocbfPsi (B.margin j true) (B.gain j true) i (t, z) := hz j true i hi
    rw [h.upper_eq A j hi] at hu
    exact ⟨hz j false i hi, sub_nonneg.mp hu⟩
  · intro hz j s i hi
    have hm := hz ⟨j, i, hi⟩ (mem_univ _)
    cases s
    · exact hm.1
    · change 0 ≤ A.hocbfPsi (B.margin j true) (B.gain j true) i (t, z)
      rw [h.upper_eq A j hi]
      exact sub_nonneg.mpr hm.2

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- Compactness uses the product topology, with no finiteness assumption. -/
theorem isCompact_levelBox (B : AuxiliaryBounds Z ι) (c : ι → ℕ → ℝ) :
    IsCompact (B.levelBox c) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- A single continuous decoder on the closed level box must recover the
full state on the intersection at all times. Pointwise invertibility on the
attained levels alone gives no control near a missing limit point. -/
def HasLevelReconstruction (B : AuxiliaryBounds Z ι) (A : ControlAffineSystem Z V)
    (c : ι → ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ R : ((Σ j, Fin (B.order j)) → ℝ) → Z, ContinuousOn R (B.levelBox c) ∧
    ∀ t ≥ a, ∀ z ∈ B.region A t, R (B.levels A (t, z)) = z

/-- A compact image contains the whole trajectory if the levels recover it. -/
theorem HasLevelReconstruction.stateBoundedFrom (h : B.HasLevelReconstruction A c a)
    (hc : B.HasPairedLinearGains c) (hy : ∀ t ≥ a, y t ∈ B.region A t) :
    IsStateBoundedFrom y a := by
  obtain ⟨R, hR, he⟩ := h
  apply isStateBoundedFrom_of_compact ((B.isCompact_levelBox c).image_of_continuousOn hR)
  exact fun t ht ↦ ⟨_, hc.mem_region_iff.mp (hy t ht), he t ht _ (hy t ht)⟩

/-- A sufficient condition for the full-state reading of the claim after (3.18). -/
theorem HasChains.stateBoundedFrom_of_reconstruction (h : B.HasChains A a)
    (hc : B.HasPairedLinearGains c) (hr : B.HasLevelReconstruction A c a)
    (hs : B.SignCondition) (hy : IsSolutionFrom (A.closedLoop k) y a)
    (ha : y a ∈ B.region A a) (hu : ∀ t ≥ a, k (t, y t) ∈ B.inputs A (t, y t)) :
    IsStateBoundedFrom y a :=
  hr.stateBoundedFrom hc (h.stays hs hy ha hu)

end AuxiliaryBounds

namespace IntegralExtension

variable {E U N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup N] [NormedSpace ℝ N]
  {S : ControlAffineSystem E U} {W : IntegralExtension S Z N V ι}
  {b : E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {a : ℝ} {k : ℝ × E × Z → N × V}
  {y : ℝ → E × Z}

/-- Theorem 3.3 with joint initialization bounds the physical coordinates. -/
theorem IsIHOCBFWith.coordinatesBoundedFrom (h : W.IsIHOCBFWith b α m a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hy : IsSolutionFrom (W.system.closedLoop k) y a) (ha : y a ∈ W.jointRegion b α m a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ W.inputs b α m (t, y t)) :
    W.bounds.CoordinatesBoundedFrom (fun t ↦ (y t).2) a :=
  AuxiliaryBounds.coordinatesBoundedFrom_of_box fun t ht ↦
    AuxiliaryBounds.region_subset_box (A := W.aux) (t := t)
      (fun j ↦ (h.bounds j false).degree.pos) (h.stays hs hb hy ha hu t ht).2

/-- The same joint solution has bounded auxiliary state under reconstruction.
This conclusion places no norm bound on the plant state. -/
theorem IsIHOCBFWith.auxiliaryStateBoundedFrom (h : W.IsIHOCBFWith b α m a)
    {c : ι → ℕ → ℝ} (hc : W.bounds.HasPairedLinearGains c)
    (hr : W.bounds.HasLevelReconstruction W.aux c a)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hy : IsSolutionFrom (W.system.closedLoop k) y a) (ha : y a ∈ W.jointRegion b α m a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ W.inputs b α m (t, y t)) :
    IsStateBoundedFrom (fun t ↦ (y t).2) a :=
  hr.stateBoundedFrom hc fun t ht ↦ (h.stays hs hb hy ha hu t ht).2

end IntegralExtension
end SafeAutonomyCBF
