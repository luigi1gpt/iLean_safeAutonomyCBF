module

public import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance

set_option linter.style.header false

/-!
# Bounds on the integrated inputs (3.17)–(3.18)

Each channel has two distinct output chains on the auxiliary dynamics.
The two sides may use different gains. The admissible set for the new
input depends on the auxiliary state, even if the original box is fixed.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

/-- The first state of each auxiliary block gives the corresponding original
input. The order is the relative degree of that coordinate, not the number
of state variables in the entire auxiliary system. -/
structure AuxiliaryBounds (Z ι : Type*) where
  coord : ι → Z → ℝ
  lo : ι → ℝ
  hi : ι → ℝ
  order : ι → ℕ
  gain : ι → Bool → ℕ → ℝ → ℝ

namespace AuxiliaryBounds

variable {Z V ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Original box (3.17), pulled back to the auxiliary state. -/
def box (B : AuxiliaryBounds Z ι) : Set Z :=
  {z | ∀ j, B.coord j z ∈ Icc (B.lo j) (B.hi j)}

/-- Lower (false) and upper (true) margins. -/
def margin (B : AuxiliaryBounds Z ι) (j : ι) (upper : Bool) (p : ℝ × Z) : ℝ :=
  if upper then B.hi j - B.coord j p.2 else B.coord j p.2 - B.lo j

/-- All lower levels of both margins for every channel. -/
def region (B : AuxiliaryBounds Z ι) (A : ControlAffineSystem Z V) (t : ℝ) : Set Z :=
  {z | ∀ j s, z ∈ A.hocbfRegion (B.margin j s) (B.gain j s) (B.order j) t}

/-- Equation (3.18). The *same* auxiliary control must work for all sides.
An empty channel family still respects the fixed actuator domain. -/
def inputs (B : AuxiliaryBounds Z ι) (A : ControlAffineSystem Z V) (p : ℝ × Z) : Set V :=
  {v ∈ A.inputs | ∀ j s, 0 ≤ A.hocbfValue (B.margin j s) (B.gain j s) (B.order j) p v}

/-- Regularity, relative degree and class K data for the two families. -/
def HasChains (B : AuxiliaryBounds Z ι) (A : ControlAffineSystem Z V) (a : ℝ) : Prop :=
  ∀ j s, A.HasHOCBFChain (B.margin j s) (B.gain j s) (B.order j) a

/-- Sufficient comparison condition on the negative side. -/
def SignCondition (B : AuxiliaryBounds Z ι) : Prop :=
  ∀ j s i, i < B.order j → ∀ r < (0 : ℝ), B.gain j s i r ≤ 0

variable {B : AuxiliaryBounds Z ι} {A : ControlAffineSystem Z V} {a t : ℝ}
  {z : Z} {k : ℝ × Z → V} {y : ℝ → Z}

/-- Each chain starts with its own signed distance to a bound. -/
theorem region_subset_box (hp : ∀ j, 0 < B.order j) : B.region A t ⊆ B.box := by
  intro w hw j
  exact ⟨sub_nonneg.mp (show 0 ≤ B.coord j w - B.lo j from hw j false 0 (hp j)),
    sub_nonneg.mp (show 0 ≤ B.hi j - B.coord j w from hw j true 0 (hp j))⟩

/-- For single integrators the raw bounds exhaust the initial conditions. -/
theorem region_eq_box_of_one (hone : ∀ j, B.order j = 1) : B.region A t = B.box := by
  refine Subset.antisymm (region_subset_box fun j ↦ by rw [hone j]; decide) ?_
  intro w hw j s i hi
  rw [hone j] at hi
  obtain rfl : i = 0 := by omega
  cases s
  · exact sub_nonneg.mpr (hw j).1
  · exact sub_nonneg.mpr (hw j).2

/-- The two terminal inequalities in (3.18) preserve the entire auxiliary
intersection along an existing solution with all required initial levels. -/
theorem HasChains.stays (h : B.HasChains A a) (hs : B.SignCondition)
    (hy : IsSolutionFrom (A.closedLoop k) y a) (ha : y a ∈ B.region A a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ B.inputs A (t, y t)) :
    ∀ t ≥ a, y t ∈ B.region A t := by
  intro d hd j s
  exact (h j s).mem_on le_rfl (IsSolutionOn.mono (T := Ici a) hy Icc_subset_Ici_self)
    (ha j s) (fun i hi _ _ ↦ hs j s i hi _)
    (fun t ht _ ↦ (hu t ht.1).2 j s) d (right_mem_Icc.mpr hd)

/-- In particular each integrated input respects its original box (3.17). -/
theorem HasChains.bounds (h : B.HasChains A a) (hs : B.SignCondition)
    (hy : IsSolutionFrom (A.closedLoop k) y a) (ha : y a ∈ B.region A a)
    (hu : ∀ t ≥ a, k (t, y t) ∈ B.inputs A (t, y t)) :
    ∀ t ≥ a, y t ∈ B.box :=
  fun t ht ↦ region_subset_box (fun j ↦ (h j false).degree.pos) (h.stays hs hy ha hu t ht)

end AuxiliaryBounds

end SafeAutonomyCBF
