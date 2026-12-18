module

public import ILeanSafeAutonomyCBF.Constraints.BoxSupport
public import ILeanSafeAutonomyCBF.Constraints.JointFeasibility

set_option linter.style.header false

/-!
# State-dependent common inputs and the slab relaxation of §4.2.1

At a fixed state the CBF row has the form a u ≤ d with a = −Lg b.
Use the extreme projections of the box onto a for either sign of each
coordinate. Replacing the box by this slab preserves feasibility of this
one row. It need not preserve a particular witness or any other row.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} {κ : Sort*} {X : Set E} {D : E → Set U} {C : E → κ → Set U}

/-- Definition 4.2. Include the common admissible domain explicitly.
Taking D x = univ gives the unconstrained ambient intersection. -/
def IsConflictFreeOn (X : Set E) (D : E → Set U) (C : E → κ → Set U) : Prop :=
  ∀ x ∈ X, IsJointlyFeasible (D x) (C x)

/-- The witness may depend on the state but must serve all rows there. -/
theorem isConflictFreeOn_iff :
    IsConflictFreeOn X D C ↔ ∀ x ∈ X, ∃ u ∈ D x, ∀ i, u ∈ C x i := by
  simp only [IsConflictFreeOn, isJointlyFeasible_iff]

namespace AffineConstraint

variable {ι : Type*} [Fintype ι] (row : AffineConstraint (EuclideanSpace ℝ ι))
  {l h : ι → ℝ}

/-- Sign-aware version of (4.10). Interchanging the corner arguments picks
the maximizing endpoint in each coordinate. -/
def boxSlab (l h : ι → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {u | row.linear (row.minCorner l h) ≤ row.linear u ∧
    row.linear u ≤ row.linear (row.minCorner h l)}

/-- For the sign convention of (4.9), the lower corner is optimal. -/
theorem minCorner_of_nonneg (ha : ∀ i, 0 ≤ row.linear (EuclideanSpace.basisFun ι ℝ i)) :
    row.minCorner l h = WithLp.toLp 2 l := by
  ext i
  change (if _ then l i else h i) = l i
  exact ite_eq_left (ha i)

/-- The slab is precisely the relaxed set (4.10) for componentwise −Lg b ≥ 0. -/
theorem boxSlab_of_nonneg (ha : ∀ i, 0 ≤ row.linear (EuclideanSpace.basisFun ι ℝ i)) :
    row.boxSlab l h = {u | row.linear (WithLp.toLp 2 l) ≤ row.linear u ∧
      row.linear u ≤ row.linear (WithLp.toLp 2 h)} := by
  simp only [boxSlab, row.minCorner_of_nonneg ha]

/-- Equation (4.9), allowing arbitrary coefficient signs. -/
theorem euclidean_subset_boxSlab : (InputBox.euclidean l h).inputs ⊆ row.boxSlab l h := by
  intro u hu
  have hlh : l ≤ h := fun i ↦ (hu i).1.trans (hu i).2
  have lower (w : EuclideanSpace ℝ ι) (hw : w ∈ (InputBox.euclidean l h).inputs) :
      row.linear (row.minCorner l h) ≤ row.linear w := by
    have hs : row.slack w ≤ row.margin (InputBox.euclidean l h).inputs :=
      (row.le_margin_iff (InputBox.isCompact_euclidean l h) ⟨w, hw⟩).mpr ⟨w, hw, le_rfl⟩
    rwa [row.margin_euclidean hlh, slack, slack, sub_le_sub_iff_left] at hs
  refine ⟨lower u hu, ?_⟩
  -- Reflect the input about the center of the box to obtain the upper bound.
  have href : row.minCorner l h + row.minCorner h l - u ∈
      (InputBox.euclidean l h).inputs := by
    intro i
    obtain ⟨hl, hh⟩ := InputBox.mem_euclidean.mp hu i
    change l i ≤ (row.minCorner l h i + row.minCorner h l i) - u i ∧
      (row.minCorner l h i + row.minCorner h l i) - u i ≤ h i
    have hadd : row.minCorner l h i + row.minCorner h l i = l i + h i := by
      change (if _ then l i else h i) + (if _ then h i else l i) = _
      split
      · rfl
      · exact add_comm _ _
    rw [hadd, le_sub_iff_add_le, sub_le_iff_le_add]
    exact ⟨add_le_add_right hh _, by rw [add_comm (h i)]; exact add_le_add_left hl _⟩
  have hb := lower _ href
  rwa [map_sub, map_add, le_sub_iff_add_le, add_le_add_iff_left] at hb

/-- Lemma 4.1 in both directions. Nonempty bounds ensure the minimizing
corner is physically admissible, even when the slab is unbounded. -/
theorem boxSlab_feasible_iff (hlh : l ≤ h) :
    (row.boxSlab l h ∩ row.inputs).Nonempty ↔
      ((InputBox.euclidean l h).inputs ∩ row.inputs).Nonempty := by
  constructor
  · rintro ⟨u, hu, hr⟩
    exact ⟨_, row.minCorner_mem hlh, hu.1.trans hr⟩
  · rintro ⟨u, hu, hr⟩
    exact ⟨u, row.euclidean_subset_boxSlab hu, hr⟩

end AffineConstraint

end SafeAutonomyCBF
