module

public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Add

set_option linter.style.header false

/-!
# Boundedness of a whole state trajectory on a forward ray

The bound may depend on the trajectory and the start time. These criteria
apply to a given trajectory, independently of how its existence is proved.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

variable {Z : Type*} {y : ℝ → Z} {a c : ℝ} {V : Z → ℝ} {dV : ℝ → ℝ}

/-- A single finite bound on the state norm at all times from a onward. -/
def IsStateBoundedFrom [NormedAddCommGroup Z] (y : ℝ → Z) (a : ℝ) : Prop :=
  ∃ M : ℝ, ∀ t ≥ a, ‖y t‖ ≤ M

/-- Use the metric bornology on the trajectory image over the specified ray. -/
theorem isStateBoundedFrom_iff_isBounded_image [NormedAddCommGroup Z] :
    IsStateBoundedFrom y a ↔ Bornology.IsBounded (y '' Ici a) := by
  simp only [IsStateBoundedFrom, isBounded_iff_forall_norm_le, forall_mem_image, mem_Ici]

/-- Containment in a single compact set gives a uniform bound on the ray. -/
theorem isStateBoundedFrom_of_compact [NormedAddCommGroup Z] {K : Set Z}
    (hK : IsCompact K) (h : ∀ t ≥ a, y t ∈ K) : IsStateBoundedFrom y a :=
  isStateBoundedFrom_iff_isBounded_image.mpr (hK.isBounded.subset (image_subset_iff.mpr h))

/-- A scalar certificate may increase inside a sublevel. Its derivative along
the trajectory is required to be nonpositive only strictly above the threshold. -/
theorem sublevel_stays_of_deriv_nonpos (ha : V (y a) ≤ c)
    (hd : ∀ t ≥ a, HasDerivWithinAt (V ∘ y) (dV t) (Ici a) t)
    (hs : ∀ t ≥ a, c < V (y t) → dV t ≤ 0) :
    ∀ t ≥ a, V (y t) ≤ c := by
  intro t ht
  apply sub_nonneg.mp
  exact nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ c - V (y s)) (dy := fun s ↦ -dV s)
    (sub_nonneg.mpr ha) (fun s h ↦ ((hd s h.1).mono Icc_subset_Ici_self).const_sub c)
    (fun s h hn ↦ neg_nonneg.mpr (hs s h.1 (sub_neg.mp hn))) t (right_mem_Icc.mpr ht)

/-- A bounded sublevel in the full state space and a derivative test outside
that sublevel suffice. Only the derivative of the scalar composition is used. -/
theorem isStateBoundedFrom_of_sublevel [NormedAddCommGroup Z]
    (hb : Bornology.IsBounded {z | V z ≤ c}) (ha : V (y a) ≤ c)
    (hd : ∀ t ≥ a, HasDerivWithinAt (V ∘ y) (dV t) (Ici a) t)
    (hs : ∀ t ≥ a, c < V (y t) → dV t ≤ 0) : IsStateBoundedFrom y a := by
  apply isStateBoundedFrom_iff_isBounded_image.mpr
  exact hb.subset (image_subset_iff.mpr (sublevel_stays_of_deriv_nonpos ha hd hs))

end SafeAutonomyCBF
