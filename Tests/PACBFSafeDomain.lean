module

import all Tests.Counterexamples.PACBFContact

/-! # Certificate domains at order one

At order one the auxiliary index set is empty. Restriction and extension
are inverse implications, even for a row other than the actual derivative.
Use the integrator of counterexample 119 to check both safety APIs.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF

namespace PACBFSafeDomain

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

example (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V) (D : Data E Z)
    (row : E × Z → ℝ → U × V → ℝ) (a : ℝ) (hm : D.m = 1) :
    IsPACBFWith S A D row a ↔ IsPACBFOnSafeWith S A D row a := by
  refine ⟨IsPACBFWith.onSafe, fun cert ↦ cert.full_iff.mpr ?_⟩
  intro t _ z _ outside
  exact (outside (fun j hj ↦ by omega)).elim

open Counterexamples.PACBFContact

-- The zero command satisfies the row with terminal weight zero everywhere.
example : IsTimeVaryingInvariantFrom
    ((joint S A).closedLoop (fun _ ↦ (0, 0))) (safe S A D) 0 := by
  apply certificate.onSafe.forwardInvariant (r := fun _ ↦ 0) regular signs (fun _ _ ↦ le_rfl)
  intro y _ _ t _
  refine ⟨admissible t (y t) (by norm_num), ?_⟩
  rw [Counterexamples.PACBFContact.row]
  simp

-- A genuine executed solution, without any assumption on the main supremum.
example (T : ℝ) : ∀ t ∈ Icc 0 T, path t ∈ safe S A D t := by
  refine regular.safe_on_of_le (k := k) (r := r) (row := value S A D) (by decide)
    (fun j hj ↦ by change j + 1 < 1 at hj; omega) signs ?_ initial
    (fun t _ ↦ weight_nonneg t) (fun _ ht ↦ executes ht.1) (fun _ _ ↦ le_rfl)
  exact IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self

end PACBFSafeDomain
