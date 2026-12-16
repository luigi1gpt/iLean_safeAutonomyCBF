module

import ILeanSafeAutonomyCBF.Invariance.TimeVarying
import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Moving lower bound, arbitrary starting times and time-dependent intersections -/

open Set SafeAutonomyCBF

namespace TimeVaryingTests

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {a : ℝ}

example {S : Set E} (h : IsForwardInvariant F S) :
    IsTimeVaryingInvariantFrom F (fun _ ↦ S) 0 :=
  isTimeVaryingInvariantFrom_const_iff.mpr (isForwardInvariantFrom_zero_iff.mpr h)

example {C D : ℝ → Set E}
    (hC : IsTimeVaryingInvariantFrom F C a) (hD : IsTimeVaryingInvariantFrom F D a) :
    IsTimeVaryingInvariantFrom F (fun t ↦ C t ∩ D t) a :=
  hC.inter hD

example {m : ℕ} {C : Fin m → ℝ → Set E}
    (h : ∀ i, IsTimeVaryingInvariantFrom F (C i) a) :
    IsTimeVaryingInvariantFrom F (fun t ↦ ⋂ i, C i t) a :=
  IsTimeVaryingInvariantFrom.iInter h

example (C : Empty → ℝ → Set E) :
    IsTimeVaryingInvariantFrom F (fun t ↦ ⋂ i, C i t) a :=
  IsTimeVaryingInvariantFrom.iInter (fun i ↦ nomatch i)

-- On the degenerate interval there is no right-local obligation.
example {P : ℝ → Prop} (ha : P a) : P a := by
  have hset : {t | t ∈ Icc a a ∧ P t} = {a} := by
    ext t
    simp only [Icc_self, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨And.left, fun he ↦ ⟨he, he.symm ▸ ha⟩⟩
  exact mem_of_closed_of_right_local (P := P) le_rfl ha
    (by rw [hset]; exact isClosed_singleton) (by simp)

end

/-- For x' = 1, the lower bound x(t) ≥ t travels with the flow. Prove
invariance from its closed membership times and local persistence. -/
theorem moving_bound (a : ℝ) :
    IsTimeVaryingInvariantFrom (fun _ ↦ 1) (fun t ↦ Ici t) a := by
  refine (isTimeVaryingInvariantFrom_iff_right_local ?_).mpr ?_
  · intro x hx _ b _
    have hc : ContinuousOn x (Icc a b) := fun t ht ↦
      (hx t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
    exact isClosed_Icc.isClosed_le continuousOn_id hc
  · intro x hx _ t ht hxt
    obtain ⟨u, hu⟩ := exists_gt t
    refine ⟨u, hu, ?_⟩
    have hdx := IsSolutionOn.mono (T := Ici a) hx
      (show Icc t u ⊆ Ici a from fun _ hs ↦ ht.trans hs.1)
    have h := nonneg_of_deriv_nonneg_of_neg_on (a := t) (b := u)
      (y := fun s ↦ x s - s) (dy := fun _ ↦ (1 : ℝ) - 1) (sub_nonneg.mpr hxt)
      (fun s hs ↦ (hdx s hs).sub (hasDerivWithinAt_id s _)) (by simp)
    exact fun s hs ↦ sub_nonneg.mp (h s hs)

/-- The boundary itself gives a nonvacuous global solution for each starting time. -/
example (a t : ℝ) (ht : a ≤ t) : id t ∈ Ici t :=
  moving_bound a id (fun s _ ↦ hasDerivWithinAt_id s _) le_rfl t ht

end TimeVaryingTests
