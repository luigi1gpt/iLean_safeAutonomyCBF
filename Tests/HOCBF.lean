module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Public clients of Definition 3.3 and the corrected Theorem 3.2 -/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Set

namespace HOCBFTests

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {a t : ℝ} {z : E}

/-- At order two, the first gain cannot change the leading row. -/
example {D : Set (ℝ × E)} (h : S.HasTimeRelativeDegreeOn b D 2)
    (hp : (t, z) ∈ D) (hd : DifferentiableAt ℝ (α 0) (b (t, z))) :
    S.timeLieG (S.hocbfPsi b α 1) (t, z) ≠ 0 := by
  have hp0 : DifferentiableAt ℝ (fun v : Fin 1 → ℝ ↦ v 0)
      (fun j ↦ S.iteratedTotalF b j.val (t, z)) :=
    differentiableAt_apply 0 _
  have he := h.row_of_lower_terms (α := α) hp (by decide : 1 < 2)
    (fun v ↦ α 0 (v 0)) (hd.comp (f := fun v : Fin 1 → ℝ ↦ v 0) _ hp0) rfl
  rw [he]
  exact h.leading _ hp

/-- Both compactness bridges provide actual inputs. The witnesses may differ. -/
example (h : S.IsBookHOCBFWith b α m a) (h' : S.IsHOCBFWith b α m a)
    (hc : IsCompact S.inputs) (ht : a ≤ t) (hz : z ∈ S.hocbfRegion b α m t) :
    (S.bookInputs b α m (t, z)).Nonempty ∧ (S.hocbfInputs b α m (t, z)).Nonempty := by
  obtain ⟨u, hu, _⟩ := h.exists_isMaxOn hc ht hz
  obtain ⟨v, hv, _⟩ := h'.exists_isMaxOn hc ht hz
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-- The same gain at order one provides the Chapter 2 certificate and input set. -/
example {c : E → ℝ} (h : S.IsHOCBFWith (c ∘ Prod.snd) α 1 a) :
    S.IsCBFWith c (α 0) ∧
    S.hocbfInputs (c ∘ Prod.snd) α 1 (t, z) = S.safeInputs c (α 0) z :=
  ⟨h.toCBFWith, hocbfInputs_one_autonomous S c α (t, z)⟩

/-- A time signal suffices on the particular trajectory under study.
The hypothesis is checked for this solution only. -/
example (h : S.IsHOCBFWith b α m a) (u : ℝ → U) (x : ℝ → E)
    (hx : IsSolutionFrom (S.closedLoop (fun p ↦ u p.1)) x a)
    (ha : x a ∈ S.hocbfRegion b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hu : ∀ s ≥ a, u s ∈ S.hocbfInputs b α m (s, x s)) :
    ∀ s ≥ a, x s ∈ S.hocbfRegion b α m s ∧ 0 ≤ b (s, x s) := by
  intro s hs
  have hm := h.chain.mem_on le_rfl (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self) ha
    (fun i hi _ _ ↦ hsign i hi _) (fun r hr _ ↦ (hu r hr.1).2) s (right_mem_Icc.mpr hs)
  exact ⟨hm, mem_hocbfRegion_iff.mp hm 0 h.chain.degree.pos⟩

end HOCBFTests
