module

public import ILeanSafeAutonomyCBF.HOCBF.IntegralSafety

set_option linter.style.header false

/-! # Joint iHOCBF safety on an existing closed solution segment

The starting time t may be later than the certificate's lower bound a.
Only actual decisions along this segment are tested. No solution beyond d
or at a different initial state is assumed.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

open ControlAffineSystem

variable {Z V ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a t d : ℝ}

/-- Preserve all lower and upper auxiliary chains on this segment. -/
theorem AuxiliaryBounds.HasChains.stays_on {B : AuxiliaryBounds Z ι}
    {A : ControlAffineSystem Z V} {k : ℝ × Z → V} {y : ℝ → Z}
    (h : B.HasChains A a) (hat : a ≤ t) (hs : B.SignCondition)
    (hy : IsSolutionOn (A.closedLoop k) y (Icc t d)) (ht : y t ∈ B.region A t)
    (hu : ∀ s ∈ Icc t d, k (s, y s) ∈ B.inputs A (s, y s)) :
    ∀ s ∈ Icc t d, y s ∈ B.region A s :=
  fun s hst j side ↦ (h j side).mem_on hat hy (ht j side)
    (fun i hi _ _ ↦ hs j side i hi _) (fun r hr _ ↦ (hu r hr).2 j side) s hst

namespace IntegralExtension

variable {E U N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup N] [NormedSpace ℝ N]
  {S : ControlAffineSystem E U} {W : IntegralExtension S Z N V ι}
  {b : E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {k : ℝ × E × Z → N × V} {y : ℝ → E × Z}

/-- Finite-interval version of joint preservation in Theorem 3.3. -/
theorem IsIHOCBFWith.stays_on (h : W.IsIHOCBFWith b α m a) (hat : a ≤ t)
    (hs : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) (hb : W.bounds.SignCondition)
    (hy : IsSolutionOn (W.system.closedLoop k) y (Icc t d))
    (ht : y t ∈ W.jointRegion b α m t)
    (hu : ∀ s ∈ Icc t d, k (s, y s) ∈ W.inputs b α m (s, y s)) :
    ∀ s ∈ Icc t d, y s ∈ W.jointRegion b α m s := by
  have hz : IsSolutionOn (W.aux.closedLoop (auxFeedback k y)) (fun r ↦ (y r).2) (Icc t d) :=
    solutionOn_augment_snd (S := S) (A := W.aux) (R := W.R) (J := W.J) (hUn := W.closed) hy
  intro s hst
  exact ⟨h.chain.mem_on hat hy ht.1 (fun i hi _ _ ↦ hs i hi _)
      (fun r hr _ ↦ (hu r hr).2) s hst,
    h.bounds.stays_on hat hb hz ht.2 (fun r hr ↦ (hu r hr).1.2) s hst⟩

end IntegralExtension
end SafeAutonomyCBF
