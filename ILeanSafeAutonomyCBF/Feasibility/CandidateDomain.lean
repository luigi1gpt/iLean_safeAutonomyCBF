module

public import ILeanSafeAutonomyCBF.Feasibility.Candidate
import Mathlib.Analysis.Calculus.FDeriv.Congr

set_option linter.style.header false

/-! # Domains and extensions in Definition 4.3

For (4.14) and (4.15) only values on the operating domain matter.
For (4.16) choose a state extension and check its derivatives. On thin
domains two smooth extensions of the same data can give different rows.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The specified ambient state function `ψ` represents the candidate on `X`.
Its degree certificate includes nonemptiness and ambient differentiability. -/
structure IsStateCandidateOn (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℝ → ℝ) (lo : U) (αf : ℝ → ℝ) (X : Set E) (φ : E → U → ℝ) (ψ : E → ℝ) : Prop where
  agrees : EqOn φ (fun x _ ↦ ψ x) X
  residual : ∀ x ∈ X, ∀ u, ψ x = S.feasibilityResidual b α lo αf x u
  degree : S.HasRelativeDegreeOn ψ X 1

/-- Nonempty-domain version of the algebraic test, invariant under changes off `X`.
For a state row retain the actual witness `IsStateCandidateOn` before differentiating. -/
def IsLocalCandidateOn (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℝ → ℝ) (lo : U) (αf : ℝ → ℝ) (X : Set E) (φ : E → U → ℝ) : Prop :=
  X.Nonempty ∧ ∃ ρ, S.IsCandidateOn b α lo αf X ρ ∧ EqOn φ ρ X

variable {S : ControlAffineSystem E U} {b ψ χ : E → ℝ} {φ ρ : E → U → ℝ}
  {α αf αu : ℝ → ℝ} {lo : U} {X Y : Set E} {x : E} {γ : ℝ}

/-- The original direct branch is vacuous on the empty domain.
The local test rules this out without changing the original interface. -/
theorem candidate_empty (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℝ → ℝ) (lo : U) (αf : ℝ → ℝ) (φ : E → U → ℝ) :
    S.IsCandidateOn b α lo αf ∅ φ ∧ ¬ S.IsLocalCandidateOn b α lo αf ∅ φ :=
  ⟨⟨fun _ hx ↦ hx.elim, Or.inl fun _ hx ↦ hx.elim⟩, fun h ↦ not_nonempty_empty h.1⟩

/-- An explicit extension provides a globally state-only representative. -/
theorem IsStateCandidateOn.candidate (h : S.IsStateCandidateOn b α lo αf X φ ψ) :
    S.IsCandidateOn b α lo αf X (fun x _ ↦ ψ x) :=
  ⟨h.residual, Or.inr ⟨ψ, rfl, h.degree⟩⟩

/-- Forget the chosen extension when only local membership is needed. -/
theorem IsStateCandidateOn.localCandidate (h : S.IsStateCandidateOn b α lo αf X φ ψ) :
    S.IsLocalCandidateOn b α lo αf X φ :=
  ⟨h.degree.nonempty, _, h.candidate, h.agrees⟩

/-- Direct dependence on the domain or a specified degree-one extension.
The input quantifier ranges over the entire ambient input space. -/
theorem isLocalCandidateOn_iff :
    S.IsLocalCandidateOn b α lo αf X φ ↔
      (X.Nonempty ∧ (∀ x ∈ X, ∀ u, φ x u = S.feasibilityResidual b α lo αf x u) ∧
        ∀ x ∈ X, ∃ u v, φ x u ≠ φ x v) ∨
      ∃ ψ, S.IsStateCandidateOn b α lo αf X φ ψ := by
  constructor
  · rintro ⟨hne, ρ, ⟨hr, hd | ⟨ψ, rfl, hg⟩⟩, he⟩
    · exact Or.inl ⟨hne, fun x hx ↦ (he hx).symm ▸ hr x hx,
        fun x hx ↦ (he hx).symm ▸ hd x hx⟩
    · exact Or.inr ⟨ψ, he, hr, hg⟩
  · rintro (⟨hne, hr, hd⟩ | ⟨ψ, h⟩)
    · exact ⟨hne, φ, ⟨hr, Or.inl hd⟩, fun _ _ ↦ rfl⟩
    · exact h.localCandidate

/-- Changing a representative off the domain preserves the local test. -/
theorem IsLocalCandidateOn.congr (h : S.IsLocalCandidateOn b α lo αf X φ)
    (he : EqOn φ ρ X) : S.IsLocalCandidateOn b α lo αf X ρ := by
  obtain ⟨hne, η, hη, hφ⟩ := h
  exact ⟨hne, η, hη, he.symm.trans hφ⟩

/-- Restriction is valid only when a nonempty operating domain remains. -/
theorem IsLocalCandidateOn.mono (h : S.IsLocalCandidateOn b α lo αf X φ)
    (hs : Y ⊆ X) (hne : Y.Nonempty) : S.IsLocalCandidateOn b α lo αf Y φ := by
  rcases isLocalCandidateOn_iff.mp h with ⟨_, hr, hd⟩ | ⟨ψ, hψ⟩
  · exact isLocalCandidateOn_iff.mpr (Or.inl ⟨hne, fun y hy ↦ hr y (hs hy),
      fun y hy ↦ hd y (hs hy)⟩)
  · exact IsStateCandidateOn.localCandidate (ψ := ψ)
      ⟨hψ.agrees.mono hs, fun y hy ↦ hψ.residual y (hs hy), hψ.degree.mono hs hne⟩

/-- Reuse the hypotheses of Theorem 4.3 for any locally equal input representation. -/
theorem CandidateConditions.stateCandidateOn (h : S.CandidateConditions b α lo αf X ψ γ)
    (he : EqOn φ (fun x _ ↦ ψ x) X) : S.IsStateCandidateOn b α lo αf X φ ψ :=
  ⟨he, h.residual, h.degree⟩

/-- Exactly the state data used by the affine row (4.16), before the gain is fixed. -/
structure SameCandidateRowAt (S : ControlAffineSystem E U) (ψ χ : E → ℝ) (x : E) : Prop where
  value : ψ x = χ x
  drift : S.lieF ψ x = S.lieF χ x
  control : S.lieG ψ x = S.lieG χ x

/-- For equal values and a common gain, equality of both Lie terms is necessary
and sufficient for equality of the affine rows, including their normalization. -/
theorem sameCandidateRowAt_iff_cbfRow_eq (hv : ψ x = χ x) :
    S.SameCandidateRowAt ψ χ x ↔ S.cbfRow ψ αu x = S.cbfRow χ αu x := by
  constructor
  · intro h
    rw [cbfRow, cbfRow, h.control, h.drift, hv]
  · intro he
    have hl := congrArg AffineConstraint.linear he
    have hb := congrArg AffineConstraint.bound he
    exact ⟨hv, by simpa only [cbfRow, hv, add_left_inj] using hb,
      by simpa only [cbfRow, neg_inj] using hl⟩

/-- Intersecting the common row with the same physical input set preserves equality. -/
theorem SameCandidateRowAt.safeInputs (h : S.SameCandidateRowAt ψ χ x) (αu : ℝ → ℝ) :
    S.safeInputs ψ αu x = S.safeInputs χ αu x := by
  simp only [ControlAffineSystem.safeInputs, cbfValue, h.drift, h.control, h.value]

/-- Germ equality at a point fixes both Lie terms. This equality alone
does not certify classical differentiability of either expression. -/
theorem sameCandidateRowAt_of_eventuallyEq (S : ControlAffineSystem E U)
    (he : ψ =ᶠ[𝓝 x] χ) : S.SameCandidateRowAt ψ χ x := by
  have hd : fderiv ℝ ψ x = fderiv ℝ χ x := he.fderiv_eq
  exact ⟨he.eq_of_nhds, by rw [lieF, lieF, hd], by rw [lieG, lieG, hd]⟩

/-- On an open domain agreement of values implies agreement on a neighborhood. -/
theorem sameCandidateRowAt_of_isOpen (S : ControlAffineSystem E U) (ho : IsOpen X)
    (he : EqOn ψ χ X) (hx : x ∈ X) : S.SameCandidateRowAt ψ χ x :=
  S.sameCandidateRowAt_of_eventuallyEq ((ho.eventually_mem hx).mono fun _ hy ↦ he hy)

/-- On a possibly closed domain, uniqueness of the within derivative suffices
when both extensions are differentiable in the ambient space. -/
theorem sameCandidateRowAt_of_uniqueDiffWithinAt (S : ControlAffineSystem E U)
    (he : EqOn ψ χ X) (hx : x ∈ X) (hu : UniqueDiffWithinAt ℝ X x)
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x) :
    S.SameCandidateRowAt ψ χ x := by
  have hd : fderiv ℝ ψ x = fderiv ℝ χ x :=
    hu.eq hψ.hasFDerivAt.hasFDerivWithinAt
      (hχ.hasFDerivAt.hasFDerivWithinAt.congr' he hx)
  exact ⟨he hx, by rw [lieF, lieF, hd], by rw [lieG, lieG, hd]⟩

/-- Even on a thin set it suffices to identify the derivatives on the
directions of the drift and the input map, here via the tangent cone. -/
theorem sameCandidateRowAt_of_tangent (S : ControlAffineSystem E U)
    (he : EqOn ψ χ X) (hx : x ∈ X) (hψ : DifferentiableAt ℝ ψ x)
    (hχ : DifferentiableAt ℝ χ x) (hf : S.f x ∈ tangentConeAt ℝ X x)
    (hg : ∀ u, S.g x u ∈ tangentConeAt ℝ X x) : S.SameCandidateRowAt ψ χ x := by
  have hd := hψ.hasFDerivAt.hasFDerivWithinAt.unique_on
    (hχ.hasFDerivAt.hasFDerivWithinAt.congr' he hx)
  exact ⟨he hx, hd hf, ContinuousLinearMap.ext fun u ↦ hd (hg u)⟩

/-- Any two certified state extensions of the same residual have the same
row at a point of unique differentiation, even for different representatives. -/
theorem IsStateCandidateOn.sameRow (h : S.IsStateCandidateOn b α lo αf X φ ψ)
    (h' : S.IsStateCandidateOn b α lo αf X ρ χ) (hx : x ∈ X)
    (hu : UniqueDiffWithinAt ℝ X x) : S.SameCandidateRowAt ψ χ x :=
  S.sameCandidateRowAt_of_uniqueDiffWithinAt
    (fun _ hy ↦ (h.residual _ hy 0).trans (h'.residual _ hy 0).symm) hx hu
    (h.degree.smooth 0 zero_lt_one x hx) (h'.degree.smooth 0 zero_lt_one x hx)

/-- Transfer all hypotheses of Theorem 4.3 to a differentiable replacement
without having to prove its drift, control direction or degree separately. -/
theorem CandidateConditions.congr (h : S.CandidateConditions b α lo αf X ψ γ)
    (he : EqOn ψ χ X) (hd : ∀ x ∈ X, DifferentiableAt ℝ χ x) (hu : UniqueDiffOn ℝ X) :
    S.CandidateConditions b α lo αf X χ γ := by
  have row (y) (hy : y ∈ X) := S.sameCandidateRowAt_of_uniqueDiffWithinAt he hy (hu y hy)
    (h.degree.smooth 0 zero_lt_one y hy) (hd y hy)
  refine ⟨fun y hy u ↦ (he hy).symm.trans (h.residual y hy u),
    hasRelativeDegreeOn_one_iff.mpr ⟨h.degree.nonempty, hd, ?_⟩, ?_, h.pos, ?_, h.zero⟩
  · intro y hy
    rw [← (row y hy).control]
    exact (hasRelativeDegreeOn_one_iff.mp h.degree).2.2 y hy
  · intro y hy
    rw [← (row y hy).drift]
    exact h.drift y hy
  · intro y hy
    exact (row y hy).control.symm.trans (h.parallel y hy)

end SafeAutonomyCBF.ControlAffineSystem
