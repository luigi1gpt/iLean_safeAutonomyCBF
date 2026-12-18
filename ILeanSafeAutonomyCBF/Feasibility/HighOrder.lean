module

public import ILeanSafeAutonomyCBF.Feasibility.Invariant
public import ILeanSafeAutonomyCBF.HOCBF.Expansion
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option linter.style.header false

/-! # The autonomous last row and its feasibility level, (4.22)–(4.26)

Throughout this section m = n + 1. This permits the first-order case,
excludes order zero, and uses the same zero-based gains as Chapter 3.
The recursive row needs no expansion hypothesis. To identify the printed
formula we separately check regularity and the leading coefficient.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

variable {S : ControlAffineSystem E U} {b φ : E → ℝ} {α : ℕ → ℝ → ℝ}
  {αf αu : ℝ → ℝ} {n : ℕ} {X : Set E} {x : E} {lo u : U} {a t : ℝ}

/-- The full last row is the first-order row of the preceding level. -/
theorem hocbfValue_eq_cbfValue_last (S : ControlAffineSystem E U)
    (b : E → ℝ) (α : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) (x : E) (u : U) :
    S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u =
      S.cbfValue (S.autonomousPsi b α n) (α n) x u := by
  rw [hocbfValue, hocbfPsi_autonomous, Nat.add_sub_cancel, hocbfPsi_autonomous]
  change S.lieF (S.autonomousPsi b α n) x + α n (S.autonomousPsi b α n x) +
    S.lieG (S.autonomousPsi b α n) x u = _
  rw [add_right_comm]
  rfl

/-- Equality of the actual input sets, including the physical bounds. -/
theorem hocbfInputs_eq_safeInputs_last (S : ControlAffineSystem E U)
    (b : E → ℝ) (α : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) (x : E) :
    S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) =
      S.safeInputs (S.autonomousPsi b α n) (α n) x := by
  ext u
  rw [mem_hocbfInputs_iff, hocbfValue_eq_cbfValue_last]
  rfl

/-- The coefficient in (4.22) follows from the chain, without a global
feasibility or supremum hypothesis. -/
theorem HasHOCBFChain.lieG_last (h : S.HasHOCBFChain (b ∘ Prod.snd) α (n + 1) a)
    (x : E) : S.lieG (S.autonomousPsi b α n) x = S.lieG (S.iteratedLieF b n) x := by
  have he := h.last a le_rfl x
  rw [Nat.add_sub_cancel, hocbfPsi_autonomous, iteratedTotalF_autonomous] at he
  exact he

/-- The level in (4.24), evaluated at a specified input. Its sign
characterizes feasibility when the input maximizes the original row. -/
def highFeasibilityBarrier (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℕ → ℝ → ℝ) (n : ℕ) (lo : U) : E → ℝ :=
  S.feasibilityBarrier (S.autonomousPsi b α n) (α n) lo

/-- Equality with the printed expression in (4.22) evaluated at any input,
in particular the corner in (4.24). -/
theorem highFeasibilityBarrier_eq_autonomousValue
    (hc : ∀ j < n + 1, Differentiable ℝ (S.iteratedLieF b j))
    (ha : ∀ i j, i + j + 1 < n + 1 →
      Differentiable ℝ (S.iteratedLieF (α i ∘ S.autonomousPsi b α i) j))
    (hg : S.lieG (S.autonomousPsi b α n) x = S.lieG (S.iteratedLieF b n) x) (u : U) :
    S.highFeasibilityBarrier b α n u x = S.autonomousValue b α (n + 1) x u := by
  have he : S.hocbfValue (b ∘ Prod.snd) α (n + 1) (0, x) u =
      S.bookValue (b ∘ Prod.snd) α (n + 1) (0, x) u := by
    apply hocbfValue_autonomous_eq_bookValue hc ha _ (Nat.succ_pos n)
    rw [Nat.add_sub_cancel, hocbfPsi_autonomous]
    exact hg
  rw [hocbfValue_eq_cbfValue_last, bookValue_autonomous _ _ _ (Nat.succ_pos n)] at he
  exact he

/-- Exact sign test for (4.24) with a uniform maximizing input. -/
theorem IsFeasibilityCorner.high_iff
    (h : S.IsFeasibilityCorner (S.autonomousPsi b α n) X lo) (hx : x ∈ X) (t : ℝ) :
    (S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x)).Nonempty ↔
      0 ≤ S.highFeasibilityBarrier b α n lo x := by
  rw [hocbfInputs_eq_safeInputs_last]
  exact h.feasible_iff hx

section Box

variable {ι : Type*} [Fintype ι] {A : ControlAffineSystem E (EuclideanSpace ℝ ι)}
  {l h : ι → ℝ}

/-- (4.23) and Lemma 4.1 for a positive-order HOCBF. -/
theorem hocbfInputs_nonempty_iff_slab (ha : A.inputs = (InputBox.euclidean l h).inputs)
    (hl : l ≤ h) (b : E → ℝ) (α : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) (x : E) :
    let r := A.cbfRow (A.autonomousPsi b α n) (α n) x
    (A.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x)).Nonempty ↔
      (r.boxSlab l h ∩ r.inputs).Nonempty := by
  rw [hocbfInputs_eq_safeInputs_last]
  exact safeInputs_nonempty_iff_slab ha hl _ _ _

/-- With the sign hypothesis on the printed coefficient the lower corner
attains the largest value of the recursive last row throughout X. -/
theorem highCorner_of_nonpos (ha : A.inputs = (InputBox.euclidean l h).inputs)
    (hl : l ≤ h) (hc : A.HasHOCBFChain (b ∘ Prod.snd) α (n + 1) a)
    (hg : ∀ x ∈ X, ∀ i, A.lieG (A.iteratedLieF b n) x (EuclideanSpace.basisFun ι ℝ i) ≤ 0) :
    A.IsFeasibilityCorner (A.autonomousPsi b α n) X (WithLp.toLp 2 l) := by
  apply isFeasibilityCorner_of_nonpos ha hl
  intro x hx i
  rw [hc.lieG_last]
  exact hg x hx i

end Box

/-- Exact residual of (4.26) for the recursive last row. -/
def highFeasibilityResidual (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℕ → ℝ → ℝ) (n : ℕ) (lo : U) (αf : ℝ → ℝ) : E → U → ℝ :=
  S.feasibilityResidual (S.autonomousPsi b α n) (α n) lo αf

/-- Recombine the residual and the high-order row to recover (4.25). -/
theorem hocbfValue_add_highResidual :
    S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u +
      S.highFeasibilityResidual b α n lo αf x u =
      S.cbfValue (S.highFeasibilityBarrier b α n lo) αf x u := by
  rw [hocbfValue_eq_cbfValue_last, highFeasibilityResidual, feasibilityResidual,
    add_sub_cancel, highFeasibilityBarrier]

/-- A state-only residual forces equality of the two control coefficients.
In particular it rules out cancellation in the feasibility level when the
original leading coefficient is nonzero. -/
theorem highResidual_independent_iff :
    (∀ u v, S.highFeasibilityResidual b α n lo αf x u =
      S.highFeasibilityResidual b α n lo αf x v) ↔
      S.lieG (S.highFeasibilityBarrier b α n lo) x = S.lieG (S.autonomousPsi b α n) x := by
  simpa only [not_exists, not_not, highFeasibilityResidual, highFeasibilityBarrier,
    ne_eq] using (feasibilityResidual_direct_iff (S := S) (b := S.autonomousPsi b α n)
      (α := α n) (lo := lo) (αf := αf) (x := x)).not

/-- A repair for the degree-one assertion after (4.24). Differentiability
and a state-only residual suffice. The presence of a term alone does not. -/
theorem highBarrier_degree_one_of_independent
    (hc : S.HasHOCBFChain (b ∘ Prod.snd) α (n + 1) a) (hX : X.Nonempty)
    (hd : ∀ x ∈ X, DifferentiableAt ℝ (S.highFeasibilityBarrier b α n lo) x)
    (hr : ∀ x ∈ X, ∀ u v, S.highFeasibilityResidual b α n lo αf x u =
      S.highFeasibilityResidual b α n lo αf x v) :
    S.HasRelativeDegreeOn (S.highFeasibilityBarrier b α n lo) X 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨hX, hd, fun x hx ↦ ?_⟩
  rw [highResidual_independent_iff.mp (hr x hx)]
  have h := hc.last_ne_zero le_rfl x
  rw [Nat.add_sub_cancel, hocbfPsi_autonomous] at h
  exact h

/-- For a linear final gain the derivative of the remaining terms can
cancel the leading term. This is a necessary and sufficient test on X. -/
theorem highBarrier_degree_one_iff_linear
    (hc : S.HasHOCBFChain (b ∘ Prod.snd) α (n + 1) a) (hX : X.Nonempty)
    {k : ℝ} (hk : ∀ s, α n s = k * s)
    (hp : ∀ x ∈ X, DifferentiableAt ℝ (S.autonomousPsi b α n) x)
    (hd : ∀ x ∈ X, DifferentiableAt ℝ
      (fun z ↦ S.lieF (S.autonomousPsi b α n) z + S.lieG (S.autonomousPsi b α n) z lo) x) :
    let w := S.autonomousPsi b α n
    let d := fun z ↦ S.lieF w z + S.lieG w z lo
    S.HasRelativeDegreeOn (S.highFeasibilityBarrier b α n lo) X 1 ↔
      ∀ x ∈ X, S.lieG d x + k • S.lieG (S.iteratedLieF b n) x ≠ 0 := by
  intro w d
  have he : S.highFeasibilityBarrier b α n lo = fun z ↦ d z + k * w z := by
    funext z
    rw [← hk]
    rfl
  have hf (x) (hx : x ∈ X) := (hd x hx).hasFDerivAt.add
    ((hp x hx).hasFDerivAt.const_mul k)
  have hg (x) (hx : x ∈ X) : S.lieG (S.highFeasibilityBarrier b α n lo) x =
      S.lieG d x + k • S.lieG (S.iteratedLieF b n) x := by
    rw [he, ← hc.lieG_last]
    ext u
    change fderiv ℝ (fun z ↦ d z + k * w z) x (S.g x u) = _
    exact DFunLike.congr_fun (hf x hx).fderiv (S.g x u)
  rw [hasRelativeDegreeOn_one_iff, and_iff_right hX]
  have hs : ∀ x ∈ X, DifferentiableAt ℝ (S.highFeasibilityBarrier b α n lo) x := by
    rw [he]
    exact fun x hx ↦ (hf x hx).differentiableAt
  rw [and_iff_right hs]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [hg x hx]

end SafeAutonomyCBF.ControlAffineSystem
