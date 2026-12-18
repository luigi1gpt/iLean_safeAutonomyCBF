module

public import ILeanSafeAutonomyCBF.Constraints.BarrierRows
public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Feasibility barriers and candidate residuals, (4.7)–(4.16)

The raw half-spaces K, K_F and U_s are the input sets of cbfRow before
intersection with admissible inputs. A fixed extremizing input represents
the lower corner in the nonpositive sign convention of (4.9).
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A single admissible input maximizes the control term throughout X. -/
def IsFeasibilityCorner (S : ControlAffineSystem E U) (b : E → ℝ) (X : Set E) (lo : U) : Prop :=
  lo ∈ S.inputs ∧ ∀ x ∈ X, ∀ u ∈ S.inputs, S.lieG b x u ≤ S.lieG b x lo

/-- The scalar margin in (4.12), evaluated at the chosen corner. -/
def feasibilityBarrier (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (lo : U) (x : E) : ℝ := S.cbfValue b α x lo

/-- The exact residual in (4.14), including any direct input dependence. -/
def feasibilityResidual (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (lo : U) (αf : ℝ → ℝ) (x : E) (u : U) : ℝ :=
  S.cbfValue (S.feasibilityBarrier b α lo) αf x u - S.cbfValue b α x u

/-- Algebraic test for Definition 4.3 on a domain, using ambient inputs.
For the chain rule on the original and auxiliary rows use IsClassicalCandidateOn. -/
def IsCandidateOn (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℝ → ℝ)
    (lo : U) (αf : ℝ → ℝ) (X : Set E) (φ : E → U → ℝ) : Prop :=
  (∀ x ∈ X, ∀ u, φ x u = S.feasibilityResidual b α lo αf x u) ∧
  ((∀ x ∈ X, ∃ u v, φ x u ≠ φ x v) ∨
    ∃ ψ : E → ℝ, φ = (fun x _ ↦ ψ x) ∧ S.HasRelativeDegreeOn ψ X 1)

variable {S : ControlAffineSystem E U} {b ψ : E → ℝ} {α αf αu : ℝ → ℝ}
  {lo u : U} {X : Set E} {x : E}

/-- Equations (4.11)–(4.12) characterize exact feasibility at this state. -/
theorem IsFeasibilityCorner.feasible_iff (h : S.IsFeasibilityCorner b X lo) (hx : x ∈ X) :
    (S.safeInputs b α x).Nonempty ↔ 0 ≤ S.feasibilityBarrier b α lo x := by
  constructor
  · rintro ⟨u, hu, hv⟩
    exact hv.trans (add_le_add_left (add_le_add_right (h.2 x hx u hu) _) _)
  · exact fun hv ↦ ⟨lo, h.1, hv⟩

/-- In the degree-zero branch (4.15) and (4.7) must hold for the same input. -/
theorem cbfValue_feasibilityBarrier_nonneg (hk : 0 ≤ S.cbfValue b α x u)
    (hφ : 0 ≤ S.feasibilityResidual b α lo αf x u) :
    0 ≤ S.cbfValue (S.feasibilityBarrier b α lo) αf x u :=
  hk.trans (sub_nonneg.mp hφ)

/-- The residual depends directly on the input exactly when the two
control rows differ. Individual nonzero terms can cancel. -/
theorem feasibilityResidual_direct_iff :
    (∃ u v, S.feasibilityResidual b α lo αf x u ≠ S.feasibilityResidual b α lo αf x v) ↔
      S.lieG (S.feasibilityBarrier b α lo) x ≠ S.lieG b x := by
  have diff (u v : U) :
      S.feasibilityResidual b α lo αf x u - S.feasibilityResidual b α lo αf x v =
        S.lieG (S.feasibilityBarrier b α lo) x (u - v) - S.lieG b x (u - v) := by
    simp only [feasibilityResidual, cbfValue, map_sub]
    ring
  constructor
  · rintro ⟨u, v, h⟩ he
    exact h (sub_eq_zero.mp (by rw [diff, he, sub_self]))
  · intro h
    by_contra! hn
    apply h
    ext u
    exact sub_eq_zero.mp (by simpa only [sub_zero, hn u 0, sub_self] using (diff u 0).symm)

/-- Expansion after Definition 4.3 for arbitrary linear slope k. The
additional derivative term disappears at k = 1. -/
theorem feasibilityResidual_linear (k : ℝ) (hb : DifferentiableAt ℝ b x)
    (hf : DifferentiableAt ℝ (S.lieF b) x)
    (hg : DifferentiableAt ℝ (fun y ↦ S.lieG b y lo) x) (αf : ℝ → ℝ) (u : U) :
    let d := fun y ↦ S.lieG b y lo
    S.feasibilityResidual b (fun s ↦ k * s) lo αf x u =
      S.lieF (S.lieF b) x + S.lieG (S.lieF b) x u + S.lieF d x + S.lieG d x u +
      (k - 1) * (S.lieF b x + S.lieG b x u) +
      αf (S.feasibilityBarrier b (fun s ↦ k * s) lo x) - k * b x := by
  have hd := (hf.hasFDerivAt.add hg.hasFDerivAt).add (hb.hasFDerivAt.const_mul k)
  simp only [feasibilityResidual, feasibilityBarrier, cbfValue, lieF, lieG,
    ContinuousLinearMap.comp_apply]
  erw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, lieG, ContinuousLinearMap.comp_apply]
  ring

/-- Definition 4.3 with classical derivatives for both rows of (4.14).
Use ambient derivatives at points of X, including its boundary. No derivative
of the input signal or of the direct residual with respect to time is needed. -/
structure IsClassicalCandidateOn (S : ControlAffineSystem E U) (b : E → ℝ)
    (α : ℝ → ℝ) (lo : U) (αf : ℝ → ℝ) (X : Set E) (φ : E → U → ℝ) : Prop where
  algebraic : S.IsCandidateOn b α lo αf X φ
  output : ∀ x ∈ X, DifferentiableAt ℝ b x
  barrier : ∀ x ∈ X, DifferentiableAt ℝ (S.feasibilityBarrier b α lo) x

/-- Build the classical certificate from the terms of (4.12). The gain
only needs a derivative at the attained output values. -/
theorem IsCandidateOn.classical_of_differentiable {φ : E → U → ℝ}
    (h : S.IsCandidateOn b α lo αf X φ)
    (hb : ∀ x ∈ X, DifferentiableAt ℝ b x)
    (hf : ∀ x ∈ X, DifferentiableAt ℝ (S.lieF b) x)
    (hg : ∀ x ∈ X, DifferentiableAt ℝ (fun z ↦ S.lieG b z lo) x)
    (ha : ∀ x ∈ X, DifferentiableAt ℝ α (b x)) :
    S.IsClassicalCandidateOn b α lo αf X φ := by
  refine ⟨h, hb, fun x hx ↦ ?_⟩
  exact ((hf x hx).add (hg x hx)).add ((ha x hx).comp x (hb x hx))

end SafeAutonomyCBF.ControlAffineSystem
