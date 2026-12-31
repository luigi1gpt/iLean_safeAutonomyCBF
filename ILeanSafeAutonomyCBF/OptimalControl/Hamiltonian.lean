module

public import ILeanSafeAutonomyCBF.OptimalControl.Reference
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-! # Linear planning and classical normal extremals (§8.2.1)

The costate is a covector, so transposes in the book become precomposition.
The extremal equations concern the reduced Hamiltonian, with the multiplier of
the running cost normalized to one. They do not assert feasibility, inactivity,
optimality, or existence of multipliers for a state-constrained arc.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)
  (A : E →L[ℝ] E) (B : U →L[ℝ] E)

/-- The nominal planning dynamics (8.9) agree with this problem's field. -/
def LinearModel : Prop :=
  (∀ x, P.sys.f x = A x) ∧ (∀ x, P.sys.g x = B)

/-- All inequality rows of (8.10) have strictly negative residuals. -/
def Inactive (x : E) (u : U) : Prop :=
  (∀ i, P.box.lower i < P.box.coord i u ∧ P.box.coord i u < P.box.upper i) ∧
  (∀ i, P.states.lower i < P.states.coord i x ∧ P.states.coord i x < P.states.upper i) ∧
  ∀ j, 0 < P.b j x

/-- Reduced Hamiltonian (8.11). The explicit time variable is retained. -/
def hamiltonian (β t : ℝ) (x : E) (u : U) (l : E →L[ℝ] ℝ) : ℝ :=
  P.C x u t + l (A x + B u) + β

/-- (8.12)–(8.14) for a hard, fixed target with no terminal cost.
The derivative of x ↦ x − target is the identity, hence l(T) = ν.
These equations use closed-interval derivatives for the costate. -/
structure Extremal (β : ℝ) (p : Plan E U) (l : ℝ → E →L[ℝ] ℝ) (ν : E →L[ℝ] ℝ) : Prop where
  adjoint : ∀ t ∈ Icc P.t₀ p.T, ∃ q : E →L[ℝ] ℝ,
    HasFDerivAt (fun x ↦ P.hamiltonian A B β t x (p.u t) (l t)) q (p.x t) ∧
    HasDerivWithinAt l (-q) (Icc P.t₀ p.T) t
  stationary : ∀ t ∈ Icc P.t₀ p.T,
    HasFDerivAt (fun u ↦ P.hamiltonian A B β t (p.x t) u (l t)) (0 : U →L[ℝ] ℝ) (p.u t)
  transversality : P.hamiltonian A B β p.T (p.x p.T) (p.u p.T) (l p.T) = 0
  terminalCostate : l p.T = ν

/-- Identify a scalar with the covector acting by multiplication. -/
def price (c : ℝ) : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ

variable {P A B} {x : E} {u : U} {t β : ℝ} {l : ℝ → E →L[ℝ] ℝ}
  {ν : E →L[ℝ] ℝ} {p : Plan E U}

/-- A solution test for (8.9), obtained by substituting the linear model. -/
theorem LinearModel.solution_iff (h : P.LinearModel A B) (p : Plan E U) :
    IsSolutionOn (P.sys.closedLoop fun q ↦ p.u q.1) p.x (Icc P.t₀ p.T) ↔
      ∀ t ∈ Icc P.t₀ p.T, HasDerivWithinAt p.x (A (p.x t) + B (p.u t))
        (Icc P.t₀ p.T) t := by
  simp only [IsSolutionOn, ControlAffineSystem.closedLoop, h.1, h.2]

/-- The state differential of (8.11) at fixed time, input and costate. -/
theorem hamiltonian_state (A : E →L[ℝ] E) (B : U →L[ℝ] E) (β : ℝ) (v : E →L[ℝ] ℝ)
    {q : E →L[ℝ] ℝ} (hx : HasFDerivAt (fun y ↦ P.C y u t) q x) :
    HasFDerivAt (fun y ↦ P.hamiltonian A B β t y u v) (q + v.comp A) x := by
  simp only [hamiltonian, map_add]
  exact (hx.fun_add ((v.comp A).hasFDerivAt.add_const (v (B u)))).add_const β

/-- The input differential of (8.11) at fixed time, state and costate. -/
theorem hamiltonian_input (A : E →L[ℝ] E) (B : U →L[ℝ] E) (β : ℝ) (v : E →L[ℝ] ℝ)
    {r : U →L[ℝ] ℝ} (hu : HasFDerivAt (fun w ↦ P.C x w t) r u) :
    HasFDerivAt (fun w ↦ P.hamiltonian A B β t x w v) (r + v.comp B) u := by
  simp only [hamiltonian, map_add]
  exact (hu.fun_add ((v.comp B).hasFDerivAt.const_add (v (A x)))).add_const β

/-- Given actual partial derivatives, both directions of the expansion
(8.12)–(8.14) follow from uniqueness of the Fréchet differential. -/
theorem extremal_iff {cx : ℝ → E →L[ℝ] ℝ} {cu : ℝ → U →L[ℝ] ℝ}
    (hx : ∀ t ∈ Icc P.t₀ p.T, HasFDerivAt (fun x ↦ P.C x (p.u t) t) (cx t) (p.x t))
    (hu : ∀ t ∈ Icc P.t₀ p.T, HasFDerivAt (fun u ↦ P.C (p.x t) u t) (cu t) (p.u t)) :
    P.Extremal A B β p l ν ↔
      (∀ t ∈ Icc P.t₀ p.T, HasDerivWithinAt l (-(cx t + (l t).comp A)) (Icc P.t₀ p.T) t) ∧
      (∀ t ∈ Icc P.t₀ p.T, cu t + (l t).comp B = 0) ∧
      P.hamiltonian A B β p.T (p.x p.T) (p.u p.T) (l p.T) = 0 ∧ l p.T = ν := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, h.transversality, h.terminalCostate⟩
    · obtain ⟨q, hd, hl⟩ := h.adjoint t ht
      rwa [hd.unique (hamiltonian_state A B β (l t) (hx t ht))] at hl
    · exact (hamiltonian_input A B β (l t) (hu t ht)).unique (h.stationary t ht)
  rintro ⟨had, hst, hT, hν⟩
  refine ⟨fun t ht ↦ ⟨_, hamiltonian_state A B β (l t) (hx t ht), had t ht⟩, ?_, hT, hν⟩
  intro t ht
  simpa only [hst t ht] using hamiltonian_input A B β (l t) (hu t ht)

/-- For the scalar integrator and state-independent costs along the process,
a constant costate gives a concrete sufficient test for all four equations. -/
theorem integrator_extremal {P : FreeOCP ℝ ℝ ι κ σ} {p : Plan ℝ ℝ} {β c : ℝ}
    (hx : ∀ t ∈ Icc P.t₀ p.T, HasDerivAt (fun x ↦ P.C x (p.u t) t) 0 (p.x t))
    (hu : ∀ t ∈ Icc P.t₀ p.T, HasDerivAt (fun u ↦ P.C (p.x t) u t) (-c) (p.u t))
    (ht : P.C (p.x p.T) (p.u p.T) p.T + c * p.u p.T + β = 0) :
    P.Extremal 0 (ContinuousLinearMap.id ℝ ℝ) β p (fun _ ↦ price c) (price c) := by
  refine ⟨fun t h ↦ ⟨0, ?_, ?_⟩, fun t h ↦ ?_, ?_, rfl⟩
  · simpa [hamiltonian, price] using ((hx t h).add_const (c * p.u t) |>.add_const β).hasFDerivAt
  · rw [neg_zero]
    exact (hasDerivAt_const t (price c)).hasDerivWithinAt
  · have h0 := ((hu t h).fun_add ((hasDerivAt_id' (p.u t)).const_mul c)).add_const β
    simpa [hamiltonian, price] using h0.hasFDerivAt
  · simpa [hamiltonian, price] using ht

end SafeAutonomyCBF.FreeOCP
