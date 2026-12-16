module

public import ILeanSafeAutonomyCBF.Dynamics.TotalDerivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

set_option linter.style.header false

/-!
# Relative degree of a state output (Definition 3.1)

For (2.11), the first explicit input coefficient in the derivative chain is
a nonzero linear map on the ambient input space. This is a structural property,
independent of the admissible input set. The certificate is uniform on a
specified nonempty set. To identify higher derivatives of an actual output
we require the whole trajectory segment to stay in that set.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The zeroth drift iterate is the output itself. -/
def iteratedLieF (S : ControlAffineSystem E U) (b : E → ℝ) : ℕ → E → ℝ
  | 0 => b
  | i + 1 => S.lieF (iteratedLieF S b i)

variable {S : ControlAffineSystem E U} {b : E → ℝ} {D D' : Set E} {m n i : ℕ}

/-- Start the drift recursion without differentiating. -/
@[simp] theorem iteratedLieF_zero : S.iteratedLieF b 0 = b := rfl

/-- Each new drift iterate takes one Lie derivative of its predecessor. -/
theorem iteratedLieF_succ : S.iteratedLieF b (i + 1) = S.lieF (S.iteratedLieF b i) := rfl

/-- Definition 3.1, with ambient differentiability at every evaluated state.
The output and the first `m - 1` drift iterates must be differentiable. In
particular, default values of `fderiv` at singular points cannot certify a row. -/
structure HasRelativeDegreeOn (S : ControlAffineSystem E U) (b : E → ℝ)
    (D : Set E) (m : ℕ) : Prop where
  nonempty : D.Nonempty
  pos : 0 < m
  smooth : ∀ i < m, ∀ z ∈ D, DifferentiableAt ℝ (S.iteratedLieF b i) z
  lower : ∀ i, i + 1 < m → ∀ z ∈ D, S.lieG (S.iteratedLieF b i) z = 0
  leading : ∀ z ∈ D, S.lieG (S.iteratedLieF b (m - 1)) z ≠ 0

/-- A nonzero input row is equivalent to nonconstant dependence of the affine
expression on the input. The witnesses need not belong to `S.inputs`. -/
theorem lieG_ne_zero_iff_exists_inputs {z : E} :
    S.lieG b z ≠ 0 ↔ ∃ u v : U,
      S.lieF b z + S.lieG b z u ≠ S.lieF b z + S.lieG b z v := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := not_forall.mp (fun he ↦ h (ContinuousLinearMap.ext he))
    exact ⟨u, 0, by simpa using hu⟩
  · rintro ⟨u, v, h⟩ he
    simp [he] at h

/-- Degree one means the first input row is nowhere zero on the specified set. -/
theorem hasRelativeDegreeOn_one_iff :
    S.HasRelativeDegreeOn b D 1 ↔ D.Nonempty ∧
      (∀ z ∈ D, DifferentiableAt ℝ b z) ∧ ∀ z ∈ D, S.lieG b z ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.nonempty, h.smooth 0 zero_lt_one, h.leading⟩
  · rintro ⟨hne, hd, hg⟩
    refine ⟨hne, zero_lt_one, ?_, ?_, hg⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact hd
    · intro i hi
      omega

namespace HasRelativeDegreeOn

/-- A relative degree certificate restricts to any nonempty subset. -/
theorem mono (h : S.HasRelativeDegreeOn b D m) (hsub : D' ⊆ D) (hne : D'.Nonempty) :
    S.HasRelativeDegreeOn b D' m :=
  ⟨hne, h.pos, fun i hi z hz ↦ h.smooth i hi z (hsub hz),
    fun i hi z hz ↦ h.lower i hi z (hsub hz), fun z hz ↦ h.leading z (hsub hz)⟩

/-- Among the first `m` derivatives exactly the last row is nonzero at each state. -/
theorem input_ne_zero_iff (h : S.HasRelativeDegreeOn b D m) {z : E}
    (hz : z ∈ D) (hi : i < m) :
    S.lieG (S.iteratedLieF b i) z ≠ 0 ↔ i + 1 = m := by
  constructor
  · intro hne
    exact le_antisymm hi (le_of_not_gt fun hlt ↦ hne (h.lower i hlt z hz))
  · intro he
    rw [show i = m - 1 by omega]
    exact h.leading z hz

/-- Uniform degrees on intersecting sets must agree. -/
theorem unique_of_mem (h : S.HasRelativeDegreeOn b D m) (h' : S.HasRelativeDegreeOn b D' n)
    {z : E} (hz : z ∈ D) (hz' : z ∈ D') : m = n := by
  have hm := h.pos
  have hn := h'.pos
  rcases lt_trichotomy m n with hlt | he | hgt
  · exact False.elim (h.leading z hz (h'.lower (m - 1) (by omega) z hz'))
  · exact he
  · exact False.elim (h'.leading z hz' (h.lower (n - 1) (by omega) z hz))

/-- The degree on a given nonempty set is unique. -/
theorem unique (h : S.HasRelativeDegreeOn b D m) (h' : S.HasRelativeDegreeOn b D n) :
    m = n := by
  obtain ⟨z, hz⟩ := h.nonempty
  exact h.unique_of_mem h' hz hz

variable {k : ℝ × E → U} {x : ℝ → E} {T : Set ℝ} {t : ℝ}

/-- Below the first active row the derivative is the next drift iterate. -/
theorem hasDerivWithinAt_lower (h : S.HasRelativeDegreeOn b D m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T) (hD : x t ∈ D)
    (hi : i + 1 < m) :
    HasDerivWithinAt (S.iteratedLieF b i ∘ x) (S.iteratedLieF b (i + 1) (x t)) T t := by
  have hd := hasDerivWithinAt_output hx ht (h.smooth i (by omega) _ hD)
  rw [h.lower i hi _ hD, zero_apply, add_zero] at hd
  exact hd

/-- Differentiate the last drift iterate along a solution, retaining the actual input. -/
theorem hasDerivWithinAt_leading (h : S.HasRelativeDegreeOn b D m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (ht : t ∈ T) (hD : x t ∈ D) :
    HasDerivWithinAt (S.iteratedLieF b (m - 1) ∘ x)
      (S.iteratedLieF b m (x t) + S.lieG (S.iteratedLieF b (m - 1)) (x t) (k (t, x t))) T t := by
  have hm := h.pos
  have hd := hasDerivWithinAt_output hx ht (h.smooth (m - 1) (by omega) _ hD)
  rwa [← iteratedLieF_succ, Nat.sub_add_cancel hm] at hd

/-- Identify actual output derivatives below order `m` on a trajectory in `D`.
The time set must have unique derivatives to use Mathlib's derivative operator. -/
theorem iteratedDerivWithin_eq (h : S.HasRelativeDegreeOn b D m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (hD : MapsTo x T D)
    (hT : UniqueDiffOn ℝ T) (hi : i < m) :
    EqOn (iteratedDerivWithin i (b ∘ x) T) (S.iteratedLieF b i ∘ x) T := by
  induction i with
  | zero =>
    rw [iteratedDerivWithin_zero, iteratedLieF_zero]
    exact fun _ _ ↦ rfl
  | succ i ih =>
    have he := ih (by omega)
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hs)]
    exact (h.hasDerivWithinAt_lower hx hs (hD hs) hi).derivWithin (hT s hs)

/-- The `m`-th output derivative explicitly contains the control for the first
time. No derivatives of the controller, or higher derivatives of the solution,
are assumed. A certificate at an isolated state alone does not suffice. -/
theorem iteratedDerivWithin_leading (h : S.HasRelativeDegreeOn b D m)
    (hx : IsSolutionOn (S.closedLoop k) x T) (hD : MapsTo x T D)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin m (b ∘ x) T t =
      S.iteratedLieF b m (x t) + S.lieG (S.iteratedLieF b (m - 1)) (x t) (k (t, x t)) := by
  have hm := h.pos
  have he := h.iteratedDerivWithin_eq hx hD hT (show m - 1 < m by omega)
  have hd := h.hasDerivWithinAt_leading hx ht (hD ht)
  have hlast := (hd.congr he (he ht)).derivWithin (hT t ht)
  rwa [← iteratedDerivWithin_succ, Nat.sub_add_cancel hm] at hlast

end HasRelativeDegreeOn

end SafeAutonomyCBF.ControlAffineSystem
