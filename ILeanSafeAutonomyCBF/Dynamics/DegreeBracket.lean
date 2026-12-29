module

public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
public import Mathlib.Analysis.Calculus.VectorField

set_option linter.style.header false

/-!
# A nonzero output differential from local relative degree

Repeatedly bracket a fixed input direction with the drift, placing the
drift on the right. Each step uses a lower input coefficient that vanishes
on a neighborhood, not only at the point under consideration.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b : E → ℝ} {D : Set E} {x : E} {m i j : ℕ}

/-- The bracket order fixes the sign in the coefficient identity. -/
def inputBracket (S : ControlAffineSystem E U) (u : U) : ℕ → E → E
  | 0 => fun z ↦ S.g z u
  | j + 1 => VectorField.lieBracket ℝ (inputBracket S u j) S.f

private theorem drift_smooth (hf : ContDiffAt ℝ m S.f x) (hb : ContDiffAt ℝ m b x)
    (hi : i < m) : ContDiffAt ℝ (m - i : ℕ) (S.iteratedLieF b i) x := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    have hl : (↑(m - (i + 1)) : WithTop ℕ∞) + 1 ≤ ↑(m - i) := by
      exact_mod_cast (show m - (i + 1) + 1 ≤ m - i by omega)
    exact ((ih (by omega)).fderiv_right hl).clm_apply
      (hf.of_le (by exact_mod_cast Nat.sub_le m (i + 1)))

private theorem bracket_smooth (hf : ContDiffAt ℝ m S.f x) (hg : ContDiffAt ℝ m S.g x)
    (u : U) (hj : j < m) : ContDiffAt ℝ (m - j : ℕ) (S.inputBracket u j) x := by
  induction j with
  | zero =>
    simp only [inputBracket, Nat.sub_zero]
    exact hg.clm_apply contDiffAt_const
  | succ j ih =>
    exact (ih (by omega)).lieBracket_vectorField
      (hf.of_le (by exact_mod_cast Nat.sub_le m j))
      (by exact_mod_cast (show m - (j + 1) + 1 ≤ m - j by omega))

/-- Transfer j differentiations from the output to an input vector field.
The lower rows vanish locally because x is interior to the degree domain. -/
theorem HasRelativeDegreeOn.bracket_identity (h : S.HasRelativeDegreeOn b D m)
    (hx : x ∈ interior D) (hb : ContDiffAt ℝ m b x)
    (hf : ContDiffAt ℝ m S.f x) (hg : ContDiffAt ℝ m S.g x)
    (u : U) (hij : i + j < m) :
    fderiv ℝ (S.iteratedLieF b i) x (S.inputBracket u j x) =
      S.lieG (S.iteratedLieF b (i + j)) x u := by
  induction j generalizing i x with
  | zero => rfl
  | succ j ih =>
    have h₀ : (fun y ↦ fderiv ℝ (S.iteratedLieF b i) y (S.inputBracket u j y)) =ᶠ[𝓝 x]
        Function.const E (0 : ℝ) := by
      filter_upwards [isOpen_interior.mem_nhds hx, hb.eventually (by simp),
        hf.eventually (by simp), hg.eventually (by simp)] with y hy hby hfy hgy
      rw [ih hy hby hfy hgy (by omega), h.lower _ (by omega) _ (interior_subset hy)]
      rfl
    have hb' : ContDiffAt ℝ 2 (S.iteratedLieF b i) x :=
      (drift_smooth hf hb (by omega : i < m)).of_le
        (by exact_mod_cast (show 2 ≤ m - i by omega))
    have hv : DifferentiableAt ℝ (S.inputBracket u j) x :=
      (bracket_smooth hf hg u (by omega : j < m)).differentiableAt
        (by exact_mod_cast (show m - j ≠ 0 by omega))
    have hf' := hf.differentiableAt (by exact_mod_cast (show m ≠ 0 by omega))
    rw [inputBracket, VectorField.fderiv_apply_lieBracket hb' (by simp) hv hf',
      h₀.fderiv_eq, fderiv_const]
    simpa only [Pi.zero_apply, zero_apply, sub_zero,
      show i + (j + 1) = i + 1 + j by omega] using!
      ih hx hb hf hg (by omega : i + 1 + j < m)

/-- For a smooth affine system, relative degree in a neighborhood rules
out a critical point of the output, at any positive degree. -/
theorem HasRelativeDegreeOn.output_regular (h : S.HasRelativeDegreeOn b D m)
    (hx : x ∈ interior D) (hb : ContDiffAt ℝ m b x)
    (hf : ContDiffAt ℝ m S.f x) (hg : ContDiffAt ℝ m S.g x) :
    fderiv ℝ b x ≠ 0 := by
  intro he
  apply h.leading x (interior_subset hx)
  apply ContinuousLinearMap.ext
  intro u
  have hp := h.pos
  have hi := h.bracket_identity hx hb hf hg u (by omega : 0 + (m - 1) < m)
  simpa only [iteratedLieF_zero, he, zero_apply, zero_add] using hi.symm

end SafeAutonomyCBF.ControlAffineSystem
