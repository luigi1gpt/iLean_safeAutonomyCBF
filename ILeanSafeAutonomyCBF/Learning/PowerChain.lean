module

public import ILeanSafeAutonomyCBF.Learning.PowerSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option linter.style.header false

/-! # A local differentiability test for the learned recursion (5.4)

Each drift derivative costs one order of smoothness. The last gain enters
only by evaluation. The bounds on its exponent do not justify differentiating
previous levels. The lower input terms are checked independently.
-/

@[expose] public noncomputable section

open Set
open scoped ENat

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace ControlAffineSystem

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m : ℕ} {y : ℝ × E}

/-- Pointwise smoothness at the exact recursive arguments suffices.
At level i below the last row, m − i derivatives remain available. -/
theorem hocbfPsi_contDiffAt
    (hb : ContDiffAt ℝ m b y) (hf : ContDiffAt ℝ (m - 1 : ℕ) S.timeDrift y)
    (hg : ∀ l, l + 1 < m → ContDiffAt ℝ (m - (l + 1) : ℕ) (α l) (S.hocbfPsi b α l y))
    {i : ℕ} (hi : i < m) :
    ContDiffAt ℝ (m - i : ℕ) (S.hocbfPsi b α i) y := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    have hp := ih (by omega)
    have hl : (↑(m - (i + 1)) : WithTop ℕ∞) + 1 ≤ ↑(m - i) := by
      exact_mod_cast (show m - (i + 1) + 1 ≤ m - i by omega)
    have hd : ContDiffAt ℝ (m - (i + 1) : ℕ) S.timeDrift y :=
      hf.of_le (by exact_mod_cast (show m - (i + 1) ≤ m - 1 by omega))
    have hψ : ContDiffAt ℝ (m - (i + 1) : ℕ) (S.hocbfPsi b α i) y :=
      hp.of_le (by exact_mod_cast (show m - (i + 1) ≤ m - i by omega))
    rw [hocbfPsi_succ]
    exact ((hp.fderiv_right hl).clm_apply (contDiffAt_const.prodMk hd)).add
      ((hg i hi).comp y hψ)

end ControlAffineSystem

namespace Learning.Online

variable {P J : Type*} {O : Online P E U J} {θ : P} {r : Trial E U}

/-- An explicit local test for each differentiated gain. At a zero level,
use a sufficiently large exponent or an odd natural exponent. -/
def PowerCondition (O : Online P E U J) (θ : P) (j : J) (y : ℝ × E) : Prop :=
  ∀ i, i + 1 < O.order (O.kind j) →
    O.S.hocbfPsi (O.b j) (O.gain θ j) i y ≠ 0 ∨
    ((O.order (O.kind j) - (i + 1) : ℕ) : ℝ) < O.exponent θ (O.kind j) i ∨
    ∃ n : ℕ, Odd n ∧ O.exponent θ (O.kind j) i = (n : ℝ)

/-- This test can also be used on a restricted region with exponents below
one. It makes no assertion about the training domain or a trajectory. -/
theorem PowerCondition.differentiableAt {j : J} {y : ℝ × E} (hg : O.PowerCondition θ j y)
    (hb : ContDiffAt ℝ (O.order (O.kind j)) (O.b j) y)
    (hf : ContDiffAt ℝ (O.order (O.kind j) - 1 : ℕ) O.S.timeDrift y)
    {i : ℕ} (hi : i < O.order (O.kind j)) :
    DifferentiableAt ℝ (O.S.hocbfPsi (O.b j) (O.gain θ j) i) y := by
  apply (ControlAffineSystem.hocbfPsi_contDiffAt hb hf
    (α := O.gain θ j) (fun l hl ↦ contDiffAt_powerGain (hg l hl)) hi).differentiableAt
  exact_mod_cast (Nat.sub_pos_of_lt hi).ne'

/-- With at most two derivatives, a differentiated gain needs only one.
The endpoint q = 1 is covered by the odd-power branch. -/
theorem Valid.powerCondition_of_le_two (hv : O.Valid θ) {j : J} (hm : O.order (O.kind j) ≤ 2)
    (y : ℝ × E) : O.PowerCondition θ j y := by
  intro i hi
  rcases (hv (O.kind j) i (by omega)).2.eq_or_lt with h | h
  · exact .inr (.inr ⟨1, odd_one, by simpa using h.symm⟩)
  · exact .inr (.inl (lt_of_le_of_lt (by exact_mod_cast
      (show O.order (O.kind j) - (i + 1) ≤ 1 by omega)) h))

/-- Check power regularity only on the actual graph. The required
nonnegative scales follow from Valid, but can also be proved separately. -/
theorem regular_of_power
    (hs : ∀ j i, i < O.order (O.kind j) → 0 ≤ O.scale θ (O.kind j) i)
    (hb : ∀ j, ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
      ContDiffAt ℝ (O.order (O.kind j)) (O.b j) (t, r.x t))
    (hf : ∀ j, ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
      ContDiffAt ℝ (O.order (O.kind j) - 1 : ℕ) O.S.timeDrift (t, r.x t))
    (hg : ∀ j, ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps), O.PowerCondition θ j (t, r.x t))
    (hl : ∀ j i, i + 1 < O.order (O.kind j) → ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
      O.S.timeLieG (O.S.hocbfPsi (O.b j) (O.gain θ j) i) (t, r.x t) = 0) :
    O.Regular θ r :=
  ⟨hs, fun j _ hi t ht ↦ (hg j t ht).differentiableAt (hb j t ht) (hf j t ht) hi, hl⟩

/-- On the search domain the extra exponent checks are automatic up to
order two. The drift, output and lower input rows still need justification. -/
theorem Valid.regular_of_le_two (hv : O.Valid θ) (hm : ∀ j, O.order (O.kind j) ≤ 2)
    (hb : ∀ j, ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
      ContDiffAt ℝ (O.order (O.kind j)) (O.b j) (t, r.x t))
    (hf : ∀ j, ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
      ContDiffAt ℝ (O.order (O.kind j) - 1 : ℕ) O.S.timeDrift (t, r.x t))
    (hl : ∀ j i, i + 1 < O.order (O.kind j) → ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
      O.S.timeLieG (O.S.hocbfPsi (O.b j) (O.gain θ j) i) (t, r.x t) = 0) :
    O.Regular θ r :=
  regular_of_power (fun _ _ hi ↦ (hv _ _ hi).1.le) hb hf
    (fun j _ _ ↦ hv.powerCondition_of_le_two (hm j) _) hl

end Learning.Online
end SafeAutonomyCBF
