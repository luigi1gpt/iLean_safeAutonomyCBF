module

public import ILeanSafeAutonomyCBF.HOCBF.Expansion
import Mathlib.Analysis.Normed.MulAction

set_option linter.style.header false

/-!
# Penalty weights in (4.1)

Index i scales the gain used to form level i + 1. The recursion is defined
for every real weight. A zero weight gives a useful algebraic row, but cannot
supply the class K field of a Chapter 3 certificate.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

/-- Equation (4.1), using the zero-based gain indexing of (3.3). -/
def penaltyGain (p : ℕ → ℝ) (α : ℕ → ℝ → ℝ) (i : ℕ) (r : ℝ) : ℝ :=
  p i * α i r

variable {p : ℕ → ℝ} {α : ℕ → ℝ → ℝ} {i m : ℕ}

/-- On a domain with two ordered points, a class K gain remains class K
after weighting exactly when the corresponding weight is strictly positive. -/
theorem ClassKOn.penaltyGain_iff {D : Set ℝ} {x y : ℝ} (h : ClassKOn (α i) D)
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y) :
    ClassKOn (penaltyGain p α i) D ↔ 0 < p i := by
  constructor
  · intro hw
    by_contra! hn
    exact (hw.increasing hx hy hxy).not_ge
      (mul_le_mul_of_nonpos_left (h.increasing hx hy hxy).le hn)
  · intro hp
    obtain ⟨L, hL⟩ := h.lipschitz
    exact ⟨⟨_, (lipschitzWith_smul (β := ℝ) (p i)).comp_lipschitzOnWith hL⟩,
      fun _ hx _ hy hxy ↦ mul_lt_mul_of_pos_left (h.increasing hx hy hxy) hp,
      by rw [penaltyGain, h.zero, mul_zero]⟩

namespace ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {c : E → ℝ}

/-- The weighted autonomous recursion reuses the lower levels of (3.8). -/
theorem autonomousPsi_penalty_succ (S : ControlAffineSystem E U) (c : E → ℝ)
    (p : ℕ → ℝ) (α : ℕ → ℝ → ℝ) (i : ℕ) (z : E) :
    S.autonomousPsi c (penaltyGain p α) (i + 1) z =
      S.lieF (S.autonomousPsi c (penaltyGain p α) i) z +
      p i * α i (S.autonomousPsi c (penaltyGain p α) i z) := rfl

/-- Even one zero weight used by the chain violates its gain requirement,
including the finite-domain alternative of Definition 3.3. -/
theorem not_hasHOCBFChain_of_zero_penalty {a : ℝ} (hi : i < m) (hp : p i = 0) :
    ¬ S.HasHOCBFChain b (penaltyGain p α) m a := by
  intro h
  rcases h.gain i hi with ⟨d, hd, _⟩ | ⟨hk, _⟩
  · obtain ⟨r, hr, hrd⟩ := exists_between hd.1
    have hlt := hd.2.increasing (left_mem_Ico.mpr hd.1) ⟨hr.le, hrd⟩ hr
    simp [penaltyGain, hp] at hlt
  · have hlt := hk.increasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
    simp [penaltyGain, hp] at hlt

/-- With all weights zero, every lower level is the corresponding raw
drift iterate. This identity also holds for time-dependent outputs. -/
theorem hocbfPsi_zero_penalty (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (i : ℕ) :
    S.hocbfPsi b (penaltyGain 0 α) i = S.iteratedTotalF b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hocbfPsi_succ, ih, iteratedTotalF_succ]
    simp [penaltyGain]

/-- The recursive input expression at zero weight, specialized to (4.1). -/
theorem hocbfValue_zero_penalty (S : ControlAffineSystem E U) (c : E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (t : ℝ) (x : E) (u : U) :
    S.hocbfValue (c ∘ Prod.snd) (penaltyGain 0 α) m (t, x) u =
      S.iteratedLieF c m x + S.lieG (S.iteratedLieF c (m - 1)) x u := by
  rw [hocbfValue, hocbfPsi_zero_penalty, hocbfPsi_zero_penalty,
    iteratedTotalF_autonomous, iteratedTotalF_autonomous]
  rfl

private theorem iteratedLieF_zero_function (S : ControlAffineSystem E U) (j : ℕ) :
    S.iteratedLieF (fun _ ↦ 0) j = fun _ ↦ 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedLieF_succ, ih]
    funext z
    simp [lieF]

/-- Every term of the printed correction in (3.8) vanishes at zero weight.
No interchange of derivatives or gain regularity is needed for this case. -/
theorem autonomousValue_zero_penalty (S : ControlAffineSystem E U) (c : E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (x : E) (u : U) :
    S.autonomousValue c (penaltyGain 0 α) m x u =
      S.iteratedLieF c m x + S.lieG (S.iteratedLieF c (m - 1)) x u := by
  simp [autonomousValue, Function.comp_def, penaltyGain, iteratedLieF_zero_function]

end ControlAffineSystem

end SafeAutonomyCBF
