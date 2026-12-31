module

public import ILeanSafeAutonomyCBF.HOCBF.Basic
import ILeanSafeAutonomyCBF.Foundations.Nonnegative

set_option linter.style.header false

/-! # Additive disturbances in a high order barrier chain

Along (8.7) each derivative in (8.24)–(8.26) acquires its own disturbance
projection. The nominal chain remains usable when all lower projections
are nonnegative. The last projection can be handled by a norm bound.
Input limits and existence of a trajectory are separate questions.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A closed ball includes zero and both signs of every admissible disturbance.
The operator norm need not be attained, even in the necessity direction. -/
theorem margin_iff_forall_add_nonneg {L : E →L[ℝ] ℝ} {M r : ℝ} (hM : 0 ≤ M) :
    ‖L‖ * M ≤ r ↔ ∀ z : E, ‖z‖ ≤ M → 0 ≤ r + L z := by
  constructor
  · intro h z hz
    have ha := (L.le_opNorm z).trans ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans h)
    rw [Real.norm_eq_abs, abs_le] at ha
    exact neg_le_iff_add_nonneg'.mp ha.1
  · intro h
    have hr : 0 ≤ r := by simpa using h 0 (by simpa using hM)
    rcases hM.eq_or_lt with h0 | hp
    · simpa [← h0] using hr
    rw [← le_div_iff₀ hp]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hr hp.le) ?_
    intro z hz
    have hs : ‖M • z‖ ≤ M := by rw [norm_smul, Real.norm_of_nonneg hp.le, hz, mul_one]
    have ha : ‖L (M • z)‖ ≤ r := by
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨neg_le_iff_add_nonneg'.mpr (h _ hs), ?_⟩
      have hn := h (-(M • z)) (by rwa [norm_neg])
      rwa [map_neg, ← sub_eq_add_neg, sub_nonneg] at hn
    rw [map_smul, norm_smul, Real.norm_of_nonneg hp.le, mul_comm] at ha
    exact (le_div_iff₀ hp).mpr ha

/-- State derivative of the nominal level at a fixed time. -/
def hocbfGradient (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (i : ℕ) (p : ℝ × E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z ↦ S.hocbfPsi b α i (p.1, z)) p.2

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {i m : ℕ} {a d : ℝ} {x w : ℝ → E} {k : ℝ × E → U}

/-- At each level only the state part of its derivative acts on the disturbance. -/
theorem hocbf_totalDerivative_disturbed (k : ℝ × E → U) (w : ℝ → E) {p : ℝ × E}
    (hd : DifferentiableAt ℝ (S.hocbfPsi b α i) p) :
    totalDerivative (fun q ↦ S.closedLoop k q + w q.1) (S.hocbfPsi b α i) p +
      α i (S.hocbfPsi b α i p) =
      S.hocbfPsi b α (i + 1) p + S.timeLieG (S.hocbfPsi b α i) p (k p) +
        S.hocbfGradient b α i p (w p.1) := by
  have he : totalDerivative (fun q ↦ S.closedLoop k q + w q.1) (S.hocbfPsi b α i) p =
      totalDerivative (S.closedLoop k) (S.hocbfPsi b α i) p +
        S.hocbfGradient b α i p (w p.1) := by
    rw [totalDerivative_eq _ hd, totalDerivative_eq _ hd, map_add, ← add_assoc]
    rfl
  rw [he, totalDerivative_closedLoop k hd, add_right_comm, add_right_comm
    (totalDerivative S.timeDrift _ _), hocbfPsi_succ]

/-- Descend from the corrected last row on the actual trajectory. A nonnegative
lower projection can help the comparison even when it does not vanish. -/
theorem hocbf_mem_on_disturbed
    (hx : IsSolutionOn (fun q ↦ S.closedLoop k q + w q.1) x (Icc a d))
    (ha : x a ∈ S.hocbfRegion b α m a)
    (hreg : ∀ i < m, ∀ t ∈ Icc a d, DifferentiableAt ℝ (S.hocbfPsi b α i) (t, x t))
    (hlow : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, S.timeLieG (S.hocbfPsi b α i) (t, x t) = 0)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hproj : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, 0 ≤ S.hocbfGradient b α i (t, x t) (w t))
    (hu : ∀ t ∈ Icc a d, 0 ≤ S.hocbfValue b α m (t, x t) (k (t, x t)) +
      S.hocbfGradient b α (m - 1) (t, x t) (w t)) :
    ∀ t ∈ Icc a d, x t ∈ S.hocbfRegion b α m t := by
  let y := fun i s ↦ S.hocbfPsi b α i (s, x s)
  let v := fun i s ↦ totalDerivative (fun q ↦ S.closedLoop k q + w q.1)
    (S.hocbfPsi b α i) (s, x s)
  have compare (i : ℕ) (hi : i < m) (hr : ∀ t ∈ Icc a d, 0 ≤ v i t + α i (y i t)) :
      ∀ t ∈ Icc a d, 0 ≤ y i t := by
    refine nonneg_of_deriv_nonneg_of_neg_on (dy := v i) (mem_hocbfRegion_iff.mp ha i hi)
      (fun t ht ↦ hx.hasDerivWithinAt_totalDerivative ht (hreg i hi t ht)) ?_
    exact fun t ht hn ↦ (hr t ht).trans (add_le_of_nonpos_right (hsign i hi _ hn))
  have levels : ∀ i < m, ∀ t ∈ Icc a d, 0 ≤ y i t := by
    intro i hi
    have hlast : m - 1 < m := by omega
    have hle : i ≤ m - 1 := by omega
    clear hi
    induction hle using Nat.decreasingInduction with
    | self =>
      apply compare _ hlast
      intro t ht
      dsimp only [v, y]
      rw [hocbf_totalDerivative_disturbed k w (hreg _ hlast t ht),
        Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact hu t ht
    | of_succ j hj ih =>
      apply compare _ (hj.trans hlast)
      intro t ht
      dsimp only [v, y]
      rw [hocbf_totalDerivative_disturbed k w (hreg _ (hj.trans hlast) t ht),
        hlow j (by omega) t ht, zero_apply, add_zero]
      exact add_nonneg (ih t ht) (hproj j (by omega) t ht)
  exact fun t ht ↦ mem_hocbfRegion_iff.mpr fun i hi ↦ levels i hi t ht

/-- A time-dependent robust margin at the last level, together with the lower
projection tests. In order one both lower-level tests are vacuous. -/
theorem hocbf_mem_on_disturbed_of_norm {M : ℝ → ℝ}
    (hx : IsSolutionOn (fun q ↦ S.closedLoop k q + w q.1) x (Icc a d))
    (ha : x a ∈ S.hocbfRegion b α m a)
    (hreg : ∀ i < m, ∀ t ∈ Icc a d, DifferentiableAt ℝ (S.hocbfPsi b α i) (t, x t))
    (hlow : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, S.timeLieG (S.hocbfPsi b α i) (t, x t) = 0)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hproj : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, 0 ≤ S.hocbfGradient b α i (t, x t) (w t))
    (hw : ∀ t ∈ Icc a d, ‖w t‖ ≤ M t)
    (hu : ∀ t ∈ Icc a d, ‖S.hocbfGradient b α (m - 1) (t, x t)‖ * M t ≤
      S.hocbfValue b α m (t, x t) (k (t, x t))) :
    ∀ t ∈ Icc a d, x t ∈ S.hocbfRegion b α m t := by
  refine hocbf_mem_on_disturbed hx ha hreg hlow hsign hproj ?_
  intro t ht
  exact (margin_iff_forall_add_nonneg ((norm_nonneg _).trans (hw t ht))).mp
    (hu t ht) _ (hw t ht)

end SafeAutonomyCBF.ControlAffineSystem
