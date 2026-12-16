module

public import ILeanSafeAutonomyCBF.Foundations.Comparison

set_option linter.style.header false

/-! # Preservation of nonnegativity along a finite scalar chain

In (3.3), `y i` represents ψᵢ along the trajectory and `α i` denotes
the gain with book index i + 1. The last output `y m` needs no derivative.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {m : ℕ} {a b : ℝ} {y α : ℕ → ℝ → ℝ}

/-- It suffices to check the top inequality wherever the preceding level is
negative. This condition looks outside the safe intersection in (3.5). -/
theorem hobf_chain_nonneg_of_top_on_neg
    (hd : ∀ i < m, ∀ t ∈ Icc a b,
      HasDerivWithinAt (y i) (y (i + 1) t - α i (y i t)) (Icc a b) t)
    (hinit : ∀ i < m, 0 ≤ y i a)
    (hsign : ∀ i < m, ∀ t ∈ Icc a b, y i t < 0 → α i (y i t) ≤ 0)
    (htop : ∀ t ∈ Icc a b, y (m - 1) t < 0 → 0 ≤ y m t) :
    ∀ i < m, ∀ t ∈ Icc a b, 0 ≤ y i t := by
  intro i hi
  have hlast : m - 1 < m := by omega
  have hle : i ≤ m - 1 := by omega
  clear hi
  induction hle using Nat.decreasingInduction with
  | self =>
    refine nonneg_of_forcing_nonneg_on_neg (hd _ hlast) (hinit _ hlast) (hsign _ hlast) ?_
    rwa [Nat.sub_add_cancel (show 1 ≤ m by omega)]
  | of_succ j hj ih =>
    have hlt := lt_trans hj hlast
    exact nonneg_of_forcing_nonneg_on_neg (hd j hlt) (hinit j hlt) (hsign j hlt)
      (fun t ht _ ↦ ih t ht)

/-- If the last output is nonnegative on the whole interval, each lower
level that starts nonnegative stays nonnegative, provided all intermediate
levels also start nonnegative and the gains have the required signs. -/
theorem hobf_chain_nonneg
    (hd : ∀ i < m, ∀ t ∈ Icc a b,
      HasDerivWithinAt (y i) (y (i + 1) t - α i (y i t)) (Icc a b) t)
    (hinit : ∀ i < m, 0 ≤ y i a)
    (hsign : ∀ i < m, ∀ t ∈ Icc a b, y i t < 0 → α i (y i t) ≤ 0)
    (htop : ∀ t ∈ Icc a b, 0 ≤ y m t) :
    ∀ i < m, ∀ t ∈ Icc a b, 0 ≤ y i t :=
  hobf_chain_nonneg_of_top_on_neg hd hinit hsign fun t ht _ ↦ htop t ht

end SafeAutonomyCBF
