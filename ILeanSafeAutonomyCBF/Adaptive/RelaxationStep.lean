module

public import ILeanSafeAutonomyCBF.Adaptive.RelaxationProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Feasibility of a fresh solve after one hold

A scalar margin compares the projected acceleration cap with the least
available acceleration along an actual path. Both may move during a hold.
The endpoint test permits a new decision and needs no optimality premise.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.RACBF.Gap

/-- Rate of the joint margin for constant gains, reserve and noise budgets.
The last argument is the rate of the least available acceleration. -/
def marginRate (k₁ k₂ j₁ j₂ db ds dr dq da : ℝ) :=
  (k₁ + k₂) * ds + k₁ * k₂ * db +
    (j₁ + j₂ - k₁ - k₂) * dq + (j₁ * j₂ - k₁ * k₂) * dr - da

theorem hasDerivWithinAt_margin (k₁ k₂ j₁ j₂ ra ρ σ : ℝ)
    {b s r q a : ℝ → ℝ} {db ds dr dq da t : ℝ} {I : Set ℝ}
    (hb : HasDerivWithinAt b db I t) (hs : HasDerivWithinAt s ds I t)
    (hr : HasDerivWithinAt r dr I t) (hq : HasDerivWithinAt q dq I t)
    (ha : HasDerivWithinAt a da I t) :
    HasDerivWithinAt (fun τ ↦ cap k₁ k₂ j₁ j₂ ra ρ σ (b τ) (s τ) (r τ) (q τ) - a τ)
      (marginRate k₁ k₂ j₁ j₂ db ds dr dq da) I t :=
  (((((((hs.sub_const ρ).const_mul (k₁ + k₂)).add
    (hb.const_mul (k₁ * k₂))).sub_const σ).sub_const (j₁ * j₂ * ra)).add
    (hq.const_mul (j₁ + j₂ - k₁ - k₂))).add (hr.const_mul (j₁ * j₂ - k₁ * k₂))).sub ha

variable {m dm : ℝ → ℝ} {T c t : ℝ}

/-- The estimate also applies at the closed right endpoint. -/
theorem margin_upper (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt m (dm s) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, dm s ≤ c) (ht : t ∈ Icc 0 T) : m t ≤ m 0 + c * t := by
  rcases ht.1.eq_or_lt with he | hp
  · simp [← he]
  have hs := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  obtain ⟨s, h, he⟩ := exists_hasDerivAt_eq_slope m dm hp
    (fun x hx ↦ (hd x (hs hx)).continuousWithinAt.mono hs)
    (fun x hx ↦ (hd x (hs (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)))
  rw [sub_zero] at he
  have hm := (div_le_iff₀ hp).mp (he ▸ hb s (hs (Ioo_subset_Icc_self h)) :
    (m t - m 0) / t ≤ c)
  linarith

/-- A lower bound on the rate quantifies how much initial reserve suffices. -/
theorem margin_lower_on (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt m (dm s) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, c ≤ dm s) (ht : t ∈ Icc 0 T) : m 0 + c * t ≤ m t := by
  have h := margin_upper (m := fun s ↦ -m s) (dm := fun s ↦ -dm s) (c := -c)
    (fun s hs ↦ (hd s hs).neg) (fun s hs ↦ neg_le_neg (hb s hs)) ht
  linarith

/-- Even a new decision cannot restore feasibility when the upper bound is negative. -/
theorem step_failure {F : Prop} (hT : 0 ≤ T)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt m (dm s) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, dm s ≤ c) (h : m 0 + c * T < 0) (hf : F ↔ 0 ≤ m T) :
    ¬ F :=
  fun hF ↦ ((margin_upper hd hb (right_mem_Icc.mpr hT)).trans_lt h).not_ge (hf.mp hF)

/-- A reserve covering the loss permits a fresh solve, including equality. -/
theorem step_feasible {F : Prop} (hT : 0 ≤ T)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt m (dm s) (Icc 0 T) s)
    (hb : ∀ s ∈ Icc 0 T, c ≤ dm s) (h : 0 ≤ m 0 + c * T) (hf : F ↔ 0 ≤ m T) :
    F :=
  hf.mpr (h.trans (margin_lower_on hd hb (right_mem_Icc.mpr hT)))

end SafeAutonomyCBF.RACBF.Gap
