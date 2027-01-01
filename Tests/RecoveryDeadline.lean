module

import ILeanSafeAutonomyCBF.Recovery.Deadline
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # First-order recovery budgets, deadline, and a switch at first contact -/

open SafeAutonomyCBF.Recovery Set MeasureTheory

namespace RecoveryDeadline

noncomputable section

/-- The output starts at −3 at time 1, so the uniform bound gives 5/2. -/
def rising (t : ℝ) := 2 * t - 5

theorem linear (d : ℝ) : Evolves rising (fun _ ↦ 2) 1 d := by
  intro t _
  simpa only [mul_one] using!
    (((hasDerivAt_id' t).const_mul 2).sub_const 5).hasDerivWithinAt (s := Icc 1 d)

theorem growth {s t : ℝ} (hs : s ∈ Icc (1 : ℝ) 3) (ht : t ∈ Icc (1 : ℝ) 3)
    (hst : s ≤ t) : 2 * (t - s) ≤ rising t - rising s :=
  (linear 3).growth (fun _ _ ↦ le_rfl) hs ht hst

theorem sharp_deadline :
    ∃ s ∈ Icc (1 : ℝ) (5 / 2), rising s = 0 ∧ (∀ u ∈ Ico 1 s, rising u < 0) ∧
      (∀ u ∈ Ioc s 3, 0 < rising u) ∧ s = 5 / 2 := by
  obtain ⟨s, hs, h₀, hn, hp⟩ := (linear 3).crossing (ε := 2)
    (by norm_num) (by norm_num [rising]) (fun _ _ ↦ le_rfl) (by norm_num [rising])
  have he : s = 5 / 2 := by unfold rising at h₀; linarith
  exact ⟨s, by rw [he]; norm_num, h₀, hn, hp, he⟩

/-- No strict interior time at the deadline, and no contact at all by 2. -/
theorem boundary :
    (∃ s ∈ Icc (1 : ℝ) (5 / 2), 0 ≤ rising s) ∧
    (¬∃ s ∈ Icc (1 : ℝ) (5 / 2), 0 < rising s) ∧
    (¬∃ s ∈ Icc (1 : ℝ) 2, 0 ≤ rising s) := by
  have h₂ : (2 : ℝ) ∈ Icc 1 3 := by norm_num
  have hd : (5 / 2 : ℝ) ∈ Icc 1 3 := by norm_num
  have hi : IntervalIntegrable (fun _ ↦ (2 : ℝ)) volume 1 3 := intervalIntegrable_const
  have hr (t : ℝ) (_ : t ∈ Icc (1 : ℝ) 3) : 0 ≤ (2 : ℝ) := by norm_num
  rw [(linear 3).recovered_iff hi hr hd, (linear 3).positive_iff hi hr hd,
    (linear 3).recovered_iff hi hr h₂, (linear 3).balance hi hd, (linear 3).balance hi h₂]
  norm_num [rising]

/-- The derivative jumps from 2 to 0 at the first hit. The controller
holds the state on the boundary for the entire second phase. -/
theorem switch :
    rising (5 / 2) = 0 ∧ ∀ t ∈ Icc (5 / 2 : ℝ) 6, 0 ≤ (fun _ : ℝ ↦ (0 : ℝ)) t := by
  have he : rising (5 / 2) = 0 := by norm_num [rising]
  have hg : Evolves (fun _ ↦ 0) (fun _ ↦ 0) (5 / 2) 6 :=
    fun _ _ ↦ (hasDerivAt_const _ _).hasDerivWithinAt
  exact ⟨he, (linear (5 / 2)).switch_safe (ε := 2) (by norm_num) (by norm_num [rising])
    (fun _ _ ↦ le_rfl) (by norm_num [rising]) hg he.symm (fun _ _ _ ↦ le_rfl)⟩

/-- Recovery under a varying rate vanishing at the initial instant.
No strictly positive uniform bound is available on the whole segment. -/
def curved (t : ℝ) := t ^ 2 - 1

theorem varying : Evolves curved (fun t ↦ 2 * t) 0 2 := by
  intro t _
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    (((hasDerivAt_id' t).pow 2).sub_const 1).hasDerivWithinAt (s := Icc 0 2)

theorem cumulative :
    (¬∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 2, ε ≤ 2 * t) ∧
    (∃ s ∈ Icc (0 : ℝ) 1, curved s = 0 ∧ ∀ u ∈ Ico 0 s, curved u < 0) := by
  constructor
  · rintro ⟨ε, he, h⟩
    have := h 0 (by norm_num)
    linarith
  · have hi : IntervalIntegrable (fun t : ℝ ↦ 2 * t) volume 0 2 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have ht : (1 : ℝ) ∈ Icc 0 2 := by norm_num
    apply varying.hit_of_budget (by norm_num [curved]) hi hi (fun _ _ _ ↦ le_rfl) ht
    rw [varying.balance hi ht]
    norm_num [curved]

theorem conservative_budget :
    curved 0 + (∫ t in (0 : ℝ)..2, t) ≤ curved 2 :=
  varying.lower ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _) (fun _ ht ↦ by linarith [ht.1]) (by norm_num)

/-- The output can decelerate and turn after recovery.
The first-hit theorem uses no rate bound on the safe part. -/
theorem only_while_negative :
    let y := fun t : ℝ ↦ 1 - (t - 2) ^ 2
    (∃ s ∈ Icc (0 : ℝ) (3 / 2), y s = 0 ∧ ∀ u ∈ Ico 0 s, y u < 0) ∧ y 3 = 0 := by
  intro y
  have hy : Evolves y (fun t ↦ -(2 * (t - 2))) 0 3 := by
    intro t _
    simpa [y] using ((((hasDerivAt_id' t).sub_const 2).pow 2).const_sub 1).hasDerivWithinAt
      (s := Icc 0 3)
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 3) (hneg : y t < 0) : 2 ≤ -(2 * (t - 2)) := by
    unfold y at hneg
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith) (sub_nonneg.mpr ht.2)]
  have h := hy.hit_of_rate (by norm_num : (0 : ℝ) < 2) (by norm_num [y]) hr (by norm_num [y])
  norm_num [y] at h ⊢
  exact h

end

end RecoveryDeadline
