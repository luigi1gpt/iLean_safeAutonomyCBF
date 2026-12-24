module

import all Tests.Counterexamples.PACBFContact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 120. Strict positivity and a uniform weight bound in Theorem 6.2

Reuse the compact input box and the order-one PACBF of the contact test.
Along a Gaussian trajectory, a smooth time-varying weight achieves equality.
The required ratio has no common finite bound, even though state and input
both remain in compact intervals. A fixed Lipschitz class K gain cannot
restore a uniform bound.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Counterexamples.PACBFContact
  (Z S A D row admissible certificate regular signs printed_row printed_certificate)

namespace Counterexamples.PACBFRatio

noncomputable section

def x (t : ℝ) : ℝ := Real.exp (-(t ^ 2))

def u (t : ℝ) : ℝ := -2 * t * x t

def path (t : ℝ) : ℝ × Z := (x t, 0)

def k (z : ℝ × (ℝ × Z)) : ℝ × Z := (u z.1, 0)

theorem positive (t : ℝ) : 0 < x t := Real.exp_pos _

theorem bounded (t : ℝ) : x t ∈ Icc (0 : ℝ) 1 :=
  ⟨(positive t).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩

theorem derivative (t : ℝ) : HasDerivAt x (u t) t := by
  have h := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).neg.exp
  change HasDerivAt (fun s ↦ Real.exp (-(s * s)))
    (Real.exp (-(t * t)) * -(1 * t + t * 1)) t at h
  unfold u x
  simp only [sq]
  rwa [show -2 * t * Real.exp (-(t * t)) = Real.exp (-(t * t)) * -(1 * t + t * 1) by ring]

theorem solution : IsSolution ((joint S A).closedLoop k) path := by
  intro t _
  change HasDerivWithinAt path (0 + 0 + u t, (0 : Z) + 0) (Ici 0) t
  rw [zero_add, zero_add, zero_add]
  exact ((derivative t).prodMk (hasDerivAt_const t (0 : Z))).hasDerivWithinAt

theorem input_bound (t : ℝ) (ht : 0 ≤ t) : u t ∈ S.inputs := by
  have h : t ≤ Real.exp (t ^ 2) := by
    nlinarith [sq_nonneg (t - 1), Real.add_one_le_exp (t ^ 2)]
  have hx : t * x t ≤ 1 := by
    rw [x, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact h
  change -2 ≤ u t ∧ u t ≤ 2
  unfold u
  constructor <;> linarith [mul_nonneg ht (positive t).le]

theorem input_derivative (t : ℝ) : HasDerivAt u ((4 * t ^ 2 - 2) * x t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-2)).mul (derivative t)
  unfold u
  convert h using 1
  unfold u
  ring

theorem feedback_lipschitz : ∃ L, LipschitzWith L k := by
  have hu : LipschitzWith 4 u := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (input_derivative t).differentiableAt)
    intro t
    rw [(input_derivative t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    norm_num only [NNReal.coe_ofNat]
    rw [abs_mul, abs_of_pos (positive t), x, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _), abs_le]
    constructor <;> linarith [sq_nonneg t, Real.add_one_le_exp (t ^ 2)]
  exact ⟨_, (hu.comp LipschitzWith.prod_fst).prodMk (LipschitzWith.const (0 : Z))⟩

theorem ratio (t : ℝ) : -u t / x t = 2 * t := by
  rw [div_eq_iff (positive t).ne', u]
  ring

theorem actual_iff {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    k (t, path t) ∈ PACBF.inputs S A D (value S A D) t (path t) r ↔ 2 * t ≤ r := by
  have had := admissible t (path t) (w := k (t, path t)) (input_bound t ht)
  rw [PACBF.inputs, Set.mem_ofPred_eq, and_iff_right had, row]
  change 0 ≤ u t + r * x t ↔ _
  rw [← ratio, div_le_iff₀ (positive t), neg_le_iff_add_nonneg, add_comm]

/-- The smallest constant on the closed interval [0,T] is 2T. -/
theorem constant_iff {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    (∀ t ∈ Icc 0 T, k (t, path t) ∈
      PACBF.inputs S A D (value S A D) t (path t) c) ↔ 2 * T ≤ c := by
  refine ⟨fun h ↦ (actual_iff hT c).mp (h T (right_mem_Icc.mpr hT)), ?_⟩
  intro h t ht
  exact (actual_iff ht.1 c).mpr (by linarith [ht.2])

/-- The globally defined linear weight reaches the minimum at every time. -/
theorem variable_weight (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ 2 * t ∧ k (t, path t) ∈ PACBF.inputs S A D (value S A D) t (path t) (2 * t) ∧
    value S A D (path t) (2 * t) (k (t, path t)) = 0 := by
  refine ⟨by linarith, (actual_iff ht _).mpr le_rfl, ?_⟩
  rw [row]
  change -2 * t * x t + 2 * t * x t = 0
  ring

/-- Even replacing the identity by any fixed project class K gain on
the visited interval leaves the required weight unbounded on the ray. -/
theorem no_bounded_gain_choice {α : ℝ → ℝ} (hα : ClassKOn α (Icc 0 1)) :
    ¬ ∃ (r : ℝ → ℝ) (M : ℝ), ∀ t ≥ (0 : ℝ),
      0 ≤ r t ∧ r t ≤ M ∧ 0 ≤ u t + r t * α (x t) := by
  rintro ⟨r, M, hr⟩
  obtain ⟨L, hL⟩ := hα.lipschitz
  have hM := (hr 0 le_rfl).1.trans (hr 0 le_rfl).2.1
  let t := M * L + 1
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hM L.coe_nonneg) zero_le_one
  obtain ⟨hp, hb, he⟩ := hr t ht
  have h := hL.dist_le_mul (x t) (bounded t) 0 (left_mem_Icc.mpr zero_le_one)
  rw [Real.dist_eq, hα.zero, sub_zero, Real.dist_eq, sub_zero, abs_of_pos (positive t)] at h
  have ha := (le_abs_self _).trans h
  have hi : 2 * t ≤ M * L := by
    rw [← ratio, div_le_iff₀ (positive t), mul_assoc]
    exact (show -u t ≤ r t * α (x t) by linarith).trans
      ((mul_le_mul_of_nonneg_left ha hp).trans
        (mul_le_mul_of_nonneg_right hb (mul_nonneg L.coe_nonneg (positive t).le)))
  unfold t at hi ht
  linarith

/-- Counterexample 120. The same strictly safe solution admits time-varying
weights attaining equality, but no uniformly bounded selection. -/
theorem counterexample :
    IsCompact S.inputs ∧ IsPACBFWith S A D (value S A D) 0 ∧
    IsBookPACBFWith S A D (fun _ ↦ 0) 0 ∧ Regular S A D ∧ Signs D ∧
    (∃ L, LipschitzWith L k) ∧ IsSolution ((joint S A).closedLoop k) path ∧
    path 0 ∈ safe S A D 0 ∧ x 0 = 1 ∧
    (∀ t ≥ (0 : ℝ), 0 < x t ∧ x t ≤ 1 ∧ u t ∈ S.inputs) ∧
    (∀ t ≥ (0 : ℝ), 0 ≤ 2 * t ∧ k (t, path t) ∈
      PACBF.inputs S A D (printed S A D (fun _ ↦ 0)) t (path t) (2 * t) ∧
      value S A D (path t) (2 * t) (k (t, path t)) = 0) ∧
    ¬ ∃ (r : ℝ → ℝ) (M : ℝ), ∀ t ≥ (0 : ℝ), r t ≤ M ∧
      k (t, path t) ∈ PACBF.inputs S A D (value S A D) t (path t) (r t) := by
  have hi : path 0 = PACBFContact.path 0 := by
    norm_num [path, x, PACBFContact.path, PACBFContact.x]
  rw [printed_row]
  refine ⟨isCompact_Icc, certificate, printed_certificate, regular, signs,
    feedback_lipschitz, solution, hi.symm ▸ PACBFContact.initial, by simp [x],
    fun t ht ↦ ⟨positive t, (bounded t).2, input_bound t ht⟩, variable_weight, ?_⟩
  rintro ⟨r, M, hr⟩
  have hm : 0 ≤ M := by
    have h := ((actual_iff le_rfl _).mp (hr 0 le_rfl).2).trans (hr 0 le_rfl).1
    simpa using h
  have ht : 0 ≤ M + 1 := by linarith
  have h := ((actual_iff ht _).mp (hr _ ht).2).trans (hr _ ht).1
  linarith

end

end Counterexamples.PACBFRatio
