module

import Examples.RACBFEscape
import Examples.RACBFEscapeFlow
import ILeanSafeAutonomyCBF.Dynamics.ClosedLoop
import ILeanSafeAutonomyCBF.Invariance.SafeExistence
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 134. RACBF execution can end in finite escape

The feedback is globally Lipschitz. Both hard rows hold at every state,
and every solution from the joint safe set stays safe throughout its lifetime.
The set of safe starts admitting a global solution is strictly smaller.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.RACBF
open Examples.RACBFEscape RACBFEscapeFlow

namespace Counterexamples.RACBFEscape

noncomputable section

abbrev field := (joint S A).closedLoop k

theorem field_eq : field = F := closedLoop_eq

theorem local_lip : LocallyLipschitz field :=
  locallyLipschitz_closedLoop (joint S A).drift_lip (joint S A).gain_lip
    lipschitz.locallyLipschitz

/-- Even on the joint safe set, no affine growth estimate can hold. -/
theorem exceeds_growth (t K R : ℝ) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ y ∈ safe S A D t, K * ‖y‖ + R < ‖field (t, y)‖ := by
  let x := K + R + 2
  have hx : 0 ≤ x := by unfold x; linarith
  refine ⟨(x, 0), (safe_iff _ _).mpr ⟨le_rfl, hx⟩, ?_⟩
  rw [field_eq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hx, Prod.norm_def]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  change K * x + R < ‖x ^ 2 - x‖
  rw [Real.norm_eq_abs]
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold x
  nlinarith [mul_nonneg hK hR, sq_nonneg R]

theorem no_global_lip (t : ℝ) : ¬ ∃ K, LipschitzWith K (fun y ↦ field (t, y)) := by
  rintro ⟨K, h⟩
  have h0 : field (t, 0) = 0 := by rw [field_eq]; simp [F]
  obtain ⟨y, _, hgt⟩ := exceeds_growth t K 0 K.coe_nonneg le_rfl
  rw [add_zero] at hgt
  exact hgt.not_ge (h.norm_le_mul h0 y)

/-- The threshold concerns existence even before imposing safety. -/
theorem global_iff (z : ℝ × ℝ) : HasSolutionFrom field 0 z ↔ z.1 ≤ 1 := by
  rw [field_eq]
  exact exists_iff z

/-- The same threshold for a solution staying in both chains at every time. -/
theorem safe_global_iff (z : ℝ × ℝ) :
    (∃ y, IsSolutionFrom field y 0 ∧ y 0 = z ∧ ∀ t ≥ 0, y t ∈ safe S A D t) ↔
      0 ≤ z.2 ∧ z.2 ≤ z.1 ∧ z.1 ≤ 1 := by
  constructor
  · rintro ⟨y, hy, he, hs⟩
    have hz : z ∈ safe S A D 0 := he ▸ hs 0 le_rfl
    obtain ⟨hr, hx⟩ := (safe_iff _ _).mp hz
    exact ⟨hr, hx, (global_iff z).mp ⟨y, hy, he⟩⟩
  · rintro ⟨hr, hx, h⟩
    exact invariant.exists_safe_solution ((global_iff z).mpr h) ((safe_iff _ _).mpr ⟨hr, hx⟩)

variable {z : ℝ × ℝ} {d : ℝ}

/-- Time τ is excluded from the domain of every solution, including other
possible solutions with the same initial condition. -/
theorem safe_until_iff (hz : z ∈ safe S A D 0) (h : 1 < z.1) (hd : 0 ≤ d) :
    (∃ y, IsSolutionOn field y (Icc 0 d) ∧ y 0 = z ∧ ∀ t ∈ Icc 0 d, y t ∈ safe S A D t) ↔
      d < τ z.1 := by
  constructor
  · rintro ⟨y, hy, he, _⟩
    rw [field_eq] at hy
    exact (until_iff h hd).mp ⟨y, hy, he⟩
  · intro hdτ
    have hy : IsSolutionOn field (orbit z) (Icc 0 d) := field_eq.symm ▸ before h hdτ
    exact ⟨_, hy, initial z, segment hy (by rwa [initial])⟩

theorem safe_before (hz : z ∈ safe S A D 0) (h : 1 < z.1) :
    ∀ t ∈ Ico 0 (τ z.1), orbit z t ∈ safe S A D t := by
  intro t ht
  have hy : IsSolutionOn field (orbit z) (Icc 0 t) := field_eq.symm ▸ before h ht.2
  exact segment hy (by rwa [initial]) t (right_mem_Icc.mpr ht.1)

/-- The first coordinate of *any* solution blows up at the exact lifetime. -/
theorem escape {y : ℝ → ℝ × ℝ} (h : 1 < z.1)
    (hy : IsSolutionOn field y (Ico 0 (τ z.1))) (he : y 0 = z) :
    Tendsto (fun t ↦ (y t).1) (𝓝[<] (τ z.1)) atTop := by
  rw [field_eq] at hy
  exact blowup_of_solution h hy he

theorem counterexample :
    IsRACBFWith S A D 0 ∧ Signs D ∧ LipschitzWith 1 k ∧ LocallyLipschitz field ∧
    (∀ t : ℝ, ¬ ∃ K, LipschitzWith K (fun y ↦ field (t, y))) ∧
    (∀ t y, k (t, y) ∈ inputs S A D t y ∧ value S A D t y (k (t, y)) = y.1 ^ 2 ∧
      A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) (k (t, y)).2 = 0) ∧
    IsTimeVaryingInvariantFrom field (safe S A D) 0 ∧
    (2, 1) ∈ safe S A D 0 ∧ orbit (2, 1) 0 = (2, 1) ∧
    (∀ t, orbit (2, 1) t = (2 / (2 - Real.exp t), Real.exp (-t))) ∧
    IsSolutionOn field (orbit (2, 1)) (Ico 0 (Real.log 2)) ∧
    (∀ t ∈ Ico 0 (Real.log 2), orbit (2, 1) t ∈ safe S A D t) ∧
    Tendsto (fun t ↦ (orbit (2, 1) t).1) (𝓝[<] (Real.log 2)) atTop ∧
    (∀ d ≥ 0, (∃ y, IsSolutionOn field y (Icc 0 d) ∧ y 0 = (2, 1)) ↔ d < Real.log 2) ∧
    ¬ HasSolutionFrom field 0 (2, 1) := by
  have hz : ((2, 1) : ℝ × ℝ) ∈ safe S A D 0 := by rw [safe_iff]; norm_num
  have h : 1 < ((2, 1) : ℝ × ℝ).1 := by norm_num
  rw [← τ_two]
  refine ⟨certificate, signs, lipschitz, local_lip, no_global_lip,
    fun t y ↦ ⟨executes t y, main_eq_sq t y, aux_eq_zero t y⟩, invariant, hz, initial _,
    coordinates, ?_, safe_before hz h, blowup (z := (2, 1)) h, ?_, ?_⟩
  · rw [field_eq]
    exact prior h
  · intro d hd
    rw [field_eq]
    exact until_iff (z := (2, 1)) h hd
  · exact fun he ↦ h.not_ge ((global_iff _).mp he)

end

end Counterexamples.RACBFEscape
