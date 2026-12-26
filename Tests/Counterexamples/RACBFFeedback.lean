module

import Examples.RACBFMoving
import ILeanSafeAutonomyCBF.Synthesis.RelaxationGeometry
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexample 139: a unique optimizer need not be locally Lipschitz

The time slice is arbitrary. In the joint safe set every point has a
unique minimizer. Even imposing optimality just near (0,1) prevents a
local Lipschitz estimate there for either input. No assertion about
time regularity along an individual solution is needed.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.RACBF
open Examples.RACBFProjection
open scoped Topology NNReal

namespace Counterexamples.RACBFFeedback

noncomputable section

abbrev State := ℝ × ℝ

abbrev B := design barrier
abbrev F (t : ℝ) := safe S A (D barrier) t

theorem qp (t : ℝ) (y : State) :
    (B.point t y).IsQuadraticProgram (Option (Option (Option (Unit × Bool)))) :=
  (B.isQP_iff t y rfl rfl).mpr isQuadraticObjective_norm_sq

/-- The constant input (1,0) cancels both drifts. It is a feasible
Lipschitz alternative on the whole joint safe region. -/
theorem feasible (t : ℝ) {y : State} (hy : y ∈ F t) :
    (1, 0) ∈ (B.point t y).hard := by
  obtain ⟨x, r⟩ := y
  have hx : 0 ≤ barrier x - r := hy.1 0 Nat.zero_lt_one
  have hr : 0 ≤ r := hy.2 0 Nat.zero_lt_one
  refine ⟨⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩, fun _ ↦
    (show (1 : ℝ) ∈ Icc (-2) 2 by norm_num)⟩
  · change 0 ≤ A.hocbfValue ((D barrier).r ∘ Prod.snd) (D barrier).β 1 (t, r) 0
    rw [aux_row, zero_add]
    exact hr
  · change 0 ≤ value S A (D barrier) t (x, r) (1, 0)
    simpa only [row (barrier_deriv x), sub_self, mul_zero, zero_add] using hx

/-- RACBF-043 applies everywhere on the joint safe region. -/
theorem unique (t : ℝ) (ht : 0 ≤ t) {y : State} (hy : y ∈ F t) :
    (B.point t y).HasUniqueOptimum := by
  have hf : (B.point t y).IsFeasible :=
    ⟨((1, 0), (B.point t y).residual (1, 0)), feasible t hy, le_rfl⟩
  apply B.unique_optimum t y barrier_certificate ht _ _ _ convex_univ hf
  · have hbox : B.plant.inputs ∩ (B.bounds.atTime t).inputs = Icc (-2 : ℝ) 2 := by
      ext u
      exact ⟨fun h ↦ h.2 (), fun h ↦ ⟨mem_univ _, fun _ ↦ h⟩⟩
    rw [hbox]
    exact isCompact_Icc
  · exact continuous_norm.pow 2
  · change StrictConvexOn ℝ univ (fun u : ℝ ↦ ‖u‖ ^ 2)
    simp only [Real.norm_eq_abs, sq_abs]
    exact Even.strictConvexOn_pow even_two (by decide)

/-- No regularity or measurability is imposed on this selection. -/
theorem exists_selection (t : ℝ) (ht : 0 ≤ t) :
    ∃ k : State → ℝ × ℝ, ∀ y ∈ F t, ∃ δ, (B.point t y).IsOptimal (k y, δ) := by
  have h : ∀ y ∈ F t, ∃ z, (B.point t y).IsOptimal z :=
    fun _ hy ↦ (unique t ht hy).exists
  choose! w hw using h
  exact ⟨fun y ↦ (w y).1, fun y hy ↦ ⟨(w y).2, hw y hy⟩⟩

variable {t : ℝ}

/-- Both components vary at least on the scale of s when the state
changes by only s². -/
theorem lower {s : ℝ} (hs : s ∈ Icc 0 (1 / 4)) {w : ℝ × ℝ} {δ : ℝ}
    (hw : (B.point t (s ^ 2, 1)).IsOptimal (w, δ)) :
    s / 6 ≤ |w.1| ∧ s / 6 ≤ |w.2| := by
  have e := congrArg Prod.fst ((barrier_optimal t hs _).mp hw)
  change w = _ at e
  rw [e]
  dsimp only
  have hd := (offset_bounds hs).1
  have he : 1 + (1 + s) ^ 2 ≤ 3 := by nlinarith [hs.1, hs.2]
  have hp : 0 < 1 + (1 + s) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ s / 6 by linarith [hs.1])
  constructor
  · apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ hp]
    nlinarith [hs.1, mul_nonneg hs.1 (show 0 ≤ offset s by linarith [hs.1])]
  · rw [neg_div, abs_neg]
    apply le_trans _ (le_abs_self _)
    rw [le_div_iff₀ hp]
    linarith

/-- The parameter can be chosen inside every relative neighborhood,
after the candidate Lipschitz constant has already been fixed. -/
theorem small {U : Set State} (hU : U ∈ 𝓝[F t] (0, 1)) (K : ℝ≥0) :
    ∃ s ∈ Icc (0 : ℝ) (1 / 4), (s ^ 2, 1) ∈ U ∧
      (K : ℝ) * dist ((s ^ 2, 1) : State) (0, 1) < s / 6 := by
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hp : 0 < 6 * ((K : ℝ) + 1) := by positivity
  obtain ⟨s, hs, hlt⟩ := exists_between
    (show (0 : ℝ) < min (min (1 / 4) ε) (1 / (6 * ((K : ℝ) + 1))) from by positivity)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hlt
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₁
  have h : s ∈ Icc (0 : ℝ) (1 / 4) := ⟨hs.le, h₃.le⟩
  have ed : dist ((s ^ 2, 1) : State) (0, 1) = s ^ 2 := by
    rw [dist_prod_same_right, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  refine ⟨s, h, hVU ⟨hball ?_, (barrier_safe t h).1⟩, ?_⟩
  · rw [Metric.mem_ball, ed]
    nlinarith
  · rw [ed]
    nlinarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mp h₂) hs]

/-- Local optimality is required only on a relative neighborhood of
the strict initial point. The slack can be chosen independently at
each state. -/
def Selects (t : ℝ) (k : State → ℝ × ℝ) : Prop :=
  ∀ᶠ y in 𝓝[F t] (0, 1), ∃ δ, (B.point t y).IsOptimal (k y, δ)

theorem origin (t : ℝ) : ((0, 1) : State) ∈ F t := by
  simpa using (barrier_safe t (s := 0) (by norm_num)).1

theorem failure {k : State → ℝ × ℝ} (hk : Selects t k)
    {U : Set State} (hU : U ∈ 𝓝[F t] (0, 1)) (K : ℝ≥0) :
    ¬ LipschitzOnWith K (fun y ↦ (k y).1) U ∧
    ¬ LipschitzOnWith K (fun y ↦ (k y).2) U ∧
    ¬ LipschitzOnWith K k U := by
  have h₀ := origin t
  have hu := mem_of_mem_nhdsWithin h₀ hU
  have hop : {y | ∃ δ, (B.point t y).IsOptimal (k y, δ)} ∈ 𝓝[F t] (0, 1) := hk
  obtain ⟨δ₀, hδ₀⟩ := mem_of_mem_nhdsWithin h₀ hop
  have hz : k (0, 1) = (0, 0) := by
    have h := barrier_optimal t (s := 0) (by norm_num) (k (0, 1), δ₀)
    norm_num [offset] at h
    exact (h.mp hδ₀).1
  obtain ⟨s, hs, ⟨hu', δ, hδ⟩, hK⟩ := small (inter_mem hU hop) K
  have hl := lower hs hδ
  have h₁ : (K : ℝ) * dist ((s ^ 2, 1) : State) (0, 1) <
      dist (k (s ^ 2, 1)).1 (k (0, 1)).1 := by
    simpa [hz, Real.dist_eq] using hK.trans_le hl.1
  have h₂ : (K : ℝ) * dist ((s ^ 2, 1) : State) (0, 1) <
      dist (k (s ^ 2, 1)).2 (k (0, 1)).2 := by
    simpa [hz, Real.dist_eq] using hK.trans_le hl.2
  refine ⟨fun h ↦ h₁.not_ge (h.dist_le_mul _ hu' _ hu),
    fun h ↦ h₂.not_ge (h.dist_le_mul _ hu' _ hu), fun h ↦ ?_⟩
  have hb := h.dist_le_mul _ hu' _ hu
  rw [Prod.dist_eq] at hb
  exact h₁.not_ge ((le_max_left _ _).trans hb)

theorem irregular {k : State → ℝ × ℝ} (hk : Selects t k) :
    ¬ LocallyLipschitzOn (F t) (fun y ↦ (k y).1) ∧
    ¬ LocallyLipschitzOn (F t) (fun y ↦ (k y).2) ∧
    ¬ LocallyLipschitzOn (F t) k := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> obtain ⟨K, U, hU, hK⟩ := h (origin t)
  · exact (failure hk hU K).1 hK
  · exact (failure hk hU K).2.1 hK
  · exact (failure hk hU K).2.2 hK

/-- The barrier is C¹. Its derivative already fails a local Lipschitz
bound at zero. -/
theorem derivative {V : Set ℝ} (hV : V ∈ 𝓝 0) (K : ℝ≥0) :
    ¬ LipschitzOnWith K (deriv barrier) V := by
  intro h
  have hU : Prod.fst ⁻¹' V ∈ 𝓝[F 0] (0, 1) :=
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt hV)
  obtain ⟨s, hs, hv, hK⟩ := small hU K
  have hb := h.dist_le_mul (s ^ 2) hv 0 (mem_of_mem_nhds hV)
  rw [(barrier_deriv _).deriv, (barrier_deriv _).deriv, Real.sqrt_sq hs.1, Real.sqrt_zero,
    Real.dist_eq, add_zero, add_sub_cancel_left, abs_of_nonneg hs.1] at hb
  rw [dist_prod_same_right] at hK
  linarith [hs.1]

/-- A full optimal feedback cannot be locally Lipschitz on the ambient
space, irrespective of its values outside the safe set. -/
theorem no_regular_selection (t : ℝ) :
    ¬ ∃ k : State → ℝ × ℝ, LocallyLipschitz k ∧
      ∀ y ∈ F t, ∃ δ, (B.point t y).IsOptimal (k y, δ) := by
  rintro ⟨k, hk, ho⟩
  have h : Selects t k := eventually_mem_nhdsWithin.mono fun y hy ↦ ho y hy
  obtain ⟨K, U, hU, hK⟩ := hk (0, 1)
  exact (failure h (mem_nhdsWithin_of_mem_nhds hU) K).2.2 hK

theorem counterexample139 (t : ℝ) (ht : 0 ≤ t) :
    IsRACBFWith S A (D barrier) 0 ∧
    (∀ s ∈ Icc (0 : ℝ) (1 / 4), (s ^ 2, 1) ∈ F t ∧ 0 < barrier (s ^ 2) - 1 ∧ (0 : ℝ) < 1) ∧
    (∀ y ∈ F t, (B.point t y).IsQuadraticProgram (Option (Option (Option (Unit × Bool)))) ∧
      (B.point t y).HasUniqueOptimum) ∧
    (∃ k : State → ℝ × ℝ, ∀ y ∈ F t, ∃ δ, (B.point t y).IsOptimal (k y, δ)) ∧
    ∀ k, Selects t k →
      ¬ LocallyLipschitzOn (F t) (fun y ↦ (k y).1) ∧
      ¬ LocallyLipschitzOn (F t) (fun y ↦ (k y).2) ∧
      ¬ LocallyLipschitzOn (F t) k :=
  ⟨barrier_certificate, fun _ hs ↦ barrier_safe t hs,
    fun y hy ↦ ⟨qp t y, unique t ht hy⟩, exists_selection t ht, fun _ hk ↦ irregular hk⟩

end
end Counterexamples.RACBFFeedback
