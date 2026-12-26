module

public import ILeanSafeAutonomyCBF.Dynamics.Continuation
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Continuing a locally Lipschitz joint field on successive time intervals

A uniform local lifetime is needed only on each bounded time interval.
Growth estimates and compact trapping give two independent ways to get it.
-/

public section

open Set Metric
open scoped NNReal

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → E} {a : ℝ} {D : Set E} {z : E}

/-- A common positive lifetime within each unit interval suffices. At each
restart, prove membership in the domain on finite solutions only. -/
theorem hasSolutionFrom_of_local_steps
    (hstep : ∀ b ≥ a, ∃ δ > 0, ∀ t ∈ Icc b (b + 1), ∀ x ∈ D,
      ∃ y, IsSolutionOn F y (Icc t (t + δ)) ∧ y t = x)
    (hstay : ∀ t ≥ a, ∀ d ≥ t, ∀ y, IsSolutionOn F y (Icc t d) →
      y t ∈ D → ∀ s ∈ Icc t d, y s ∈ D)
    (hz : z ∈ D) : HasSolutionFrom F a z := by
  suffices one : ∀ b ≥ a, ∀ x ∈ D, ∃ y, IsSolutionOn F y (Icc b (b + 1)) ∧
      y b = x ∧ ∀ s ∈ Icc b (b + 1), y s ∈ D ∧ True by
    obtain ⟨y, hy, he, _⟩ := exists_solutionFrom_of_uniform_step
      (Q := fun _ _ ↦ True) zero_lt_one one hz
    exact ⟨y, hy, he⟩
  intro b hb x hx
  obtain ⟨δ, hδ, step⟩ := hstep b hb
  let T (n : ℕ) := min (b + n * δ) (b + 1)
  have hT (n : ℕ) : b ≤ T n :=
    le_min (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le))
      (le_add_of_nonneg_right zero_le_one)
  have reach (n : ℕ) : ∃ y, IsSolutionOn F y (Icc b (T n)) ∧ y b = x := by
    induction n with
    | zero =>
      obtain ⟨y, hy, he⟩ := step b ⟨le_rfl, by simp⟩ x hx
      exact ⟨y, hy.mono (Icc_subset_Icc le_rfl (by simpa [T] using hδ.le)), he⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      have hm := hstay b hb _ (hT n) y hy (he.symm ▸ hx) _ (right_mem_Icc.mpr (hT n))
      obtain ⟨u, hu, hu₀⟩ := step (T n) ⟨hT n, min_le_right _ _⟩ (y (T n)) hm
      obtain ⟨v, hv, hvy, _⟩ := hy.exists_union hu isClosed_Icc isClosed_Icc
        (fun t ht ↦ by rw [le_antisymm ht.1.2 ht.2.1, hu₀])
      rw [Icc_union_Icc_eq_Icc (hT n) (le_add_of_nonneg_right hδ.le)] at hv
      refine ⟨v, hv.mono (Icc_subset_Icc le_rfl ?_), (hvy (left_mem_Icc.mpr (hT n))).symm.trans he⟩
      dsimp [T]
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← min_add_add_right]
      exact min_le_min le_rfl (le_add_of_nonneg_right hδ.le)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨y, hy, he⟩ := reach n
  have hlast : T n = b + 1 := min_eq_right (add_le_add_right ((div_lt_iff₀ hδ).mp hn).le _)
  rw [hlast] at hy
  exact ⟨y, hy, he, fun s hs ↦
    ⟨hstay b hb _ (by simp) y hy (he.symm ▸ hx) s hs, trivial⟩⟩

variable [ProperSpace E]

/-- A bound proportional to the radius permits a step independent of the
centre. The local Lipschitz constant may depend on the entire cylinder. -/
private theorem step_of_bound (hl : LocallyLipschitz F) (t : ℝ) (x : E) (R M : ℝ≥0)
    (hb : ∀ s ∈ Icc t (t + 1), ∀ y ∈ closedBall x (R : ℝ), ‖F (s, y)‖ ≤ M * (R : ℝ)) :
    ∃ y, IsSolutionOn F y (Icc t (t + ((M : ℝ) + 1)⁻¹)) ∧ y t = x := by
  have hpos : 0 < (M : ℝ) + 1 := add_pos_of_nonneg_of_pos M.coe_nonneg zero_lt_one
  let δ := ((M : ℝ) + 1)⁻¹
  have hd : 0 < δ := inv_pos.mpr hpos
  have hsub : Icc t (t + δ) ⊆ Icc t (t + 1) := Icc_subset_Icc le_rfl
    (add_le_add_right (inv_le_one_of_one_le₀ (le_add_of_nonneg_left M.coe_nonneg)) _)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc (a := t) (b := t + δ)).prod (isCompact_closedBall x (R : ℝ)))
    hl.locallyLipschitzOn
  have ht : t ∈ Icc t (t + δ) := left_mem_Icc.mpr (le_add_of_nonneg_right hd.le)
  have hp : IsPicardLindelof (fun s y ↦ F (s, y)) ⟨t, ht⟩ x R 0 (M * R) K := by
    refine ⟨?_, fun y _ ↦ (hl.continuous.comp
      (continuous_id.prodMk (continuous_const (y := y)))).continuousOn,
      fun s hs y hy ↦ hb s (hsub hs) y hy, ?_⟩
    · intro s hs
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
        hK.dist_le_mul (s, y) ⟨hs, hy⟩ (s, z) ⟨hs, hz⟩
    · change ((M * R : ℝ≥0) : ℝ) * max (t + δ - t) (t - t) ≤ (R : ℝ) - ↑(0 : ℝ≥0)
      rw [add_sub_cancel_left, sub_self, max_eq_left hd.le, NNReal.coe_zero, sub_zero,
        NNReal.coe_mul, mul_right_comm]
      exact mul_le_of_le_one_left R.coe_nonneg
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
          (mul_inv_cancel₀ hpos.ne').le)
  obtain ⟨y, he, hy⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨y, hy, he⟩

/-- Linear growth on bounded future time intervals prevents finite escape.
The coefficient need not be bounded as time tends to infinity. -/
theorem isForwardCompleteFrom_of_linearGrowth (hl : LocallyLipschitz F)
    (hg : ∀ b ≥ a, ∃ c : ℝ≥0, ∀ s ∈ Icc b (b + 2), ∀ y,
      ‖F (s, y)‖ ≤ (c : ℝ) * (1 + ‖y‖)) : IsForwardCompleteFrom F a := by
  intro z
  apply hasSolutionFrom_of_local_steps _ (fun _ _ _ _ _ _ _ _ _ ↦ mem_univ _) (mem_univ z)
  intro b hb
  obtain ⟨c, hc⟩ := hg b hb
  let M : ℝ≥0 := c + c
  refine ⟨((M : ℝ) + 1)⁻¹, inv_pos.mpr (add_pos_of_nonneg_of_pos M.coe_nonneg zero_lt_one),
    fun t ht x _ ↦ step_of_bound hl t x (‖x‖₊ + 1) M ?_⟩
  intro s hs y hy
  have hsy : s ∈ Icc b (b + 2) := ⟨ht.1.trans hs.1, by linarith [ht.2, hs.2]⟩
  have hd := norm_le_norm_add_const_of_dist_le (mem_closedBall.mp hy)
  refine (hc s hsy y).trans ?_
  rw [show (M : ℝ) = (c : ℝ) + c from rfl, add_mul, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
  simp only [NNReal.coe_add, coe_nnNorm, NNReal.coe_one] at hd ⊢
  linarith

/-- Compact trapping is needed only along finite restart segments. Compactness
controls the field on a neighbourhood, so no global growth estimate is required. -/
theorem hasSolutionFrom_of_compact (hl : LocallyLipschitz F) (hK : IsCompact D)
    (hstay : ∀ t ≥ a, ∀ d ≥ t, ∀ y, IsSolutionOn F y (Icc t d) →
      y t ∈ D → ∀ s ∈ Icc t d, y s ∈ D)
    (hz : z ∈ D) : HasSolutionFrom F a z := by
  apply hasSolutionFrom_of_local_steps _ hstay hz
  intro b hb
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := b) (b := b + 2)).prod
    (isCompact_closedBall (0 : E) (R + 1))).exists_bound_of_continuousOn hl.continuous.continuousOn
  let M := C.toNNReal
  refine ⟨((M : ℝ) + 1)⁻¹, inv_pos.mpr (add_pos_of_nonneg_of_pos M.coe_nonneg zero_lt_one),
    fun t ht x hx ↦ step_of_bound hl t x 1 M ?_⟩
  intro s hs y hy
  have hsy : s ∈ Icc b (b + 2) := ⟨ht.1.trans hs.1, by linarith [ht.2, hs.2]⟩
  have hy' : y ∈ closedBall (0 : E) (R + 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_const_of_dist_le (mem_closedBall.mp hy)).trans
      (add_le_add_left (hR x hx) _)
  rw [NNReal.coe_one, mul_one]
  exact (hC (s, y) ⟨hsy, hy'⟩).trans (Real.le_coe_toNNReal C)

end SafeAutonomyCBF
