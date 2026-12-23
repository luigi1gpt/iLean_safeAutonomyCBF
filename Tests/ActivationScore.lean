module

import ILeanSafeAutonomyCBF.Learning.ScoreDerivative
import all Tests.Counterexamples.ActivationScore
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 106: one-sided tests on the actual score graphs

No choice of values outside the parameter interval can remove the jump.
The continuous observation on that same interval admits a right derivative.
-/

open Filter Set SafeAutonomyCBF.Learning
open scoped Topology
open ParameterSearchTests (A O path trial length sample_row)
open ActivationScoreTests (grid B full grid_verified physical_verified)

namespace ActivationScoreChecks

noncomputable section

variable {D : ℝ → ℝ} {p : ℝ}

/-- The explicit value table uses an actual optimum for every tested gain. -/
theorem table (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4)) :
    (A.observe p).Score (grid p) ∧ (B.observe p).Score (1 / p) :=
  ⟨(grid_verified hp).2.2, (physical_verified hp).2.2⟩

theorem grid_quotient {h : ℝ} (hh : 0 < h) (hb : h ≤ 1 / 4) :
    A.Verified (1 / 2, 2) ∧ A.Verified (1 / 2 + h, 1) ∧
    (grid (1 / 2 + h) - grid (1 / 2)) / h = -1 / h := by
  have he : 1 / 2 + h ≠ 1 / 2 := by linarith
  have h₀ := grid_verified (p := 1 / 2) (by norm_num)
  have h₁ := grid_verified (p := 1 / 2 + h) ⟨by linarith, by linarith⟩
  rw [grid, ite_eq_left rfl] at h₀
  rw [grid, ite_eq_right he] at h₁
  exact ⟨h₀, h₁, by norm_num [grid, he]⟩

/-- The difference quotient on the feasible side tends to negative infinity. -/
theorem divergence :
    Tendsto (fun h : ℝ ↦ (grid (1 / 2 + h) - grid (1 / 2)) / h) (𝓝[>] 0) atBot := by
  have hneg := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply hneg.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with h hh hb
  rw [(grid_quotient hh (le_of_lt hb)).2.2]
  simp [neg_div, one_div]

/-- Even a realization restricted to the tested interval must jump. -/
theorem jump (hd : ∀ q ∈ Icc (1 / 2 : ℝ) (3 / 4), (A.observe q).Score (D q)) :
    ¬ ContinuousWithinAt D (Icc (1 / 2) (3 / 4)) (1 / 2) := by
  have he (q : ℝ) (hq : q ∈ Icc (1 / 2 : ℝ) (3 / 4)) :=
    (hd q hq).unique (table hq).1
  have h₀ : D (1 / 2) = 2 := by rw [he _ (by norm_num), grid, ite_eq_left rfl]
  have hr : Tendsto D (𝓝[>] (1 / 2)) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4))] with q hq hq'
    have hq₁ : 1 / 2 < q := hq
    rw [he q ⟨hq₁.le, le_of_lt hq'⟩, grid, ite_eq_right hq₁.ne']
  intro hc
  rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (1 / 2 : ℝ) < 3 / 4)] at hc
  have ht := tendsto_nhds_unique (hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) hr
  linarith

theorem no_grid_derivative :
    ¬ DifferentiableWithinAt ℝ grid (Icc (1 / 2) (3 / 4)) (1 / 2) :=
  fun h ↦ jump (fun _ hp ↦ (table hp).1) h.continuousWithinAt

/-- A differentiable surrogate near the jump cannot be an exact LP on a
local realization of the actual grid score, regardless of the search box. -/
theorem no_exact_lp (h : A.RealizesNear D (1 / 2)) (H β : ℝ → ℝ) (box : Set ℝ) (v : ℝ) :
    ¬ IsExactGuidedMin H D β box (1 / 2) v := by
  intro hm
  have he : grid =ᶠ[𝓝[Icc (1 / 2) (3 / 4)] (1 / 2)] D := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ q in 𝓝 (1 / 2), (A.observe q).Score (D q) from h).filter_mono
        nhdsWithin_le_nhds] with q hq hq'
    exact (table hq).1.unique hq'
  exact no_grid_derivative (hm.1.differentiableWithinAt.congr_of_eventuallyEq_of_mem
    he (by norm_num))

private theorem reciprocal (hp : 0 < p) :
    HasDerivAt (fun q : ℝ ↦ 1 / q) (-1 / p ^ 2) p := by
  simpa only [neg_div, one_div] using hasDerivAt_inv hp.ne'

/-- Relative derivatives include the endpoints and are independent of
arbitrary extensions of the physical score outside the tested slice. -/
theorem continuous_score (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4))
    (hd : ∀ q ∈ Icc (1 / 2 : ℝ) (3 / 4), (B.observe q).Score (D q)) :
    HasDerivWithinAt D (-1 / p ^ 2) (Icc (1 / 2) (3 / 4)) p := by
  have h := reciprocal (show 0 < p by linarith [hp.1])
  apply h.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (hd _ hq).unique (table hq).2

theorem right_derivative
    (hd : ∀ q ∈ Icc (1 / 2 : ℝ) (3 / 4), (B.observe q).Score (D q)) :
    HasDerivWithinAt D (-4) (Ici (1 / 2)) (1 / 2) := by
  have h := continuous_score (p := 1 / 2) (by norm_num) hd
  norm_num at h
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))

/-- Stable interior grid branch: equality at index one persists, and the
earlier residual stays nonzero by continuity at the gain under test. -/
theorem stable (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) :
    A.RealizesNear (fun q ↦ (A.observe q).margin (O.τ.tick 1)) p := by
  have near : ∀ᶠ q in 𝓝 p, q ∈ Ioo (1 / 2 : ℝ) (3 / 4) := Ioo_mem_nhds hp.1 hp.2
  have r₀ (q : ℝ) : (A.observe q).residual (O.τ.tick 0) = -1 + q * 2 := by
    rw [ParameterSearchTests.tick, sample_row]
    norm_num [trial, path]
  refine Offline.realizesNear_grid (A := A) O.τ.strict (by decide : 1 < 3)
    ?_ ?_ ?_ ?_
  · filter_upwards [near] with q hq
    change O.τ.tick '' Iio (min (length q) 3) = _
    rw [(full (Ioo_subset_Icc_self hq)).2]
    rfl
  · filter_upwards [near] with q hq
    have ha := ActivationScoreTests.sampled_first (Ioo_subset_Icc_self hq)
    rw [ite_eq_right hq.1.ne'] at ha
    simpa using ha.1.2
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [r₀]
    linarith [hp.1]
  · intro i hi
    obtain rfl : i = 0 := by omega
    simp_rw [r₀]
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)

theorem flat_grid (hp : p ∈ Ioo (1 / 2 : ℝ) (3 / 4)) (hd : A.RealizesNear D p) :
    HasDerivAt D 0 p := by
  have h : A.RealizesNear (fun _ ↦ 1) p := by
    have hs := stable hp
    filter_upwards [show ∀ᶠ q in 𝓝 p, (A.observe q).Score ((A.observe q).margin (O.τ.tick 1))
      from hs] with q hq
    have he : (A.observe q).margin (O.τ.tick 1) = 1 := by
      change (trial q).x (O.τ.tick 1) = 1
      norm_num [trial, path]
    rw [he] at hq
    exact hq
  exact (hasDerivAt_const p (1 : ℝ)).congr_of_eventuallyEq (hd.eventuallyEq h)

/-- The auxiliary clock in (5.11) is independent of the plant clock. -/
theorem measured_flow {x v : ℝ → ℝ} {a b t : ℝ} (hf : IsParameterFlow x v p a b)
    (ht : t ∈ Icc a b) (hp : x t ∈ Ioo (1 / 2 : ℝ) (3 / 4))
    (hd : B.RealizesNear D (x t)) :
    HasDerivWithinAt (D ∘ x) ((-1 / x t ^ 2) * v t) (Icc a b) t := by
  have g : B.RealizesNear (fun q ↦ 1 / q) (x t) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    exact (table (Ioo_subset_Icc_self hq)).2
  have h := reciprocal (show 0 < x t by linarith [hp.1])
  simpa [mul_comm] using hd.along_flow g h.hasFDerivAt hf ht

/-- The input comparison is the projection of the original QP, including
the CLF inequality and its scalar slack. -/
def projected (q : ℝ) : Set ℝ :=
  {u | ∃ δ, (O.problem q (2, (trial q).x 2)).Feasible (u, δ)}

theorem projected_eq (q : ℝ) : projected q = ActivationScoreTests.inputs q := by
  ext u
  constructor
  · rintro ⟨δ, hz⟩
    obtain ⟨hu, hv, _⟩ := Online.feasible_iff.mp hz
    exact ⟨hu, hv ()⟩
  · rintro ⟨hu, hv⟩
    refine ⟨O.S.clfValue O.V O.rate ((trial q).x 2) u,
      Online.feasible_iff.mpr ⟨hu, ?_, le_rfl⟩⟩
    rintro ⟨⟩
    exact hv

/-- Every larger gain in the slice has a strictly smaller physical score,
yet a strictly smaller feasible actuator set at the third decision. -/
theorem tighter {q : ℝ} (hp : p ∈ Icc (1 / 2 : ℝ) (3 / 4))
    (hq : q ∈ Icc (1 / 2 : ℝ) (3 / 4)) (hlt : p < q) :
    B.Verified (p, 1 / p) ∧ B.Verified (q, 1 / q) ∧ 1 / q < 1 / p ∧
      projected q ⊂ projected p := by
  refine ⟨physical_verified hp, physical_verified hq,
    one_div_lt_one_div_of_lt (by linarith [hp.1]) hlt, ?_⟩
  rw [projected_eq, projected_eq, ActivationScoreTests.input_set hp,
    ActivationScoreTests.input_set hq]
  have hbound : 1 - p * (1 - p) ≤ 13 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ p - 1 / 4 by linarith [hp.1])]
  have hstrict : 1 - p * (1 - p) < 1 - q * (1 - q) := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < p + q - 1 by linarith [hp.1])]
  refine ⟨Icc_subset_Icc hstrict.le le_rfl, fun h ↦ ?_⟩
  exact hstrict.not_ge (h (left_mem_Icc.mpr hbound)).1

end
end ActivationScoreChecks
