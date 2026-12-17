module

import ILeanSafeAutonomyCBF
import all Tests.Counterexamples.AuxiliaryBounds
import all Tests.AuxiliaryInitial
import all Tests.Counterexamples.AuxiliaryUnbounded
import all Tests.IntegralBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # From bounded physical inputs to bounds on the auxiliary state

The two second-order systems use identity gains. Both can be inverted
at every actual pair of levels, but only one admits a continuous inverse
on the entire compact level box.
-/

open Set Filter SafeAutonomyCBF

noncomputable section

namespace AuxiliaryInitial

open Examples.DoubleIntegrator AuxiliaryBoundsCounterexample

theorem paired : B.HasPairedLinearGains (fun _ _ ↦ 1) := by
  intro j s i _ r
  exact (one_mul r).symm

/-- The two lower levels are z and z+w. Their inverse is continuous
even at the boundary of the level box. -/
theorem reconstruction : B.HasLevelReconstruction integrator (fun _ _ ↦ 1) 0 := by
  let i : Σ j, Fin (B.order j) := ⟨(), 0, by decide⟩
  let j : Σ j, Fin (B.order j) := ⟨(), 1, by decide⟩
  refine ⟨fun r ↦ (r i, r j - r i), ((continuous_apply i).prodMk
    ((continuous_apply j).sub (continuous_apply i))).continuousOn, ?_⟩
  intro t _ x _
  change (B.margin () false (t, x),
    integrator.hocbfPsi (B.margin () false) unitGain 1 (t, x) -
      B.margin () false (t, x)) = x
  rw [lower, first]
  ext <;> simp [line]

theorem bounded_from_levels {x : ℝ × ℝ} (hx : x ∈ B.region integrator 0) :
    IsStateBoundedFrom (orbit x) 0 :=
  chains.stateBoundedFrom_of_reconstruction paired reconstruction sign (solution x)
    (by rwa [initial]) (fun _ _ ↦ feasible _)

end AuxiliaryInitial

namespace AuxiliaryUnbounded

theorem paired : B.HasPairedLinearGains (fun _ _ ↦ 1) := by
  intro j s i _ r
  exact (one_mul r).symm

theorem stays : ∀ t ≥ (0 : ℝ), path t ∈ B.region S t :=
  chains.stays sign solution initial (fun t _ ↦ feasible t)

theorem bounded_levels (t : ℝ) (ht : 0 ≤ t) :
    B.levels S (t, path t) ∈ B.levelBox (fun _ _ ↦ 1) :=
  paired.mem_region_iff.mp (stays t ht)

/-- Even knowing the complete pair of lower levels determines w at each
finite state. The difference of the two levels is exp(-w). -/
theorem pointwise_inverse (t : ℝ) (x : ℝ × ℝ) :
    -Real.log (B.levels S (t, x) ⟨(), 0, by decide⟩ -
      B.levels S (t, x) ⟨(), 1, by decide⟩) = x.2 := by
  change -Real.log (B.margin () false (t, x) -
    S.hocbfPsi (B.margin () false) gains 1 (t, x)) = x.2
  rw [lower, first]
  have he : line 1 0 (t, x) - (1 * -Real.exp (-x.2) + (1 * x.1 + 0)) =
      Real.exp (-x.2) := by simp [line]
  rw [he, Real.log_exp, neg_neg]

theorem unbounded : ¬ IsStateBoundedFrom path 0 := by
  rintro ⟨M, hM⟩
  obtain ⟨t, ht, hm⟩ := (eventually_ge_atTop (0 : ℝ) |>.and (hidden.eventually
    (eventually_gt_atTop M))).exists
  have h : ‖(path t).2‖ ≤ ‖path t‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  exact hm.not_ge ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact h.trans (hM t ht)))

/-- No continuous reconstruction on the closed box can recover this state. -/
theorem no_reconstruction : ¬ B.HasLevelReconstruction S (fun _ _ ↦ 1) 0 :=
  fun hr ↦ unbounded (hr.stateBoundedFrom paired stays)

/-- In this model the size of the input coefficient is exp(-w). A uniform
positive lower bound, together with the level constraints, is exactly what
is needed to bound the complete state. No such equivalence is claimed for
arbitrary auxiliary dynamics. -/
theorem bounded_iff_uniform_coefficient {a : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ∀ t ≥ a, x t ∈ B.region S t) :
    IsStateBoundedFrom x a ↔ ∃ δ > (0 : ℝ), ∀ t ≥ a, δ ≤ Real.exp (-(x t).2) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨Real.exp (-M), Real.exp_pos _, fun t ht ↦ Real.exp_le_exp.mpr (neg_le_neg ?_)⟩
    have hw : ‖(x t).2‖ ≤ M := le_trans (by rw [Prod.norm_def]; exact le_max_right _ _) (hM t ht)
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hw)
  · rintro ⟨δ, hδ, he⟩
    refine ⟨max 3 (-Real.log δ), fun t ht ↦ ?_⟩
    have hz : (x t).1 ∈ Icc (0 : ℝ) 3 :=
      AuxiliaryBounds.region_subset_box (fun j ↦ (chains j false).degree.pos) (hx t ht) ()
    have hm : 0 ≤ S.hocbfPsi (B.margin () false) gains 1 (t, x t) :=
      hx t ht () false 1 (by decide)
    rw [lower, first] at hm
    simp only [one_mul, add_zero] at hm
    have hl := Real.log_le_log hδ (he t ht)
    rw [Real.log_exp] at hl
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1,
      abs_le]
    refine ⟨hz.2.trans (le_max_left _ _), ?_, le_trans (by linarith only [hl]) (le_max_right _ _)⟩
    linarith [le_max_left (3 : ℝ) (-Real.log δ), hz.2, Real.add_one_le_exp (-(x t).2)]

theorem no_uniform_coefficient :
    ¬ ∃ δ > (0 : ℝ), ∀ t ≥ (0 : ℝ), δ ≤ Real.exp (-(path t).2) :=
  fun he ↦ unbounded ((bounded_iff_uniform_coefficient stays).mpr he)

/-- Counterexample 51. All initial levels are strictly positive. The same
input satisfies both sides of (3.18) throughout an existing global solution.
The full state still has no time-uniform bound. -/
theorem counterexample :
    B.HasChains S 0 ∧ B.SignCondition ∧ IsCompact S.inputs ∧ ContDiff ℝ 1 feedback ∧
    IsForwardComplete (S.closedLoop feedback) ∧
    IsSolutionFrom (S.closedLoop feedback) path 0 ∧ path 0 = (2, 0) ∧
    (∀ s i, i < 2 → 0 < S.hocbfPsi (B.margin () s) (B.gain () s) i (0, path 0)) ∧
    (∀ t ≥ (0 : ℝ), feedback (t, path t) ∈ B.inputs S (t, path t) ∧
      path t ∈ B.region S t ∧ (path t).1 ∈ Icc (1 : ℝ) 2) ∧
    B.CoordinatesBoundedFrom path 0 ∧ Tendsto (fun t ↦ (path t).2) atTop atTop ∧
    ¬ IsStateBoundedFrom path 0 :=
  ⟨chains, sign, compact_inputs, smooth, complete, solution, initial_state, strict_initial,
    fun t ht ↦ ⟨feasible t, stays t ht, physical ht⟩,
    chains.coordinatesBoundedFrom sign solution initial (fun t _ ↦ feasible t),
    hidden, unbounded⟩

end AuxiliaryUnbounded

namespace IntegralBarrierChecks

open Examples.IntegralBarrier

/-- The order-one auxiliary block is its own physical coordinate. -/
theorem auxiliary_bounded :
    W.bounds.CoordinatesBoundedFrom (fun t ↦ (path t).2) 0 ∧
    IsStateBoundedFrom (fun t ↦ (path t).2) 0 := by
  have hp : W.bounds.HasPairedLinearGains (fun _ _ ↦ 1) := by
    intro _ _ i hi
    change i + 1 < 1 at hi
    omega
  have hr : W.bounds.HasLevelReconstruction W.aux (fun _ _ ↦ 1) 0 := by
    let i : Σ j, Fin (W.bounds.order j) := ⟨(), 0, by decide⟩
    refine ⟨fun r ↦ r i, (continuous_apply i).continuousOn, ?_⟩
    intro t _ z _
    exact sub_zero z
  have hb := Examples.IntegralBounds.bounds_sign 0 1
  exact ⟨(certificate 0).coordinatesBoundedFrom (fun _ _ _ hn ↦ hn.le) hb
    solution start (fun _ _ ↦ selection _),
    (certificate 0).auxiliaryStateBoundedFrom hp hr (fun _ _ _ hn ↦ hn.le) hb
      solution start (fun _ _ ↦ selection _)⟩

end IntegralBarrierChecks
end
