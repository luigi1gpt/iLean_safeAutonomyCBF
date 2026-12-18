module

import ILeanSafeAutonomyCBF
import all IntegralDemo.HighOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A strict scaled lower bound on the downstream second-order plant

With x′ = y − x, y′ = −u and |u| ≤ 1 the exact margin is B = y + 1.
For y ≤ 1/4 the level L = y + 1/4 satisfies 2 L < B. Its row with gain
2 id splits as (y − u) + (y + 1/2). We test a static point, the maximizing
input −1 on [0, 1/4], and the equilibrium input 0 on an arbitrary horizon.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open IntegralDemo.HighOrder (State S b α path first corner barrier solution)

namespace IntegralDemo.Comparison

noncomputable section

def X : Set State := {z | z.2 ≤ 1 / 4}
def L : State → ℝ := fun z ↦ z.2 + 1 / 4
def ψ : State → ℝ := fun z ↦ z.2 + 1 / 2

private theorem dL (z : State) : fderiv ℝ L z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_snd.add_const (1 / 4 : ℝ)).fderiv

private theorem dψ (z : State) : fderiv ℝ ψ z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_snd.add_const (1 / 2 : ℝ)).fderiv

theorem strict_bound (z : State) (hz : z ∈ X) :
    2 * L z < S.highFeasibilityBarrier b α 1 (-1) z := by
  change z.2 ≤ 1 / 4 at hz
  rw [barrier]
  unfold L
  linarith

theorem comparison : S.HighFeasibilityComparison b α 1 (-1) X L ψ 2 := by
  refine ⟨⟨corner.1, fun z _ ↦ corner.2 z (mem_univ _)⟩, zero_lt_two,
    fun z hz ↦ (strict_bound z hz).le, ?_, ?_⟩
  · intro z _ u
    rw [first]
    simp [L, ψ, cbfValue, lieF, lieG, dL, fderiv_snd, S, α]
    ring
  · intro z _
    simp [lieF, lieG, dψ, S]

private theorem unit_gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

private theorem level_smooth : ContDiff ℝ 1 L := contDiff_snd.add contDiff_const
private theorem candidate_smooth : ContDiff ℝ 1 ψ := contDiff_snd.add contDiff_const

/-- A negative lower bound coexists with joint feasibility. -/
theorem conservative (t : ℝ) :
    let z : State := (0, -1 / 2)
    L z < 0 ∧ ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∩ S.safeInputs ψ id z,
      u ∈ S.safeInputs L (fun r ↦ 2 * r) z := by
  intro z
  have hz : z ∈ X := by change z.2 ≤ 1 / 4; norm_num [z]
  have hp : 0 ≤ ψ z := by norm_num [ψ, z]
  refine ⟨by norm_num [L, z], (comparison.common_iff hz hp unit_gain t).mp ?_⟩
  rw [barrier]
  norm_num [z]

/-- Whenever the candidate is nonnegative on X, the maximizing input itself works. -/
theorem selected (t : ℝ) (z : State) (hz : z ∈ X) (hp : 0 ≤ ψ z) :
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∩ S.safeInputs ψ id z ∧
      (-1 : ℝ) ∈ S.safeInputs L (fun r ↦ 2 * r) z := by
  refine comparison.corner_mem hz ?_ hp unit_gain t
  rw [barrier]
  unfold ψ at hp
  linarith

/-- A fixed maximizing input constructs a joint signal on the domain of comparison. -/
theorem extremal :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 ≤ ψ (path t) ∧ 0 ≤ L (path t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t) ∩ S.safeInputs ψ id (path t) ∧
      (-1 : ℝ) ∈ S.safeInputs L (fun r ↦ 2 * r) (path t) :=
  comparison.corner_solution (solution _) (fun _ ht ↦ ht.2)
    (by norm_num [L, path]) (by norm_num [ψ, path])
    (fun _ _ ↦ level_smooth.differentiable_one _)
    (fun _ _ ↦ candidate_smooth.differentiable_one _) unit_gain

/-- Infer pointwise feasibility from the lower level and its row alone. -/
theorem available :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t)).Nonempty := by
  refine hocbfInputs_nonempty_on_of_lower_bound comparison.corner comparison.pos.le
    comparison.lower (solution _) (fun _ ht ↦ ht.2) (by norm_num [L, path]) level_smooth
    (β := fun r ↦ 2 * r) (fun _ hr ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le) ?_
  intro t ht
  simp [L, cbfValue, lieF, lieG, dL, S, path]
  linarith [ht.1]

/-- A different input satisfies the original and candidate rows at equilibrium. -/
theorem equilibrium (T : ℝ) :
    ∀ _ ∈ Icc 0 T, 0 ≤ ψ (0, 0) ∧ 0 ≤ L (0, 0) ∧
      (0 : ℝ) ∈ S.safeInputs L (fun r ↦ 2 * r) (0, 0) := by
  have hy : IsSolutionOn (S.closedLoop fun _ ↦ 0) (fun _ ↦ (0, 0)) (Icc 0 T) := by
    intro t _
    have he : S.closedLoop (fun _ ↦ 0) (t, (0, 0)) = 0 := by
      ext <;> simp [closedLoop, S]
    rw [he]
    exact hasDerivWithinAt_const _ _ _
  have hz : ((0, 0) : State) ∈ X := by change (0 : ℝ) ≤ 1 / 4; norm_num
  refine comparison.preserve hy (fun _ _ ↦ hz) (by norm_num [L]) (by norm_num [ψ])
    level_smooth candidate_smooth (αu := id) (fun _ h ↦ h.le) ?_
  intro t _
  have hu : (0 : ℝ) ∈ S.inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩
  refine ⟨⟨hu, ?_⟩, hu, ?_⟩
  · rw [hocbfValue_eq_cbfValue_last, first]
    simp [cbfValue, lieF, fderiv_snd, S, α]
  · norm_num [cbfValue, lieF, dψ, S, ψ]

end

end IntegralDemo.Comparison

namespace IntegralDemo.Comparison

noncomputable section

/-! ## Pointwise lower bounds with an interior witness

At every state in X the witness −3/4 suffices. It is strictly worse than
−1 for the last row, and it differs from both applied inputs below.
-/

private theorem lastRow (z : State) (u : ℝ) :
    S.cbfValue (S.autonomousPsi b α 1) (α 1) z u = z.2 - u := by
  rw [first]
  simp [cbfValue, lieF, lieG, fderiv_snd, S, α, sub_eq_add_neg, add_comm]

theorem interiorWitness (z : State) (hz : z ∈ X) :
    let H := S.cbfValue (S.autonomousPsi b α 1) (α 1) z
    (-3 / 4 : ℝ) ∈ S.inputs ∧ 2 * L z ≤ H (-3 / 4) ∧ H (-3 / 4) < H (-1) ∧
      (-3 / 4 : ℝ) ≠ 0 := by
  change z.2 ≤ 1 / 4 at hz
  dsimp only
  rw [lastRow, lastRow]
  exact ⟨by norm_num [S], by unfold L; linarith, by linarith, by norm_num⟩

theorem interiorBound : S.HasFeasibilityLowerBound (S.autonomousPsi b α 1) (α 1) X L 2 := by
  refine .of_input (lo := -3 / 4) (by norm_num [S]) zero_le_two ?_
  exact fun z hz ↦ (interiorWitness z hz).2.1

/-- The boundary L = 0 still certifies feasibility. -/
theorem atBoundary (x : ℝ) :
    (S.safeInputs Prod.snd id (x, -1 / 4)).Nonempty := by
  have h := interiorBound.feasible (x := (x, -1 / 4)) (by norm_num [X]) (by norm_num [L])
  rw [first] at h
  exact h

/-- First-order use on the moving path with applied input −1. -/
theorem alongPath :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 ≤ L (path t) ∧
      (S.safeInputs Prod.snd id (path t)).Nonempty := by
  have h := interiorBound
  rw [first] at h
  refine h.along (solution _) (fun _ ht ↦ ht.2) (by norm_num [L, path]) level_smooth
    (β := id) (fun _ hr ↦ hr.le) ?_
  intro t ht
  simp [L, cbfValue, lieF, lieG, dL, S, path]
  linarith [ht.1]

/-- Every point on the diagonal is an equilibrium for zero input. -/
theorem zeroSolution (T r : ℝ) :
    IsSolutionOn (S.closedLoop fun _ ↦ 0) (fun _ ↦ (r, r)) (Icc 0 T) := by
  intro t _
  have he : S.closedLoop (fun _ ↦ 0) (t, (r, r)) = 0 := by
    ext <;> simp [closedLoop, S]
  rw [he]
  exact hasDerivWithinAt_const _ _ _

/-- Second-order use on the equilibrium solution with applied input zero. -/
theorem alongEquilibrium (T r : ℝ) (hr : r ∈ Icc (-1 / 4) (1 / 4)) :
    ∀ t ∈ Icc 0 T, 0 ≤ L (r, r) ∧
      (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, (r, r))).Nonempty := by
  have hi : 0 ≤ L (r, r) := by unfold L; dsimp only; linarith [hr.1]
  refine interiorBound.high_along (zeroSolution T r) (fun _ _ ↦ hr.2) hi
    level_smooth (β := id) (fun _ hr ↦ hr.le) ?_
  intro _ _
  simpa [cbfValue, lieF, dL, S] using hi

/-- The actual zero input preserves L but fails the last row at r = −1/4. -/
theorem appliedMayFail (T : ℝ) :
    ∀ t ∈ Icc 0 T, let z : State := (-1 / 4, -1 / 4)
      (0 : ℝ) ∈ S.safeInputs L id z ∧
      (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z)).Nonempty ∧
      (0 : ℝ) ∉ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) := by
  intro t ht z
  refine ⟨⟨⟨neg_one_lt_zero.le, zero_le_one⟩, ?_⟩,
    (alongEquilibrium T (-1 / 4) (by norm_num) t ht).2, ?_⟩
  · norm_num [cbfValue, lieF, dL, S, L, z]
  · rw [mem_hocbfInputs_iff, hocbfValue_eq_cbfValue_last, lastRow]
    norm_num [z]

end

end IntegralDemo.Comparison

namespace IntegralDemo.Comparison

noncomputable section

open IntegralDemo.HighOrder (αf φ smooth sign startB startφ conditions)

/-! ## Changing the command exactly at the endpoint

The path is generated with the constant input −1 up to time d. Switching to
+1 at d preserves the left limit of the state. For 0 < d < 1 the new command
violates the last row, even though −1 remains a legal witness at d.
-/

def switched (d : ℝ) (p : ℝ × State) : ℝ := if p.1 < d then -1 else 1

theorem switched_solution (d : ℝ) :
    IsSolutionOn (S.closedLoop (switched d)) path (Ico 0 d) := by
  intro t ht
  simpa [closedLoop, switched, ht.2] using
    ((solution d).mono Ico_subset_Icc_self t ht)

/-- Including d in the equation for this feedback would impose the wrong derivative. -/
theorem switched_not_closed {d : ℝ} (hd : 0 < d) :
    ¬ IsSolutionOn (S.closedLoop (switched d)) path (Icc 0 d) := by
  intro h
  have ht := right_mem_Icc.mpr hd.le
  have hu := uniqueDiffOn_Icc hd d ht
  have he := ((h d ht).derivWithin hu).symm.trans ((solution d d ht).derivWithin hu)
  have hv := congrArg Prod.snd he
  norm_num [closedLoop, switched, S] at hv

private theorem pathContinuous : Continuous path :=
  ((continuous_id.sub continuous_const).add
    (Real.continuous_exp.comp continuous_id.neg)).prodMk continuous_id

private theorem rowValue {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (t, path t) (-1) := by
  rw [hocbfValue_eq_cbfValue_last, lastRow]
  exact sub_nonneg.mpr (neg_one_lt_zero.le.trans ht)

private theorem residualValue {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    0 ≤ S.highFeasibilityResidual b α 1 (-1) αf (path t) u := by
  rw [HighOrder.residual]
  exact add_nonneg ht zero_le_two

theorem switched_row_fails {d : ℝ} (hd : d < 1) :
    switched d (d, path d) ∈ S.inputs ∧
    switched d (d, path d) ∉ S.hocbfInputs (b ∘ Prod.snd) α 2 (d, path d) := by
  simp only [switched, lt_self_iff_false, ite_false]
  refine ⟨⟨neg_one_lt_zero.le.trans zero_le_one, le_rfl⟩, fun hm ↦ ?_⟩
  have he := hm.2
  rw [hocbfValue_eq_cbfValue_last, lastRow] at he
  exact (sub_neg.mpr hd).not_ge he

/-- With no switch, use the two numerical inequalities on the closed interval. -/
theorem closed_values (d : ℝ) :
    ∀ t ∈ Icc 0 d, 0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t) :=
  highBarrier_of_values corner.1 (solution d) startB smooth sign
    (fun _ ht ↦ rowValue ht.1) (fun _ ht ↦ residualValue ht.1 _)

private theorem switched_row {t d : ℝ} (ht : t ∈ Ico 0 d) :
    0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (t, path t) (switched d (t, path t)) := by
  simpa [switched, ht.2] using rowValue ht.1

/-- Check both row values only while the first command is active. -/
theorem switched_values (d : ℝ) :
    ∀ t ∈ Icc 0 d, 0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t) :=
  highBarrier_of_values_Ico corner.1 (switched_solution d)
    pathContinuous.continuousWithinAt startB smooth sign (fun _ ↦ switched_row)
    (fun _ ht ↦ residualValue ht.1 _)

/-- Enforce the candidate inequality in place of assuming its sign. -/
theorem switched_candidate (d : ℝ) :
    ∀ t ∈ Icc 0 d, 0 ≤ φ (path t) ∧ 0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t) := by
  refine conditions.high_preserve_of_values_Ico corner.1 (switched_solution d)
    pathContinuous.continuousWithinAt (fun _ _ ↦ mem_univ _) startB startφ smooth
    (contDiff_snd.add contDiff_const) sign (αu := id) (fun _ hr ↦ hr.le) (fun _ ↦ switched_row) ?_
  intro t ht
  unfold φ
  simp [cbfValue, lieF, lieG, fderiv_add_const, fderiv_snd, S, switched, ht.2, path]
  linarith [ht.1]

/-- Alternatively pass to the limit using only the margin. The interior
witness 0 on [0,d) differs from both the corner and the command at d.
The comparison domain y < d excludes the endpoint. -/
theorem endpoint_from_witness {d : ℝ} (hd : 0 < d) :
    0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path d) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (d, path d) := by
  have hc : S.IsFeasibilityCorner (S.autonomousPsi b α 1) {z | z.2 < d} (-1) :=
    ⟨corner.1, fun z _ ↦ corner.2 z (mem_univ _)⟩
  refine hc.high_endpoint_of_nonempty_Ico hd (fun _ ht ↦ ht.2)
    (smooth.continuous.comp pathContinuous).continuousWithinAt ?_
  intro t ht
  refine ⟨0, ⟨neg_one_lt_zero.le, zero_le_one⟩, ?_⟩
  rw [hocbfValue_eq_cbfValue_last, lastRow, sub_zero]
  exact ht.1

/-- The endpoint admits −1 while the new physical input +1 fails the last row. -/
theorem endpoint_switch {d : ℝ} (hd : 0 < d) (h : d < 1) :
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (d, path d) ∧
    switched d (d, path d) ∈ S.inputs ∧
    switched d (d, path d) ∉ S.hocbfInputs (b ∘ Prod.snd) α 2 (d, path d) :=
  ⟨(switched_values d d (right_mem_Icc.mpr hd.le)).2, switched_row_fails h⟩

end

end IntegralDemo.Comparison
