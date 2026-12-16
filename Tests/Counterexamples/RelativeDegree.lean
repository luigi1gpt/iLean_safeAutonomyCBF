module

import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! # Limits of structural relative degree (Definition 3.1)

A vanishing first row may persist at every order. Even when a second row
is nonzero, its value at a single point does not determine the second
output derivative of a trajectory passing through that point.
-/

open Set Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace RelativeDegreeCounterexample

noncomputable section

/-- The gain of x' = 1 + x u vanishes at just one point. -/
def variableGain : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 1
  g := ContinuousLinearMap.mul ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (ContinuousLinearMap.mul ℝ ℝ).lipschitzWith.locallyLipschitz

theorem all_rows_zero (b : ℝ → ℝ) : variableGain.lieG b 0 = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp [lieG, variableGain]

/-- Counterexample 31. For b(x) = x, every input row vanishes at zero,
even though the drift is nonzero there. -/
theorem no_finite_degree :
    variableGain.HasRelativeDegreeOn id {x | x ≠ 0} 1 ∧
    (∀ i : ℕ, variableGain.lieG (variableGain.iteratedLieF id i) 0 = 0) ∧
    ∀ D : Set ℝ, 0 ∈ D → ¬ ∃ m, variableGain.HasRelativeDegreeOn id D m := by
  refine ⟨hasRelativeDegreeOn_one_iff.mpr ⟨⟨1, one_ne_zero⟩, fun _ _ ↦ differentiableAt_id, ?_⟩,
    fun _ ↦ all_rows_zero _, ?_⟩
  · intro x hx h
    have he := DFunLike.congr_fun h 1
    exact hx (by simpa [lieG, variableGain, fderiv_id] using he)
  · rintro D hD ⟨m, hm⟩
    exact hm.leading 0 hD (all_rows_zero _)

/-- For x' = 1 + u and b(x) = x², the first row vanishes only at zero. -/
def unitGain : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 1
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b (x : ℝ) := x * x

theorem db (x : ℝ) : HasDerivAt b (x + x) x := by
  unfold b
  simpa [Pi.mul_def] using (hasDerivAt_id' x).mul (hasDerivAt_id' x)

theorem drift_b : unitGain.lieF b = fun x ↦ x + x := by
  funext x
  simp [lieF, (db x).deriv, unitGain]

theorem drift_deriv (x : ℝ) : HasDerivAt (unitGain.lieF b) 2 x := by
  rw [drift_b]
  simpa [one_add_one_eq_two, Pi.add_def] using (hasDerivAt_id' x).add (hasDerivAt_id' x)

theorem off_zero : unitGain.HasRelativeDegreeOn b {x | x ≠ 0} 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨⟨1, one_ne_zero⟩, fun x _ ↦ (db x).differentiableAt, ?_⟩
  intro x hx h
  have he := DFunLike.congr_fun h 1
  have hz : x + x = 0 := by simpa [lieG, unitGain, fderiv_eq_deriv_mul, (db x).deriv] using he
  exact hx (add_self_eq_zero.mp hz)

theorem at_zero : unitGain.HasRelativeDegreeOn b {0} 2 := by
  refine ⟨singleton_nonempty _, zero_lt_two, ?_, ?_, ?_⟩
  · intro i hi x _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (db x).differentiableAt
    · exact (drift_deriv x).differentiableAt
  · intro i hi x hx
    have hi₀ : i = 0 := by omega
    subst i
    obtain rfl : x = 0 := hx
    change unitGain.lieG b 0 = 0
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp [lieG, unitGain, (db 0).deriv]
  · intro x _ h
    change unitGain.lieG (unitGain.lieF b) x = 0 at h
    have he := DFunLike.congr_fun h 1
    change fderiv ℝ (unitGain.lieF b) x 1 = 0 at he
    norm_num [fderiv_eq_deriv_mul, (drift_deriv x).deriv] at he

/-- The two disjoint regions carry different structural degrees. Every
neighborhood of zero meets both, so no degree works on such a neighborhood. -/
theorem no_uniform_near_zero (D : Set ℝ) (hD : D ∈ 𝓝 0) :
    ¬ ∃ m, unitGain.HasRelativeDegreeOn b D m := by
  rintro ⟨m, h⟩
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hD
  have hpos := half_pos hε
  have hm : ε / 2 ∈ D := by
    apply he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact half_lt_self hε
  have hm₁ := h.unique_of_mem off_zero hm hpos.ne'
  have hm₂ := h.unique_of_mem at_zero (mem_of_mem_nhds hD) (mem_singleton 0)
  omega

def path (t : ℝ) : ℝ := 2 * t

theorem path_deriv (t : ℝ) : HasDerivAt path 2 t := by
  unfold path
  simpa using (hasDerivAt_id' t).const_mul 2

theorem path_solution : IsSolutionOn (unitGain.closedLoop fun _ ↦ 1) path univ := by
  intro t _
  simpa [closedLoop, unitGain, one_add_one_eq_two] using
    (path_deriv t).hasDerivWithinAt (s := univ)

theorem actual_second : iteratedDerivWithin 2 (b ∘ path) univ 0 = 8 := by
  have first : deriv (b ∘ path) = fun t ↦ (path t + path t) * 2 := by
    funext t
    exact ((db (path t)).comp t (path_deriv t)).deriv
  change iteratedDerivWithin (0 + 1 + 1) (b ∘ path) univ 0 = 8
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_zero,
    derivWithin_univ, derivWithin_univ, first]
  have hd := ((path_deriv 0).add (path_deriv 0)).mul_const 2
  norm_num [Pi.add_def] at hd
  exact hd.deriv

theorem formal_second :
    unitGain.iteratedLieF b 2 (path 0) +
      unitGain.lieG (unitGain.iteratedLieF b 1) (path 0) 1 = 4 := by
  change fderiv ℝ (unitGain.lieF b) (path 0) 1 + fderiv ℝ (unitGain.lieF b) (path 0) 1 = 4
  norm_num [fderiv_eq_deriv_mul, (drift_deriv _).deriv]

/-- Counterexample 32. Under u = 1, the path x(t) = 2t crosses the singleton.
At time zero the second output derivative is 8 and the affine expression gives 4.
The trajectory leaves the region required by the higher-derivative theorem. -/
theorem isolated_degree_mismatch :
    unitGain.HasRelativeDegreeOn b {0} 2 ∧
    IsSolutionOn (unitGain.closedLoop fun _ ↦ 1) path univ ∧ path 0 ∈ ({0} : Set ℝ) ∧
    ¬ MapsTo path univ {0} ∧
    iteratedDerivWithin 2 (b ∘ path) univ 0 ≠
      unitGain.iteratedLieF b 2 (path 0) +
        unitGain.lieG (unitGain.iteratedLieF b 1) (path 0) 1 := by
  refine ⟨at_zero, path_solution, by simp [path], ?_, ?_⟩
  · intro h
    have hbad := h (mem_univ 1)
    norm_num [path] at hbad
  · rw [actual_second, formal_second]
    norm_num

end

end RelativeDegreeCounterexample
