module

import ILeanSafeAutonomyCBF
import all IntegralDemo.PACBF

/-! # Apply Theorem 6.2 from a separate Lake project

The prior integral example supplies a genuine trajectory and a controller.
Only the public entry point is used for library results.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF IntegralDemo.ParameterAdaptive

namespace IntegralDemo.StrictPACBF

noncomputable section

private theorem start : 0 < D.b (path 0).1 := by
  change (0 : ℝ) < 0 + 1
  simp

/-- The physical conclusion also holds with the zero terminal weight. -/
theorem physical : ∀ t ≥ (0 : ℝ), 0 < (path t).1 :=
  certificate.physical_pos regular signs solution initial start
    (r := fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ ⟨0, fun _ _ ↦ le_rfl⟩)
    (fun t _ ↦ executes t (path t))

/-- Feed a fixed admissible trajectory to both directions of the equivalence. -/
theorem selection :
    (∀ t ≥ (0 : ℝ), ∀ j < D.m, 0 < psi S A D j (path t)) ↔
    ∃ r : ℝ → ℝ, ContinuousOn r (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ r t ∧ k (t, path t) ∈
        PACBF.inputs S A D (value S A D) t (path t) (r t) := by
  apply certificate.strict_iff regular signs solution initial.2 _
    (fun t _ ↦ admissible t (path t))
  · simp only [row, zero_mul, add_zero]
    exact continuousOn_const
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact start

example : ∃ r : ℝ → ℝ, BoundedWeight 0 r ∧
    ∀ t ≥ 0, 0 ≤ r t ∧ k (t, path t) ∈
      PACBF.inputs S A D (value S A D) t (path t) (r t) := by
  obtain ⟨r, hc, he⟩ := selection.mp (by
    intro t ht j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact physical t ht)
  exact ⟨r, boundedWeight_of_continuousOn hc, he⟩

example : ∀ t ≥ (0 : ℝ), ∀ j < D.m, 0 < psi S A D j (path t) :=
  selection.mpr ⟨fun _ ↦ 0, continuousOn_const, fun t _ ↦ ⟨le_rfl, executes t (path t)⟩⟩

private theorem gain : ClassKOn id (Ici (0 : ℝ)) := certificate.gain 0 Nat.one_pos

/-- At a positive level the ratio is exact. A zero level needs its own test. -/
example (x v c : ℝ) (hx : 0 < x) :
    max 0 (-v / x) ≤ c ↔ 0 ≤ c ∧ 0 ≤ v + c * x :=
  requiredWeight_le_iff gain hx

example : ¬∃ c : ℝ, 0 ≤ c ∧ 0 ≤ -1 + c * id 0 := by
  rw [exists_weight_iff gain le_rfl]
  simp

example (d : ℝ) (hd : 0 ≤ d) :
    ∃ p : ℕ → ℝ, (∀ j, 0 < p j) ∧
      (∀ j < 2, Differentiable ℝ (constantLevel (fun t ↦ t + 1) p j)) ∧
      (∀ j < 2, 0 < constantLevel (fun t ↦ t + 1) p j 0) ∧
      ∀ t ∈ Icc (0 : ℝ) d, 0 ≤ constantLevel (fun t ↦ t + 1) p 2 t :=
  (positive_iff_exists_constantChain (by decide : 0 < 2) hd
    (contDiff_id.add contDiff_const)).mp fun _ ht ↦ add_pos_of_nonneg_of_pos ht.1 zero_lt_one

/-- The velocity is one, so the least permissible ceiling is zero. -/
example (M : ℝ) :
    (∃ p : ℝ → ℝ, ∀ t ∈ Ici (0 : ℝ),
      p t ∈ Icc 0 M ∧ 0 ≤ 1 + p t * (path t).1) ↔ 0 ≤ M := by
  refine (bounded_selection_iff (T := Ici 0) (M := M) (y := fun t ↦ (path t).1)
    (dy := fun _ ↦ 1) gain physical).trans ?_
  constructor
  · exact fun h ↦ (le_max_left _ _).trans (h 0 le_rfl)
  · intro h t ht
    exact max_le h ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one)
      (physical t ht).le).trans h)

/-- Compare the actual solution to the exponential lower estimate directly. -/
example (d : ℝ) : ∀ t ∈ Icc 0 d, Real.exp (-(1 * 1) * (t - 0)) * (path 0).1 ≤ (path t).1 := by
  exact weighted_exp_lower_on (y := fun t ↦ (path t).1) (dy := fun _ ↦ 1)
    (p := fun _ ↦ 0) (α := id) zero_lt_one zero_lt_one
    (fun t _ ↦ ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt)
    (fun _ _ ↦ (one_mul _).symm.le) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun t ht ↦ (physical t ht.1).le) (by simp)

end

end IntegralDemo.StrictPACBF
