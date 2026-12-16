module

import ILeanSafeAutonomyCBF.HOCBF.HOBF
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 34: an order-two HOBF can fail to preserve the intersection

The field is x' = 1, the gains are identities, and the barrier is
exp(-x) (1 - max(x, 0)^3). The initial state -1 is an interior point.
-/

open Set Topology SafeAutonomyCBF

namespace HOBFCounterexample

noncomputable section

/-- Both sides give zero derivative at the splice for every exponent at least two. -/
theorem positivePart_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ max u 0 ^ (n + 2))
      (((n + 2 : ℕ) : ℝ) * max x 0 ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_right h.le, zero_pow (Nat.succ_ne_zero _), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    rw [max_eq_right (le_of_lt hu), zero_pow (Nat.succ_ne_zero _)]
  · rw [max_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ (n + 2)) 0 0 := by
      simpa using hasDerivAt_pow (n + 2) (0 : ℝ)
    apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro u hu
      rw [max_eq_right hu, zero_pow (Nat.succ_ne_zero _)]
    · apply hp.hasDerivWithinAt.congr_of_mem _ le_rfl
      intro u hu
      rw [max_eq_left hu]
  · rw [max_eq_left h.le]
    apply (hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    rw [max_eq_left (le_of_lt hu)]

theorem cubic_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ max u 0 ^ 3) (3 * max x 0 ^ 2) x := by
  simpa using positivePart_deriv 1 x

theorem square_deriv (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ max u 0 ^ 2) (2 * max x 0) x := by
  simpa using positivePart_deriv 0 x

theorem cubic_smooth : ContDiff ℝ 2 (fun u : ℝ ↦ max u 0 ^ 3) := by
  have hs : ContDiff ℝ 1 (fun u : ℝ ↦ max u 0 ^ 2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (square_deriv u).differentiableAt, ?_⟩
    rw [show deriv (fun u : ℝ ↦ max u 0 ^ 2) = _ from funext fun u ↦ (square_deriv u).deriv]
    exact continuous_const.mul (continuous_id.max continuous_const)
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun u ↦ (cubic_deriv u).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun u : ℝ ↦ max u 0 ^ 3) = _ from funext fun u ↦ (cubic_deriv u).deriv]
  exact contDiff_const.mul hs

def field (_ : ℝ × ℝ) : ℝ := 1

def b (p : ℝ × ℝ) := Real.exp (-p.2) * (1 - max p.2 0 ^ 3)

def first (p : ℝ × ℝ) := -3 * Real.exp (-p.2) * max p.2 0 ^ 2

def second (p : ℝ × ℝ) := -6 * Real.exp (-p.2) * max p.2 0

theorem b_smooth : ContDiff ℝ 2 b :=
  contDiff_snd.neg.exp.mul (contDiff_const.sub (cubic_smooth.comp contDiff_snd))

theorem first_diff (p : ℝ × ℝ) : DifferentiableAt ℝ first p :=
  (differentiableAt_const _).mul differentiableAt_snd.neg.exp |>.mul
    ((square_deriv p.2).differentiableAt.comp p differentiableAt_snd)

theorem first_formula (p : ℝ × ℝ) : totalDerivative field b p + b p = first p := by
  rw [totalDerivative_eq _ ((b_smooth.differentiable (by decide)) p)]
  change deriv (fun _ : ℝ ↦ b p) p.1 +
    deriv (fun x : ℝ ↦ Real.exp (-x) * (1 - max x 0 ^ 3)) p.2 + b p = first p
  erw [deriv_const, (((hasDerivAt_id' p.2).neg.exp).mul ((cubic_deriv p.2).const_sub 1)).deriv]
  unfold b first
  simp only [Pi.neg_apply]
  ring

theorem second_formula (p : ℝ × ℝ) : totalDerivative field first p + first p = second p := by
  rw [totalDerivative_eq _ (first_diff p)]
  change deriv (fun _ : ℝ ↦ first p) p.1 +
    deriv (fun x : ℝ ↦ -3 * Real.exp (-x) * max x 0 ^ 2) p.2 + first p = second p
  erw [deriv_const, ((((hasDerivAt_id' p.2).neg.exp).const_mul (-3)).mul (square_deriv p.2)).deriv]
  unfold first second
  simp only [Pi.neg_apply]
  ring

theorem field_lipschitz : LocallyLipschitz field :=
  (LipschitzWith.const _).locallyLipschitz

theorem complete : IsForwardComplete field := by
  intro z
  refine ⟨fun t ↦ t + z, ?_, zero_add _⟩
  intro t _
  exact ((hasDerivAt_id' t).add_const z).hasDerivWithinAt

def path (t : ℝ) := t - 1

theorem solution : IsSolutionFrom field path 0 := by
  intro t _
  exact ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt

theorem first_nonneg_iff (t x : ℝ) : 0 ≤ first (t, x) ↔ x ≤ 0 := by
  unfold first
  change 0 ≤ -3 * Real.exp (-x) * max x 0 ^ 2 ↔ x ≤ 0
  constructor
  · intro h
    by_contra! hpos
    rw [max_eq_left hpos.le] at h
    exact (not_lt.mpr h) <| mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) (pow_pos hpos 2)
  · intro hx
    simp [max_eq_right hx]

theorem b_nonneg_iff (t x : ℝ) : 0 ≤ b (t, x) ↔ x ≤ 1 := by
  change 0 ≤ Real.exp (-x) * (1 - max x 0 ^ 3) ↔ x ≤ 1
  rw [mul_nonneg_iff_of_pos_left (Real.exp_pos _), sub_nonneg,
    pow_le_one_iff_of_nonneg (le_max_right x 0) (by decide), max_le_iff, and_iff_left zero_le_one]

theorem second_zero (t : ℝ) {x : ℝ} (hx : x ≤ 0) : second (t, x) = 0 := by
  simp [second, max_eq_right hx]

theorem initial_strict : 0 < b (0, path 0) := by
  simpa [b, path] using Real.exp_pos 1

theorem top_fails : second (2, path 2) < 0 := by
  norm_num [second, path]
  exact Real.exp_pos _

theorem b_negative : b (3, path 3) < 0 := by
  norm_num [b, path]
  exact Real.exp_pos _

def gains (_ : ℕ) : ℝ → ℝ := id

theorem psi_one : hobfPsi field b gains 1 = first := funext first_formula

theorem psi_two : hobfPsi field b gains 2 = second := by
  change hobfPsi field b gains (1 + 1) = second
  rw [hobfPsi_succ, psi_one]
  exact funext second_formula

theorem set_one (t : ℝ) : hobfSet field b gains 0 t = Iic 1 :=
  Set.ext fun x ↦ b_nonneg_iff t x

theorem set_two (t : ℝ) : hobfSet field b gains 1 t = Iic 0 := by
  ext x
  change 0 ≤ hobfPsi field b gains 1 (t, x) ↔ x ≤ 0
  rw [psi_one, first_nonneg_iff]

theorem intersection (t : ℝ) : hobfIntersection field b gains 2 t = Iic 0 := by
  ext x
  constructor
  · intro h
    exact set_two t ▸ h 1 (by decide)
  · intro hx i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [set_one]
      exact le_trans hx zero_le_one
    · rwa [set_two]

/-- The top inequality in Definition 3.2 holds everywhere on the intersection. -/
theorem certificate : IsHOBFWith field b gains 2 0 := by
  refine ⟨zero_lt_two, fun _ _ _ ↦ b_smooth.contDiffAt, ?_, ?_, ?_⟩
  · intro i hi
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact b_smooth.differentiable (by decide) _
    · rw [psi_one]
      exact first_diff _
  · intro t _ z hz
    rw [intersection] at hz
    rw [psi_two, second_zero t hz]

theorem hobf : IsHOBF field b 2 0 := ⟨gains, certificate⟩

theorem initial_interior : path 0 ∈ interior (hobfIntersection field b gains 2 0) := by
  rw [intersection, interior_Iic]
  norm_num [path]

/-- At the exit time both the active level and the top expression vanish. -/
theorem contact :
    path 1 ∈ hobfIntersection field b gains 2 1 ∧
    hobfPsi field b gains 1 (1, path 1) = 0 ∧ hobfPsi field b gains 2 (1, path 1) = 0 := by
  simp [intersection, path, psi_one, psi_two, first, second]

theorem first_negative_after_contact (u : ℝ) (hu : 1 < u) :
    hobfPsi field b gains 1 (u, path u) < 0 := by
  rw [psi_one, ← not_le, first_nonneg_iff]
  exact not_le.mpr (sub_pos.mpr hu)

/-- The same solution violates the full-trajectory hypothesis at t = 2. -/
theorem not_top_along : ¬ ∀ t ≥ (0 : ℝ), 0 ≤ hobfPsi field b gains 2 (t, path t) := by
  rw [psi_two]
  exact fun h ↦ top_fails.not_ge (h 2 zero_le_two)

theorem exits : path 2 ∉ hobfIntersection field b gains 2 2 := by
  rw [intersection]
  norm_num [path]

/-- Global solutions, an initial interior point and the book's intersection condition
still do not imply the forward invariance in Theorem 3.1. -/
theorem counterexample :
    LocallyLipschitz field ∧ IsForwardComplete field ∧
    IsHOBFWith field b gains 2 0 ∧
    path 0 ∈ interior (hobfIntersection field b gains 2 0) ∧
    ¬ IsTimeVaryingInvariantFrom field (hobfIntersection field b gains 2) 0 := by
  refine ⟨field_lipschitz, complete, certificate, initial_interior, ?_⟩
  exact fun h ↦ exits (h path solution (interior_subset initial_interior) 2 zero_le_two)

end

end HOBFCounterexample
