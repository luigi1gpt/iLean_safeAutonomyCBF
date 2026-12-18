module

import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Definition 4.1 on the bounded scalar integrator

For U = [−1,0], the maximizing input is 0 and the feasibility barrier
coincides with b(x) = x. Contrast a certified one-second step with a
two-second hold of an optimal decision checked only at the sample.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace FeasibilityStepTests

noncomputable section

def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-1) 0
  sys := { integrator with
    inputs := (InputBox.scalar (-1) 0).inputs
    closed_inputs := (InputBox.scalar (-1) 0).isClosed_inputs }
  inputs_eq := rfl
  T := 2
  T_pos := zero_lt_two
  initial := 1
  target := 0
  running := fun s ↦ s ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 3
  ε_pos := by norm_num
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

def B := P.sys.feasibilityBarrier P.b D.α 0

def X := Iic (1 : ℝ)

theorem corner : P.sys.IsFeasibilityCorner P.b X 0 := by
  refine ⟨InputBox.mem_scalar.mpr ⟨neg_one_lt_zero.le, le_rfl⟩, fun x _ u hu ↦ ?_⟩
  change integrator.lieG id x u ≤ integrator.lieG id x 0
  simpa [lieG, integrator, fderiv_id] using (InputBox.mem_scalar.mp hu).2

theorem level : B = id := by
  funext x
  change integrator.cbfValue id id x 0 = x
  rw [value, zero_add]

theorem row (x u : ℝ) : P.sys.cbfValue B id x u = u + x := by
  rw [level]
  exact value x u

theorem feasible {x : ℝ} (hx : x ∈ X) : (D.pointwise x).IsFeasible ↔ 0 ≤ x := by
  rw [D.pointwise_isFeasible_iff, corner.feasible_iff hx]
  change 0 ≤ B x ↔ _
  rw [level, id_eq]

/-- The exact trajectory for a constant command on a closed segment. -/
theorem segment (x u τ : ℝ) :
    IsSolutionOn (P.sys.closedLoop fun _ ↦ u) (fun t ↦ x + t * u) (Icc 0 τ) := by
  intro t _
  change HasDerivWithinAt (fun s : ℝ ↦ x + s * u) (0 + u) (Icc 0 τ) t
  simpa using ((((hasDerivAt_id' t).mul_const u).const_add x).hasDerivWithinAt (s := Icc 0 τ))

/-- A feasible policy, with no optimality requirement on the selected input. -/
def half (x z : ℝ) : Prop := z = x / 2

theorem certified (x : ℝ) (hx : x ∈ X) (hf : (D.pointwise x).IsFeasible)
    (z : ℝ) (hz : half x z) : P.sys.HasCertifiedHold B id X x z := by
  have hx₀ := (feasible hx).mp hf
  change x ≤ 1 at hx
  refine ⟨1, zero_lt_one, -x / 2, InputBox.mem_scalar.mpr ?_,
    fun t ↦ x + t * (-x / 2), by simp, ?_, segment _ _ _, ?_⟩
  · constructor <;> linarith
  · rw [show z = x / 2 from hz]
    ring
  · intro t ht
    rw [row]
    change x + t * (-x / 2) ≤ 1 ∧ _
    constructor <;> linarith [mul_nonneg ht.1 hx₀, mul_le_mul_of_nonneg_right ht.2 hx₀]

theorem progress : IsFeasibilityConstraintOn X (fun x ↦ (D.pointwise x).IsFeasible) half B :=
  OCP.CBFData.isFeasibilityConstraintOn_of_holds (D := D) (αf := id) corner
    (show ContDiff ℝ 1 B by rw [level]; exact contDiff_id) (fun _ h ↦ h.le)
    (fun x _ _ ↦ ⟨x / 2, rfl⟩) certified

/-- Every sample on this infinite chain admits a feasible QP. -/
example : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ∈ X ∧ (D.pointwise ((1 / 2) ^ n)).IsFeasible ∧
    0 ≤ B ((1 / 2) ^ n) := by
  refine progress.along (y := fun n ↦ (1 / 2 : ℝ) ^ n) ?_ ?_ ?_ ?_ ?_
  · intro x hx hf hb z hz
    exact (certified x hx hf z hz).endpoint (by rw [level]; exact contDiff_id)
      (fun _ h ↦ h.le) hb
  · intro n
    rw [half, pow_succ]
    ring
  · norm_num [X]
  · rw [feasible (by norm_num [X])]
    norm_num
  · norm_num [level]

/-! ## Sampling supplement to Chapter 2 -/

example (x : ℝ) : (D.pointwise x).IsQuadraticProgram (Option Unit × Bool) :=
  D.pointwise_isQP x isQuadraticObjective_norm_sq

theorem residual (u : ℝ) : (D.pointwise 1).residual u = 2 * u + 3 := by
  have hV : D.V = quadratic := by
    funext x
    change (x - 0) * (x - 0) = x ^ 2
    rw [sub_zero, sq]
  change integrator.clfValue D.V 3 1 u = _
  rw [hV]
  have h := quadratic_value 1 u
  unfold clfValue at h ⊢
  norm_num [quadratic] at h ⊢
  linarith

theorem cost (u δ : ℝ) : (D.pointwise 1).cost (u, δ) = u ^ 2 + δ ^ 2 := by
  change ‖u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

theorem optimal : (D.pointwise 1).IsOptimal (-1, 1) := by
  refine ⟨⟨⟨InputBox.mem_scalar.mpr ⟨le_rfl, neg_one_lt_zero.le⟩, ?_⟩, ?_⟩, ?_⟩
  · change 0 ≤ integrator.cbfValue id id 1 (-1)
    norm_num [value]
  · change (D.pointwise 1).residual (-1) ≤ 1
    norm_num [residual]
  · rintro ⟨u, δ⟩ h
    have hl : -1 ≤ u := (InputBox.mem_scalar.mp h.1.1).1
    have hr : 2 * u + 3 ≤ δ := by rw [← residual]; exact h.2
    rw [cost, cost]
    linarith [sq_nonneg (u + 1), sq_nonneg (δ - 1)]

/-- A two-second transition using a current optimizer that passes (4.13). -/
def sampled (x z : ℝ) : Prop :=
  ∃ u δ, (D.pointwise x).IsOptimal (u, δ) ∧ 0 ≤ P.sys.cbfValue B id x u ∧ z = x + 2 * u

/-- Both states are in X. Even an optimal decision with a zero initial
auxiliary residual does not imply Definition 4.1 under this hold rule. -/
theorem sample_only :
    (D.pointwise 1).IsOptimal (-1, 1) ∧ P.sys.cbfValue B id 1 (-1) = 0 ∧
    IsSolutionOn (P.sys.closedLoop fun _ ↦ -1) (fun t ↦ 1 - t) (Icc 0 2) ∧
    sampled 1 (-1) ∧ ¬ (D.pointwise (-1)).IsFeasible ∧
    ¬ IsFeasibilityConstraintOn X (fun x ↦ (D.pointwise x).IsFeasible) sampled B := by
  have hr : P.sys.cbfValue B id 1 (-1) = 0 := by norm_num [row]
  have hs : sampled 1 (-1) := ⟨-1, 1, optimal, hr.ge, by norm_num⟩
  have hn : ¬ (D.pointwise (-1)).IsFeasible := (feasible (by norm_num [X])).not.mpr
    (by norm_num)
  refine ⟨optimal, hr, ?_, hs, hn, fun h ↦ hn ((h 1 le_rfl ⟨_, optimal.1⟩
    (by norm_num [level])).2 _ hs)⟩
  simpa [sub_eq_add_neg] using segment 1 (-1) 2

/-- No tie-breaking rule can choose a different first successor. -/
example (z : ℝ) : sampled 1 z ↔ z = -1 := by
  constructor
  · rintro ⟨u, δ, ho, _, rfl⟩
    have hu := D.pointwise_hasUniqueOptimum 1 (InputBox.isCompact_scalar (-1) 0)
      ⟨_, optimal.1⟩ zero_lt_one (fun _ ↦ rfl)
    have he : u = -1 := congrArg Prod.fst (ExistsUnique.unique hu ho optimal)
    norm_num [he]
  · rintro rfl
    exact sample_only.2.2.2.1

end

end FeasibilityStepTests
