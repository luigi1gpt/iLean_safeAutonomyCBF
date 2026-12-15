module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Limitations of pointwise optimization in Equation (2.21)

For the same state x = 1 and integrator x' = u, the barrier requires u ≥ -1
and the CLF row requires δ ≥ 2u + 2. Vary the input limits, penalty weight
and effort function to test feasibility, convexity, attainment and uniqueness.
-/

open Set SafeAutonomyCBF Examples.SingleIntegrator

namespace PointwiseCounterexample

noncomputable section

private def model (lo hi : ℝ) (C : ℝ → ℝ) (hC : StrictMonoOn C (Ici 0))
    (p : ℝ) (hp : 0 ≤ p) : OCP ℝ ℝ Unit where
  sys := { integrator with
    inputs := (InputBox.scalar lo hi).inputs
    closed_inputs := (InputBox.scalar lo hi).isClosed_inputs }
  box := InputBox.scalar lo hi
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 0
  running := C
  increasing := hC
  weight := p
  weight_nonneg := hp
  b := id
  smooth := contDiff_id

private def data (P : OCP ℝ ℝ Unit) : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 2
  ε_pos := zero_lt_two
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

private def Q (lo hi : ℝ) (C : ℝ → ℝ) (hC : StrictMonoOn C (Ici 0))
    (p : ℝ) (hp : 0 ≤ p) : PointProblem ℝ :=
  (data (model lo hi C hC p hp)).pointwise 1

variable {lo hi p u δ : ℝ} {C : ℝ → ℝ} {hC : StrictMonoOn C (Ici 0)} {hp : 0 ≤ p}

private theorem feasible_iff :
    (Q lo hi C hC p hp).Feasible (u, δ) ↔
      ((lo ≤ u ∧ u ≤ hi) ∧ 0 ≤ u + 1) ∧ 2 * u + 2 ≤ δ := by
  let P := model lo hi C hC p hp
  have hV : (data P).V = quadratic := by
    funext x
    simp [OCP.CBFData.V, P, data, model, quadratic, sq]
  change (u ∈ (InputBox.scalar lo hi).inputs ∧ 0 ≤ integrator.cbfValue id id 1 u) ∧
    integrator.clfValue (data P).V 2 1 u ≤ δ ↔ _
  rw [InputBox.mem_scalar, value, hV, quadratic_value]
  norm_num

private theorem cost_eq :
    (Q lo hi C hC p hp).cost (u, δ) = C |u| + p * δ ^ 2 := by
  rw [← Real.norm_eq_abs]
  rfl

private theorem sq_increasing : StrictMonoOn (fun s : ℝ ↦ s ^ 2) (Ici 0) := by
  intro a ha b _ hab
  exact sq_lt_sq' (by linarith [show 0 ≤ a from ha]) hab

/-- No slack repairs a conflict between the CBF and the input bounds. -/
theorem input_conflict :
    ¬ (Q (-3) (-2) (fun s ↦ s ^ 2) sq_increasing 1 zero_le_one).IsFeasible := by
  rintro ⟨⟨u, δ⟩, h⟩
  obtain ⟨⟨⟨_, hu⟩, hb⟩, _⟩ := feasible_iff.mp h
  linarith

private def free := Q (-1) 0 (fun s ↦ s ^ 2) sq_increasing 0 le_rfl

private theorem free_optimal (d : ℝ) (hd : 2 ≤ d) : free.IsOptimal (0, d) := by
  refine ⟨feasible_iff.mpr (by norm_num; exact hd), ?_⟩
  rintro ⟨v, e⟩ _
  simp only [free, cost_eq, zero_mul, add_zero, abs_zero]
  norm_num
  exact sq_nonneg _

/-- Even with a quadratic control cost, a zero slack weight permits distinct
minimizers with the same input. -/
theorem zero_weight : free.HasOptimum ∧ ¬ free.HasUniqueOptimum := by
  have h₂ := free_optimal 2 le_rfl
  have h₃ := free_optimal 3 (by norm_num)
  refine ⟨⟨_, h₂⟩, ?_⟩
  rintro ⟨z, _, hz⟩
  have he := (hz _ h₂).trans (hz _ h₃).symm
  norm_num at he

/-- An upward jump at the midpoint of the norm interval. -/
private def jump (s : ℝ) : ℝ := s + if 1 / 2 ≤ s then 2 else 0

theorem jump_increasing : StrictMono jump := by
  intro a b hab
  unfold jump
  split_ifs <;> linarith

private def gap := Q (-1) 0 jump (jump_increasing.strictMonoOn _) 1 zero_le_one

/-- Both endpoints are feasible. At their midpoint the cost exceeds the
average of the endpoint costs. -/
theorem jump_not_convex : ¬ ConvexOn ℝ gap.feasibleSet gap.cost := by
  intro h
  have hl : gap.Feasible (-1, 2) := feasible_iff.mpr (by norm_num)
  have hr : gap.Feasible (0, 2) := feasible_iff.mpr (by norm_num)
  have hc := h.2 hl hr (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hm : (1 / 2 : ℝ) • ((-1, 2) : ℝ × ℝ) + (1 / 2 : ℝ) • ((0, 2) : ℝ × ℝ) =
      (-1 / 2, 2) := by ext <;> norm_num
  rw [hm] at hc
  norm_num [gap, cost_eq, jump, abs_of_neg] at hc

/-- Give a strictly cheaper feasible point for every proposed minimizer. -/
private theorem cheaper (h : gap.Feasible (u, δ)) :
    ∃ z, gap.Feasible z ∧ gap.cost z < gap.cost (u, δ) := by
  obtain ⟨⟨⟨_, hu⟩, _⟩, hd⟩ := feasible_iff.mp h
  by_cases hs : 1 / 2 ≤ -u
  · -- Above the jump, the control cost alone is at least 5/2.
    refine ⟨(-1 / 3, 4 / 3), feasible_iff.mpr (by norm_num), ?_⟩
    norm_num [gap, cost_eq, jump, abs_of_nonpos hu, hs, abs_of_neg]
    nlinarith [sq_nonneg δ]
  · -- Below the jump, move halfway towards -1/2 and use the exact CLF residual.
    let v := (u - 1 / 2) / 2
    have hv : -1 / 2 < v := by unfold v; linarith
    have hvu : v < u := by unfold v; linarith
    have hvs : ¬ 1 / 2 ≤ -v := by linarith
    refine ⟨(v, 2 * v + 2),
      feasible_iff.mpr ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, le_rfl⟩, ?_⟩
    simp only [gap, cost_eq, abs_of_nonpos hu, abs_of_nonpos (hvu.le.trans hu), jump,
      ite_eq_right hvs, ite_eq_right hs, add_zero, one_mul]
    have hg := mul_pos (sub_pos.mpr hvu) (show 0 < 4 * (u + v) + 7 by linarith)
    have hb := mul_nonneg (show 0 ≤ δ - (2 * u + 2) by linarith)
      (show 0 ≤ δ + (2 * u + 2) by linarith)
    nlinarith

private theorem hard_compact : IsCompact gap.hard := by
  have he : gap.hard = (InputBox.scalar (-1) 0).inputs := by
    ext y
    change y ∈ (InputBox.scalar (-1) 0).inputs ∧ 0 ≤ integrator.cbfValue id id 1 y ↔ _
    rw [value, InputBox.mem_scalar]
    exact ⟨And.left, fun hy ↦ ⟨hy, by linarith [hy.1]⟩⟩
  rw [he]
  exact InputBox.isCompact_scalar _ _

/-- A compact hard input set and a positive penalty are insufficient for
attainment when the strictly increasing control cost has an upward jump. -/
theorem feasible_without_minimum :
    IsCompact gap.hard ∧ 0 < gap.weight ∧ gap.IsFeasible ∧ ¬ gap.HasOptimum := by
  refine ⟨hard_compact, zero_lt_one, ⟨(0, 2), feasible_iff.mpr (by norm_num)⟩, ?_⟩
  rintro ⟨⟨u, δ⟩, hf, hmin⟩
  obtain ⟨z, hz, hlt⟩ := cheaper hf
  exact hlt.not_ge (hmin z hz)

/-- A quadratic objective would be continuous and force attainment here. -/
theorem jump_not_qp (κ : Type*) : ¬ gap.IsQuadraticProgram κ := by
  rintro ⟨_, _, ⟨A, b, c, hcost⟩, _⟩
  obtain ⟨hc, _, hf, hno⟩ := feasible_without_minimum
  apply hno
  apply gap.hasOptimum_of_compact hf hc
  · have he : gap.effort = fun u ↦ A (u, 0) (u, 0) + b (u, 0) + c := by
      funext u
      simpa [PointProblem.cost] using hcost (u, 0)
    rw [he]
    have h : Continuous fun u : ℝ ↦ (u, (0 : ℝ)) := continuous_id.prodMk continuous_const
    exact (((A.continuous.comp h).clm_apply h).add (b.continuous.comp h) |>.add
      continuous_const).continuousOn
  · let P := model (-1) 0 jump (jump_increasing.strictMonoOn _) 1 zero_le_one
    change ContinuousOn (P.sys.clfValue (data P).V 2 1) gap.hard
    exact (continuous_const.add (P.sys.lieG (data P).V 1).continuous |>.add
      continuous_const).continuousOn

end

end PointwiseCounterexample
