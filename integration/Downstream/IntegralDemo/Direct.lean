module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Using the direct residual constraint of (4.27)

This client reconstructs both rows from the dynamics. The extra row can
cut the input interval or exclude every legal input, even at a state
where the original and auxiliary rows admit a common control.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.Direct

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (z.2, -z.1 - 2 * z.2)
  g _ := -ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.prod_fst.neg.sub
    ((lipschitzWith_smul (β := ℝ) (2 : ℝ)).comp LipschitzWith.prod_snd))).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b : State → ℝ := Prod.fst
def W (z : State) := z.1 + z.2
def α : ℕ → ℝ → ℝ
  | 0 => id
  | _ + 1 => fun r ↦ 3 * r

private theorem first : S.autonomousPsi b α 1 = W := by
  funext z
  change S.lieF b z + z.1 = W z
  rw [lieF, b, fderiv_fst]
  exact add_comm _ _

private theorem dW (z : State) :
    HasFDerivAt W (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
  hasFDerivAt_fst.add hasFDerivAt_snd

theorem original (t : ℝ) (z : State) (u : ℝ) :
    S.hocbfValue (b ∘ Prod.snd) α 2 (t, z) u = 2 * W z - u := by
  rw [hocbfValue_eq_cbfValue_last, first, cbfValue, lieF, lieG, (dW z).fderiv]
  simp [S, α, W]
  ring

private theorem level : S.highFeasibilityBarrier b α 1 (-1) = fun z ↦ 2 * W z + 1 := by
  funext z
  have h := original 0 z (-1)
  rw [hocbfValue_eq_cbfValue_last, sub_neg_eq_add] at h
  exact h

theorem auxiliary (z : State) (u : ℝ) :
    S.cbfValue (S.highFeasibilityBarrier b α 1 (-1)) id z u = 1 - 2 * u := by
  rw [level, cbfValue, lieF, lieG, (((dW z).const_mul 2).add_const 1).fderiv]
  simp [S, W]
  ring

def problem (z : State) : OCP State ℝ Unit where
  sys := S
  box := InputBox.scalar (-1) 1
  inputs_eq := by ext u; exact InputBox.mem_scalar.symm
  T := 1
  T_pos := one_pos
  initial := z
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := b
  smooth := contDiff_fst

def data (z : State) : (problem z).CBFData where
  α := id
  classK := Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  ε := 1
  ε_pos := one_pos
  form :=
    let x := ContinuousLinearMap.fst ℝ ℝ ℝ
    let v := ContinuousLinearMap.snd ℝ ℝ ℝ
    x.smulRight x + v.smulRight v
  pos := by
    intro e he
    change 0 < e.1 * e.1 + e.2 * e.2
    by_cases h : e.1 = 0
    · have hv : e.2 ≠ 0 := fun h' ↦ he (Prod.ext h h')
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hv)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

def extra (z : State) (_ : Unit) : AffineConstraint ℝ :=
  S.residualRow (S.autonomousPsi b α 1) (α 1) (-1) id z

theorem interval (z : State) (t : ℝ) :
    S.highResidualInputs b α 1 (-1) id t z =
      Icc (-1) (min (min 1 (2 * W z)) (1 - 2 * W z)) :=
  highResidualInputs_eq_Icc rfl (original t z) (auxiliary z)

theorem feasible_iff (z : State) (t : ℝ) :
    (S.highResidualInputs b α 1 (-1) id t z).Nonempty ↔ -1 / 2 ≤ W z ∧ W z ≤ 1 := by
  rw [highResidualInputs_nonempty_iff (show S.inputs = Icc (-1) 1 from rfl)
    (original t z) (auxiliary z)]
  constructor
  · rintro ⟨_, hl, hr⟩
    constructor <;> linarith
  · rintro ⟨hl, hr⟩
    exact ⟨by norm_num, by linarith, by linarith⟩

/-- The CLF slack leaves precisely the same feasibility interval for W. -/
theorem pointwise_iff (z : State) :
    ((data z).highPointwise α 1 extra z).IsFeasible ↔ -1 / 2 ≤ W z ∧ W z ≤ 1 :=
  ((data z).highPointwise_residual_iff α 1 (-1) id 0 z).trans (feasible_iff z 0)

/-- The endpoints are feasible but the only possible command is −1. -/
theorem boundary (z : State) (h : W z = -1 / 2 ∨ W z = 1) :
    S.highResidualInputs b α 1 (-1) id 0 z = {(-1 : ℝ)} := by
  rw [interval]
  rcases h with h | h <;> norm_num [h, min_def]

/-- At W = 1/2 the original row permits the entire input box. -/
theorem reduced :
    S.hocbfInputs (b ∘ Prod.snd) α 2 (0, (1 / 2, 0)) = Icc (-1) 1 ∧
      S.highResidualInputs b α 1 (-1) id 0 (1 / 2, 0) = Icc (-1) 0 ∧
      ((data (1 / 2, 0)).highPointwise α 1 extra (1 / 2, 0)).IsFeasible := by
  refine ⟨?_, ?_, ?_⟩
  · ext u
    rw [mem_hocbfInputs_iff, original]
    exact and_iff_left_of_imp (fun hu ↦ by
      have h : u ≤ 1 := hu.2
      norm_num [W]
      linarith)
  · norm_num [interval, W, min_def]
  · norm_num [pointwise_iff, W]

/-- Strict reduction begins at W > 1/4 and includes complete loss above 1. -/
theorem proper_iff (z : State) (t : ℝ) :
    S.highResidualInputs b α 1 (-1) id t z ⊂
      S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ↔ 1 / 4 < W z := by
  rw [highResidualInputs_ssubset_iff (show S.inputs = Icc (-1) 1 from rfl)
    (original t z) (auxiliary z), le_min_iff, lt_min_iff]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩

/-- At W = 1/2 the physical command u = 1/2 passes both rows and
is excluded by their difference. The smaller set still contains zero. -/
theorem strict_at_half :
    let z : State := (1 / 2, 0)
    (0 : ℝ) ∈ S.highResidualInputs b α 1 (-1) id 0 z ∧
    S.highResidualInputs b α 1 (-1) id 0 z ⊂
      S.hocbfInputs (b ∘ Prod.snd) α 2 (0, z) ∩
        S.safeInputs (S.highFeasibilityBarrier b α 1 (-1)) id z := by
  intro z
  refine ⟨by norm_num [z, reduced.2.1], highResidualInputs_ssubset_auxiliary_iff.mpr ?_⟩
  refine ⟨1 / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · change (1 / 2 : ℝ) ∈ Icc (-1) 1
    norm_num
  all_goals norm_num [original, auxiliary, z, W]

/-- The original and auxiliary rows allow zero at W = 2. No slack
can make the point problem with the direct residual feasible. -/
theorem conflict :
    let z : State := (2, 0)
    (0 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (0, z) ∧
    (0 : ℝ) ∈ S.safeInputs (S.highFeasibilityBarrier b α 1 (-1)) id z ∧
    ¬ ((data z).highPointwise α 1 extra z).IsFeasible := by
  intro z
  have h0 : (0 : ℝ) ∈ S.inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩
  refine ⟨⟨h0, ?_⟩, ⟨h0, ?_⟩, ?_⟩
  · norm_num [original, z, W]
  · norm_num [auxiliary]
  · norm_num [pointwise_iff, z, W]

/-- A pointwise conflict at the initial state rules out any trajectory,
not just the trajectory for a particular feedback or slack. -/
theorem no_trajectory :
    ¬ ∃ y u δ, (data (2, 0)).HighFeasible α 1 extra y u δ :=
  (data (2, 0)).not_exists_highFeasible_of_initial α 1 conflict.2.2

end

end IntegralDemo.Direct
