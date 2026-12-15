module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Safe convergence with a strictly positive vanishing slack

The integrator x' = 1 - x starts at the boundary 2 of [0,2]. The target is 1.
The rate 3 in the CLF row exceeds the actual squared-error decay rate 2.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.SingleIntegrator

namespace RelaxedCLFTests

noncomputable section

def q (z : ℝ) : ℝ := (z - 1) ^ 2
def b (z : ℝ) : ℝ := 1 - q z

def P : OCP ℝ ℝ Unit where
  sys := { integrator with
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := (InputBox.scalar (-1) 1).isClosed_inputs }
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := 2
  target := 1
  b := b
  smooth := contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 3
  ε_pos := by norm_num
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

def k (p : ℝ × ℝ) : ℝ := 1 - p.2
def δ (p : ℝ × ℝ) : ℝ := q p.2
def x (t : ℝ) : ℝ := 1 + Real.exp (-t)

theorem value_eq : D.V = q := by
  funext z
  change (z - 1) * (z - 1) = (z - 1) ^ 2
  rw [sq]

theorem dq (z : ℝ) : HasDerivAt q (2 * (z - 1)) z := by
  have hd := (hasDerivAt_id' z).sub_const 1
  unfold q
  simpa [sq, Pi.mul_def, two_mul] using hd.mul hd

theorem db (z : ℝ) : HasDerivAt b (-(2 * (z - 1))) z := (dq z).const_sub 1

theorem cbf_row (z : ℝ) : P.sys.cbfValue P.b D.α z (1 - z) = 1 + q z := by
  change integrator.cbfValue b id z (1 - z) = _
  simp only [cbfValue, lieF, lieG, integrator, fderiv_eq_smul_deriv, (db z).deriv,
    ContinuousLinearMap.comp_id, smul_eq_mul, id_eq]
  unfold b q
  ring

theorem clf_row (z : ℝ) : P.sys.clfValue D.V D.ε z (1 - z) = q z := by
  rw [value_eq]
  change integrator.clfValue q 3 z (1 - z) = _
  simp only [clfValue, lieF, lieG, integrator, fderiv_eq_smul_deriv, (dq z).deriv,
    ContinuousLinearMap.comp_id, smul_eq_mul]
  unfold q
  ring

theorem feedback : D.FeasibleFeedback k δ := by
  intro t _ z hz
  change 0 ≤ 1 - (z - 1) ^ 2 at hz
  refine ⟨⟨?_, ?_⟩, (clf_row z).le⟩
  · change 1 - z ∈ (InputBox.scalar (-1) 1).inputs
    rw [InputBox.mem_scalar]
    constructor <;> nlinarith [sq_nonneg (z - 2), sq_nonneg z]
  · change 0 ≤ P.sys.cbfValue P.b D.α z (1 - z)
    rw [cbf_row]
    exact add_nonneg zero_le_one (sq_nonneg _)

theorem certificate : P.sys.IsCBFWith P.b D.α := by
  refine ⟨P.smooth, D.classK, ?_, ?_⟩
  · intro z hz
    have h := (feedback 0 le_rfl z hz).1
    exact le_iSup_of_le (⟨_, h.1⟩ : P.sys.inputs) (EReal.coe_nonneg.mpr h.2)
  · intro z hz h
    have h1 := DFunLike.congr_fun h 1
    change integrator.lieG b z 1 = 0 at h1
    simp [lieG, integrator, (db z).deriv] at h1
    change 1 - (z - 1) ^ 2 = 0 at hz
    nlinarith

theorem regular : LocallyLipschitz k :=
  ((LipschitzWith.const (1 : ℝ)).sub LipschitzWith.prod_snd).locallyLipschitz

theorem solution : IsSolution (P.sys.closedLoop k) x := by
  intro t _
  change HasDerivWithinAt x (0 + (1 - x t)) (Ici 0) t
  unfold x
  simpa using ((hasDerivAt_id' t).neg.exp.const_add 1).hasDerivWithinAt (s := Ici 0)

theorem initial : x 0 = P.initial := by
  change x 0 = 2
  norm_num [x]

theorem safe_start : x 0 ∈ safeSet P.b := by
  rw [initial]
  change 0 ≤ 1 - ((2 : ℝ) - 1) ^ 2
  norm_num

theorem slack_eq (t : ℝ) : δ (t, x t) = Real.exp (-t) ^ 2 := by simp [δ, q, x]

theorem slack_pos (t : ℝ) : 0 < δ (t, x t) := by
  rw [slack_eq]
  exact sq_pos_of_pos (Real.exp_pos _)

theorem slack_le (t : ℝ) (ht : 0 ≤ t) : δ (t, x t) ≤ 1 := by
  rw [slack_eq]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

theorem vanishing : Tendsto (fun t ↦ δ (t, x t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa only [slack_eq, sq, zero_mul] using h.mul h

/-- The tracking theorem yields safety and convergence to 1 with nonzero slack. -/
theorem safe_tracking : (∀ t ≥ 0, x t ∈ safeSet P.b) ∧ Tendsto x atTop (𝓝 1) :=
  feedback.safe_and_tendsto certificate regular solution safe_start vanishing

theorem start_value : D.V (x 0) = 1 := by rw [value_eq]; norm_num [q, x]

theorem lower (z : ℝ) : 1 * ‖z - 1‖ ^ 2 ≤ D.V z := by
  rw [value_eq, Real.norm_eq_abs, sq_abs, one_mul]
  exact le_rfl

/-- A uniform slack bound alone gives an explicit, coarser radius. -/
example : limsup (fun t ↦ ‖x t - 1‖) atTop ≤ Real.sqrt (1 / 3) := by
  have h := feedback.safe_and_limsup certificate regular solution safe_start
    zero_lt_one (fun z _ ↦ lower z) zero_le_one slack_le
  simpa only [mul_one, show P.target = 1 from rfl, show D.ε = 3 from rfl] using h.2

example (t : ℝ) (ht : 0 ≤ t) :
    ‖x t - 1‖ ≤ Real.sqrt (Real.exp (-3 * t) + 1 / 3 * (1 - Real.exp (-3 * t))) := by
  have h := (feedback.relaxedAlong certificate regular solution safe_start).error_le ht
    Icc_subset_Ici_self (fun s hs ↦ slack_le s hs.1) zero_lt_one (lower (x t))
  simpa only [sub_zero, start_value, mul_one, show D.ε = 3 from rfl, div_one] using h

/-- Restrict the trajectory and treat its actual inputs as a time signal in (2.20). -/
theorem finite_feasible : D.Feasible x (fun t ↦ k (t, x t)) (fun t ↦ δ (t, x t)) := by
  have h {t : ℝ} (ht : 0 ≤ t) := feedback.along certificate regular solution safe_start ht
  refine ⟨⟨initial, ?_, fun _ ht ↦ (h ht.1).1.1⟩, fun _ ht ↦ (h ht.1).1.2,
    fun _ ht ↦ (h ht.1).2⟩
  exact fun t ht ↦ (solution t ht.1).mono Icc_subset_Ici_self

example : D.V (x 1) ≤ Real.exp (-3) + 1 / 3 * (1 - Real.exp (-3)) := by
  have h := finite_feasible.relaxedAlong.value_le zero_le_one (Set.Subset.refl _)
    (fun s hs ↦ slack_le s hs.1)
  simpa only [sub_zero, start_value, mul_one, show D.ε = 3 from rfl] using h

end

end RelaxedCLFTests
