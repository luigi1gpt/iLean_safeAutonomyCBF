module

import all Tests.FeasibilityStep
import all Tests.Counterexamples.OCP
import all Tests.Counterexamples.BarrierDegree
import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Test the three levels of feasibility on actual OCP data -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace OCPCounterexample

/-- The first step of the proof of Theorem 4.2 needs initial row feasibility.
Reuse the original finite-horizon counterexample without changing the model. -/
theorem initial_gap :
    P.IsFeasible ∧ ¬ (D.pointwise P.initial).IsFeasible ∧
    P.sys.feasibilityBarrier P.b D.α (-1) P.initial = -(1 / 2) := by
  refine ⟨ocp_not_ocp_cbf.1, ?_, ?_⟩
  · rw [D.pointwise_isFeasible_iff]
    rintro ⟨u, hu, hr⟩
    have h : u ≤ -1 := (InputBox.mem_scalar.mp hu).2
    change 0 ≤ integrator.cbfValue id id (1 / 2) u at hr
    rw [value] at hr
    linarith
  · change integrator.cbfValue id id (1 / 2) (-1) = _
    norm_num [value]

end OCPCounterexample

namespace FeasibilityQPTests

open FeasibilityStepTests

noncomputable section

def twice (x : ℝ) := 2 * x

theorem cert : P.sys.IsCBFWith B id := by
  rw [level]
  refine ⟨contDiff_id, Or.inr (id_classKOn _), ?_, ?_⟩
  · intro x hx
    refine le_iSup_of_le (⟨0, corner.1⟩ : P.sys.inputs) (EReal.coe_nonneg.mpr ?_)
    change 0 ≤ integrator.cbfValue id id x 0
    rw [value, zero_add]
    exact hx
  · intro x hx h
    exact barrier.regular x hx h

theorem zero_solution (x : ℝ) : IsSolution (P.sys.closedLoop fun _ ↦ 0) (fun _ ↦ x) := by
  intro t _
  change HasDerivWithinAt (fun _ ↦ x) (0 + 0) (Ici 0) t
  rw [zero_add]
  exact hasDerivWithinAt_const _ _ _

/-- Complete common feedback gives a feasible (2.20) trajectory. -/
example : D.IsFeasible := by
  apply OCP.CBFData.isFeasible_of_common_feedback (k := fun _ ↦ 0) cert
    (by rw [level]; exact zero_le_one) (LipschitzWith.const _).locallyLipschitz
  · exact fun x ↦ ⟨_, zero_solution x, rfl⟩
  · rw [level]
    intro _ _ x hx
    have hr : (0 : ℝ) ∈ P.sys.safeInputs id id x := by
      refine ⟨corner.1, ?_⟩
      change 0 ≤ integrator.cbfValue id id x 0
      rw [value, zero_add]
      exact hx
    exact ⟨hr, hr⟩

/-- Joint feasibility at every time on the stationary solution. -/
example : ∀ t ∈ Icc 0 P.T, (D.pointwiseWithRow (P.sys.cbfRow B id) 1).IsFeasible := by
  apply OCP.CBFData.pointwiseWithRow_on_of_feasibilityBarrier
    (y := fun _ ↦ 1) (k := fun _ ↦ 0) (αf := id) corner
    (IsSolutionOn.mono (T := Ici 0) (zero_solution 1) Icc_subset_Ici_self)
    (fun _ _ ↦ le_rfl) ((feasible le_rfl).mpr zero_le_one) cert.smooth
    (fun _ h ↦ h.le)
  · exact fun _ _ ↦ by change 0 ≤ P.sys.cbfValue B id 1 0; norm_num [row]
  · rintro x _ ⟨u, hu⟩
    exact ⟨u, hu, mem_cbfRow_iff.mpr (by rw [level]; exact hu.2)⟩

/-- State-only branch of (4.17). The level x is its own candidate
when the feasibility gain has slope two. -/
theorem conditions : P.sys.CandidateConditions P.b D.α 0 twice X id 1 := by
  refine ⟨?_, ?_, ?_, one_pos, ?_, corner.1⟩
  · intro x _ u
    change x = P.sys.cbfValue B twice x u - integrator.cbfValue id id x u
    rw [level, value]
    simp [cbfValue, lieF, lieG, twice, P, integrator, fderiv_id]
    linarith
  · refine ⟨⟨1, le_rfl⟩, by decide, ?_, fun _ hi ↦ by omega, ?_⟩
    · intro i hi x _
      obtain rfl : i = 0 := by omega
      exact differentiableAt_id
    · intro x _ h
      have he := DFunLike.congr_fun h 1
      change integrator.lieG id x 1 = 0 at he
      simp [lieG, integrator, fderiv_id] at he
  · intro x _
    simp [lieF, P, integrator]
  · intro x _
    rw [one_smul]
    rfl

example : ∃ δ, D.FeasibleWithRow (P.sys.cbfRow id id) (fun _ ↦ 1) (fun _ ↦ 0) δ := by
  apply OCP.CBFData.exists_slack_of_candidate conditions corner rfl
    (IsSolutionOn.mono (T := Ici 0) (zero_solution 1) Icc_subset_Ici_self)
    (fun _ _ ↦ le_rfl) _ zero_le_one _ _ (id_classKOn _)
  · change 0 ≤ B 1
    norm_num [level]
  · exact fun x _ ↦ cert.smooth.differentiable_one x
  · exact fun _ h ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two h.le

/-- Direct branch. With α = 2 id and αf = id the extra inequality is u ≥ 0. -/
def Q : OCP ℝ ℝ Unit := { P with initial := 0 }

def A : Q.CBFData where
  α := twice
  classK := Or.inr (classKOn_linearGain zero_lt_two _)
  ε := D.ε
  ε_pos := D.ε_pos
  form := D.form
  pos := D.pos

def R := Q.sys.residualRow Q.b A.α 0 id

theorem direct (x u : ℝ) : u ∈ (R x).inputs ↔ 0 ≤ u := by
  have he : Q.sys.feasibilityBarrier Q.b A.α 0 = twice := by
    funext z
    simp [Q, P, A, feasibilityBarrier, cbfValue, lieF, lieG, integrator]
  rw [R, mem_residualRow_iff, feasibilityResidual, he]
  change 0 ≤ integrator.cbfValue twice id x u - integrator.cbfValue id twice x u ↔ _
  have hd : HasDerivAt twice 2 x := by
    unfold twice
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hu : u ≤ u * 2 ↔ 0 ≤ u := by constructor <;> intro h <;> linarith
  simpa [cbfValue, lieF, lieG, integrator, hd.deriv, twice, fderiv_id] using hu

/-- Attainment for this particular datum, by comparison with zero cost. -/
theorem optimum : A.IsOptimalWithRow R (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ rfl, ⟨⟨⟨rfl, ?_, fun _ _ ↦ corner.1⟩, ?_, ?_⟩,
    fun _ _ ↦ (direct 0 0).mpr le_rfl⟩, intervalIntegrable_const, ?_⟩
  · exact IsSolutionOn.mono (T := Ici 0) (zero_solution 0) Icc_subset_Ici_self
  · intro _ _
    change 0 ≤ integrator.cbfValue id twice 0 0
    simp [cbfValue, lieF, integrator, twice]
  · intro _ _
    change integrator.clfValue A.V A.ε 0 0 ≤ 0
    simp [clfValue, lieF, integrator, OCP.CBFData.V, Q, P]
  · intro _ v η _ _
    have hz : A.cost (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
      simp [OCP.CBFData.cost, Q, P]
    rw [hz]
    exact intervalIntegral.integral_nonneg Q.T_pos.le fun t _ ↦
      add_nonneg (sq_nonneg ‖v t‖) (mul_nonneg Q.weight_nonneg (sq_nonneg (η t)))

end

end FeasibilityQPTests

namespace Counterexamples.BarrierDegree

/-- In the shifted example K_F preserves the availability of a common
input. The actual feedback u=x+1 can nevertheless violate K throughout. -/
theorem shifted_feedback :
    let y := fun t : ℝ ↦ Real.exp (-t) - 1
    let F := (S 0).feasibilityBarrier id id (-1)
    let k := fun p : ℝ × ℝ ↦ p.2 + 1
    y 0 = 0 ∧ LocallyLipschitz k ∧ IsSolution ((S 0).closedLoop k) y ∧
    ∀ t ≥ 0, 0 ≤ F (y t) ∧
      (-1 : ℝ) ∈ (S 0).safeInputs id id (y t) ∩ (S 0).safeInputs F id (y t) ∧
      k (t, y t) ∈ (S 0).safeInputs F id (y t) ∧
      k (t, y t) ∉ (S 0).safeInputs id id (y t) ∧ (0 < t → y t < 0) := by
  dsimp only
  rw [barrier_shift]
  refine ⟨by simp, (LipschitzWith.prod_snd.add (LipschitzWith.const (1 : ℝ))).locallyLipschitz,
    ?_, ?_⟩
  · intro t _
    simpa [closedLoop, S] using
      (((hasDerivAt_id' t).neg.exp.sub_const 1).hasDerivWithinAt (s := Ici 0))
  · intro t ht
    have hp := Real.exp_pos (-t)
    have hl : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have df : fderiv ℝ (fun y : ℝ ↦ y) (Real.exp (-t) - 1) = ContinuousLinearMap.id ℝ ℝ :=
      (hasFDerivAt_id _).fderiv
    simp only [safeInputs, mem_ofPred_eq, mem_inter_iff, cbfValue, lieF, lieG, S, df,
      ContinuousLinearMap.comp_apply, fderiv_add_const, fderiv_id, id_eq, mem_Icc,
      ContinuousLinearMap.id_apply, neg_apply, zero_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · constructor <;> constructor <;> first | linarith | constructor <;> linarith
    · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · intro h
      linarith [h.2]
    · intro h
      linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos h)]

/-! A linear system and linear b do not force positive alignment for
every choice of gains in the paragraph following Theorem 4.3. -/

noncomputable def halfGain (r : ℝ) := (1 / 2 : ℝ) * r

noncomputable def decreasing (x : ℝ) := (1 - x) / 2

theorem linear_sign :
    ClassKOn halfGain (Ici 0) ∧
    (S 0).IsCandidateOn id id (-1) halfGain univ (fun x _ ↦ decreasing x) ∧
    0 ≤ decreasing 0 ∧ (∀ x, 0 ≤ (S 0).lieF decreasing x) ∧
    ¬ ∃ γ : ℝ, 0 < γ ∧ (S 0).lieG decreasing 0 = γ • (S 0).lieG id 0 := by
  have hd (x : ℝ) : HasDerivAt decreasing (-(1 / 2 : ℝ)) x := by
    unfold decreasing
    simpa only [neg_div] using ((hasDerivAt_id' x).const_sub 1).div_const 2
  have hg (x : ℝ) : (S 0).lieG decreasing x 1 = 1 / 2 := by
    simp [lieG, S, (hd x).deriv]
  refine ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 1 / 2) _,
    ⟨?_, Or.inr ⟨decreasing, rfl, ?_⟩⟩, by norm_num [decreasing], ?_, ?_⟩
  · intro x _ u
    rw [feasibilityResidual, barrier_shift]
    simp [cbfValue, lieF, lieG, S, halfGain, decreasing, fderiv_id]
    ring
  · apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun x _ ↦ (hd x).differentiableAt, fun x _ he ↦ ?_⟩
    have hh := hg x
    rw [he] at hh
    norm_num at hh
  · intro x
    simp [lieF, S]
  · rintro ⟨γ, hp, he⟩
    have h := hg 0
    rw [he, smul_apply, smul_eq_mul, input] at h
    linarith

end Counterexamples.BarrierDegree
