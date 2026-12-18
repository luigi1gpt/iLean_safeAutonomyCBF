module

import ILeanSafeAutonomyCBF.Synthesis.HighOrderFeasibility
import all Tests.Counterexamples.HighOrderDegree
import all Tests.DirectPlant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A nonconstant feasible path for the direct branch of (4.27)

Use the same physical signal, trajectory and CLF slack to compare three
choices of additional constraints. The residual constraint is active
at the initial point when a = 1/2. No optimality is assumed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Counterexamples.HighOrderDegree (State S b)
open DirectPlant

namespace DirectTrajectory

noncomputable section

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
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    fst.smulRight fst + snd.smulRight snd
  pos := by
    intro e he
    change 0 < e.1 * e.1 + e.2 * e.2
    by_cases h : e.1 = 0
    · have hh : e.2 ≠ 0 := fun h₂ ↦ he (Prod.ext h h₂)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hh)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

def rows (z : State) (_ : Unit) : AffineConstraint ℝ :=
  S.residualRow (S.autonomousPsi b α 1) (α 1) (-1) id z

def auxRows (z : State) (_ : Unit) : AffineConstraint ℝ :=
  S.cbfRow (S.highFeasibilityBarrier b α 1 (-1)) id z

def noRows (_ : State) (i : Empty) : AffineConstraint ℝ := nomatch i

def path (a t : ℝ) : State := (a * (1 + t) * Real.exp (-t), -a * t * Real.exp (-t))

def slack (a t : ℝ) : ℝ := S.clfValue (data (a, 0)).V 1 (path a t) 0

theorem start (a : ℝ) : path a 0 = (a, 0) := by simp [path]

theorem solution (a : ℝ) :
    IsSolutionOn (S.closedLoop fun _ ↦ 0) (path a) (Icc 0 1) := by
  intro t _
  have ht := hasDerivAt_id' t
  have he := ht.neg.exp
  have hx := ((ht.const_add 1).const_mul a).mul he
  have hv := (ht.const_mul (-a)).mul he
  rw [closedLoop, map_zero, add_zero]
  convert! (hx.prodMk hv).hasDerivWithinAt using 1
  ext <;> dsimp [S, path] <;> ring

theorem admissible (a : ℝ) : (problem (a, 0)).Admissible (path a) (fun _ ↦ 0) :=
  ⟨start a, solution a, fun _ _ ↦ ⟨neg_one_lt_zero.le, zero_le_one⟩⟩

theorem continuous_slack (a : ℝ) : Continuous (slack a) := by
  have hp : Continuous (path a) := by
    unfold path
    fun_prop
  have hV := (data (a, 0)).contDiff_V
  unfold slack
  simp only [clfValue, map_zero, add_zero, one_mul, lieF]
  exact (((hV.continuous_fderiv one_ne_zero).clm_apply S.drift_lip.continuous).add
    hV.continuous).comp hp

theorem integrable (a : ℝ) : (data (a, 0)).CostIntegrable (fun _ ↦ 0) (slack a) := by
  change IntervalIntegrable (fun t ↦ ‖(0 : ℝ)‖ ^ 2 + 1 * slack a t ^ 2) _ 0 1
  exact (continuous_const.add (continuous_const.mul
    ((continuous_slack a).pow 2))).intervalIntegrable _ _

theorem along (a t : ℝ) : W (path a t) = a * Real.exp (-t) := by
  dsimp [W, path]
  ring

theorem unaugmented {a : ℝ} (ha : 0 ≤ a) :
    (data (a, 0)).HighFeasible α 1 noRows (path a) (fun _ ↦ 0) (slack a) := by
  refine ⟨admissible a, ?_, fun _ _ i ↦ i.elim, fun _ _ ↦ le_rfl⟩
  intro t ht
  refine ⟨(admissible a).inputs t ht, ?_⟩
  change 0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (t, path a t) 0
  rw [value, along, sub_zero]
  exact mul_nonneg zero_le_two (mul_nonneg ha (Real.exp_pos _).le)

theorem with_auxiliary {a : ℝ} (ha : 0 ≤ a) :
    (data (a, 0)).HighFeasible α 1 auxRows (path a) (fun _ ↦ 0) (slack a) := by
  have h := unaugmented ha
  refine ⟨h.toAdmissible, h.high, ?_, h.relaxed⟩
  intro t _ _
  apply mem_cbfRow_iff.mpr
  rw [auxiliary, mul_zero, sub_zero]
  exact zero_le_one

theorem with_residual {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1 / 2) :
    (data (a, 0)).HighFeasible α 1 rows (path a) (fun _ ↦ 0) (slack a) := by
  have h := unaugmented ha
  refine ⟨h.toAdmissible, h.high, ?_, h.relaxed⟩
  intro t ht _
  apply mem_highResidualRow_iff.mpr
  rw [DirectPlant.residual, along]
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  linarith [mul_le_of_le_one_right ha he]

/-- The residual condition is sharp for this fixed zero-input path.
The bound on a is independent of the choice of CLF slack. -/
theorem zero_input_iff (a : ℝ) :
    (∃ δ, (data (a, 0)).HighFeasible α 1 rows (path a) (fun _ ↦ 0) δ) ↔
      a ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨?_, fun ha ↦ ⟨slack a, with_residual ha.1 ha.2⟩⟩
  rintro ⟨δ, h⟩
  have ht := left_mem_Icc.mpr (problem (a, 0)).T_pos.le
  have hH : 0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (0, path a 0) 0 := (h.high 0 ht).2
  have hR : 0 ≤ S.highFeasibilityResidual b α 1 (-1) id (path a 0) 0 :=
    mem_highResidualRow_iff.mp (h.extra 0 ht ())
  rw [value, along] at hH
  rw [DirectPlant.residual, along] at hR
  simp only [neg_zero, Real.exp_zero, mul_one] at hH hR
  constructor <;> linarith

theorem safe {a : ℝ} (ha : 0 ≤ a) :
    (problem (a, 0)).Feasible (path a) (fun _ ↦ 0) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, path a t ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t := by
  apply (unaugmented ha).safe (chain 0) _ sign
  change (a, (0 : ℝ)) ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 0
  exact (region 0 _).mpr ⟨ha, by simpa [W] using ha⟩

/-- At the tight endpoint a = 1/2 the trajectory passes the actual point
problem at every time, has finite cost, and stays in both safety levels. -/
theorem positive :
    (data (1 / 2, 0)).HighFeasible α 1 rows (path (1 / 2)) (fun _ ↦ 0) (slack (1 / 2)) ∧
    (data (1 / 2, 0)).CostIntegrable (fun _ ↦ 0) (slack (1 / 2)) ∧
    (problem (1 / 2, 0)).Feasible (path (1 / 2)) (fun _ ↦ 0) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, path (1 / 2) t ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ∧
      ((data (1 / 2, 0)).highPointwise α 1 rows (path (1 / 2) t)).Feasible
        (0, slack (1 / 2) t) := by
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := with_residual ha le_rfl
  exact ⟨h, integrable _, (safe ha).1, fun t ht ↦ ⟨(safe ha).2 t ht, h.pointwise ht⟩⟩

/-! ## One control for the entire feasible band

The previous equivalence concerned a fixed zero-input trajectory. At
the lower input bound the new scalar level approaches one from below,
which keeps every initially feasible level in the band. This construction
does not require the initial state to belong to the HOCBF region.
-/

def bandPath (z : State) (t : ℝ) : State :=
  (1 + (z.1 - 1 + (W z - 1) * t) * Real.exp (-t),
    (z.2 - (W z - 1) * t) * Real.exp (-t))

def bandSlack (z : State) (t : ℝ) : ℝ := S.clfValue (data z).V 1 (bandPath z t) (-1)

theorem band_solution (z : State) :
    IsSolutionOn (S.closedLoop fun _ ↦ -1) (bandPath z) (Icc 0 1) := by
  intro t _
  have ht := hasDerivAt_id' t
  have he := ht.neg.exp
  have hw := ht.const_mul (W z - 1)
  have hx := ((hw.const_add (z.1 - 1)).mul he).const_add 1
  have hv := (hw.const_sub z.2).mul he
  rw [closedLoop]
  convert! (hx.prodMk hv).hasDerivWithinAt using 1
  ext <;> simp [S, bandPath, W] <;> ring

theorem band_level (z : State) (t : ℝ) :
    W (bandPath z t) = 1 + (W z - 1) * Real.exp (-t) := by
  dsimp [W, bandPath]
  ring

theorem band_stays (z : State) (hw : W z ∈ Icc (-1 / 2 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) : W (bandPath z t) ∈ Icc (-1 / 2 : ℝ) 1 := by
  rw [band_level]
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  constructor
  · linarith [hw.1, mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr he)]
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw.2)
      (Real.exp_pos _).le)

theorem band_feasible (z : State) (hw : W z ∈ Icc (-1 / 2 : ℝ) 1) :
    (data z).HighFeasible α 1 rows (bandPath z) (fun _ ↦ -1) (bandSlack z) := by
  have hi : bandPath z 0 = z := by ext <;> simp [bandPath]
  refine ⟨⟨hi, band_solution z, fun _ _ ↦ corner.1⟩, ?_, ?_, fun _ _ ↦ le_rfl⟩
  · intro t ht
    refine ⟨corner.1, ?_⟩
    change 0 ≤ S.hocbfValue (b ∘ Prod.snd) α 2 (t, bandPath z t) (-1)
    rw [value]
    linarith [(band_stays z hw ht.1).1]
  · intro t ht _
    apply mem_highResidualRow_iff.mpr
    rw [DirectPlant.residual]
    linarith [(band_stays z hw ht.1).2]

theorem band_integrable (z : State) :
    (data z).CostIntegrable (fun _ ↦ -1) (bandSlack z) := by
  have hp : Continuous (bandPath z) := by
    unfold bandPath
    fun_prop
  have hV := (data z).contDiff_V
  have hd := hV.continuous_fderiv one_ne_zero
  have hg := S.gain_lip.continuous.clm_apply (continuous_const (y := (-1 : ℝ)))
  have hs : Continuous (bandSlack z) :=
    (((hd.clm_apply S.drift_lip.continuous).add (hd.clm_apply hg)).add
      (continuous_const.mul hV.continuous)).comp hp
  change IntervalIntegrable (fun t ↦ ‖(-1 : ℝ)‖ ^ 2 + 1 * bandSlack z t ^ 2) _ 0 1
  exact (continuous_const.add (continuous_const.mul (hs.pow 2))).intervalIntegrable _ _

theorem exists_for_band (z : State) (hw : W z ∈ Icc (-1 / 2 : ℝ) 1) :
    ∃ y u δ, (data z).HighFeasible α 1 rows y u δ :=
  ⟨_, _, _, band_feasible z hw⟩

end

end DirectTrajectory
