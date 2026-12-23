module

import all Tests.FractionalPower
import ILeanSafeAutonomyCBF.Learning.CertifiedRegion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Counterexample 108: valid powers and a singular third-order row

The raw output of a triple integrator has relative degree three everywhere.
With first gain sign(x) |x|^(3/2), even the actual optimal trajectory
exhibits a singular second level at its initial time.
-/

open FractionalPowerTests
open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ControlAffineSystem

namespace PowerRegularityTests

noncomputable section

abbrev State := ℝ × ℝ × ℝ

def X : State →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def Y : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def W : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def S : ControlAffineSystem State ℝ where
  f := fun z ↦ (z.2.1, z.2.2, 0)
  g := fun _ ↦ (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (Y.lipschitzWith.prodMk (W.lipschitzWith.prodMk
    (LipschitzWith.const _))).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def z₀ : State := (0, 1, 0)

/-- A quadratic with zero slack at the sample. Only the sampled CLF inequality
is used, without assuming a global CLF certificate on the bounded-input system. -/
def energy (z : State) : ℝ := (X z - Y z) ^ 2 + Y z ^ 2 + W z ^ 2

def O : Online ℝ State ℝ Unit where
  S := S
  τ := Schedule.periodic 0 1 zero_lt_one
  steps := 1
  initial := z₀
  b := fun _ ↦ X ∘ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 3
  scale := fun _ _ _ ↦ 1
  exponent := fun q _ i ↦ if i = 0 then q else 1
  V := energy
  rate := 1
  C := fun v ↦ v ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def α : ℕ → ℝ → ℝ := O.gain (3 / 2) ()

def C : StateClassifier State Unit where
  H := fun _ ↦ X
  order := fun _ ↦ 3
  gain := fun _ ↦ α

theorem valid : O.Valid (3 / 2) := by
  intro _ i _
  change 0 < (1 : ℝ) ∧ 1 ≤ (if i = 0 then (3 / 2 : ℝ) else 1)
  split <;> norm_num

theorem linear {i : ℕ} (hi : i ≠ 0) : α i = id := by
  funext s
  change powerGain 1 (if i = 0 then (3 / 2 : ℝ) else 1) s = s
  rw [ite_eq_right hi, powerGain]
  split <;> simp

theorem driftX : S.lieF X = Y := by
  funext z
  rw [lieF, X.hasFDerivAt.fderiv]
  rfl

theorem driftY : S.lieF Y = W := by
  funext z
  rw [lieF, Y.hasFDerivAt.fderiv]
  rfl

theorem driftW : S.lieF W = 0 := by
  funext z
  rw [lieF, W.hasFDerivAt.fderiv]
  rfl

theorem leading (z : State) : S.lieG W z = ContinuousLinearMap.id ℝ ℝ := by
  rw [lieG, W.hasFDerivAt.fderiv]
  rfl

theorem degree : S.HasRelativeDegreeOn X univ 3 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact X.differentiableAt
    · change DifferentiableAt ℝ (S.lieF X) z
      rw [driftX]
      exact Y.differentiableAt
    · change DifferentiableAt ℝ (S.lieF (S.lieF X)) z
      rw [driftX, driftY]
      exact W.differentiableAt
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change S.lieG X z = 0
      rw [lieG, X.hasFDerivAt.fderiv]
      rfl
    · change S.lieG (S.lieF X) z = 0
      rw [driftX, lieG, Y.hasFDerivAt.fderiv]
      rfl
  · intro z _
    change S.lieG (S.lieF (S.lieF X)) z ≠ 0
    rw [driftX, driftY, leading]
    intro h
    exact one_ne_zero (DFunLike.congr_fun h 1)

theorem first : S.autonomousPsi X α 1 = Y + α 0 ∘ X := by
  change S.lieF X + α 0 ∘ X = _
  rw [driftX]

def trial : Trial State ℝ where
  x t := (t, 1, 0)
  z _ := (0, 0)

theorem exact_path (t : ℝ) :
    HasDerivAt trial.x (S.closedLoop (fun _ ↦ 0) (t, trial.x t)) t := by
  change HasDerivAt trial.x (1 + 0, 0 + 0, 0 + 0) t
  rw [add_zero, add_zero]
  exact (hasDerivAt_id' t).prodMk (hasDerivAt_const t ((1, 0) : ℝ × ℝ))

theorem drift_gain : S.lieF (α 0 ∘ X) = fun z ↦ 3 / 2 * Real.sqrt |X z| * Y z := by
  funext z
  change fderiv ℝ (powerGain 1 (3 / 2) ∘ X) z (S.f z) = _
  rw [((gain_deriv (X z)).hasFDerivAt.comp z X.hasFDerivAt).fderiv]
  simp [mul_comm, S, X, Y]

theorem drift_first : S.lieF (S.autonomousPsi X α 1) =
    fun z ↦ W z + 3 / 2 * Real.sqrt |X z| * Y z := by
  rw [first]
  funext z
  have hd : DifferentiableAt ℝ (α 0 ∘ X) z :=
    (gain_deriv (X z)).differentiableAt.comp z X.differentiableAt
  change fderiv ℝ (Y + α 0 ∘ X : State → ℝ) z (S.f z) = _
  rw [fderiv_add Y.differentiableAt hd, add_apply]
  change S.lieF Y z + S.lieF (α 0 ∘ X) z = _
  rw [driftY, drift_gain]

theorem second (z : State) :
    S.autonomousPsi X α 2 z = W z + 3 / 2 * Real.sqrt |X z| * Y z +
      (Y z + powerGain 1 (3 / 2) (X z)) := by
  change S.lieF (S.autonomousPsi X α 1) z + α 1 (S.autonomousPsi X α 1 z) = _
  rw [drift_first, linear one_ne_zero, first]
  rfl

theorem levels :
    S.autonomousPsi X α 0 z₀ = 0 ∧ S.autonomousPsi X α 1 z₀ = 1 ∧
      S.autonomousPsi X α 2 z₀ = 1 := by
  have hx : powerGain 1 (3 / 2) 0 = 0 := by
    rw [powerGain_of_nonneg le_rfl, Real.zero_rpow (by norm_num), mul_zero]
  rw [first, second]
  change 0 = (0 : ℝ) ∧ 1 + powerGain 1 (3 / 2) 0 = 1 ∧
    0 + 3 / 2 * Real.sqrt |(0 : ℝ)| * 1 + (1 + powerGain 1 (3 / 2) 0) = 1
  simp [hx]

theorem core : z₀ ∈ C.core S := by
  intro _
  refine ⟨by exact Nat.succ_pos _, ?_⟩
  intro i hi
  change i < 3 at hi
  change 0 ≤ S.autonomousPsi X α i z₀
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact levels.1.ge
  · exact zero_le_one.trans levels.2.1.ge
  · exact zero_le_one.trans levels.2.2.ge

theorem initial : O.InitialOK (3 / 2) := by
  intro j
  refine ⟨(core j).1, ?_⟩
  intro i hi
  change 0 ≤ S.hocbfPsi (X ∘ Prod.snd) α i (O.τ.tick 0, z₀)
  rw [hocbfPsi_autonomous]
  exact (core j).2 i hi

theorem line : S.autonomousPsi X α 2 ∘ trial.x =
    fun x ↦ 3 / 2 * Real.sqrt |x| + (1 + powerGain 1 (3 / 2) x) := by
  funext t
  rw [Function.comp_apply, second]
  change 0 + 3 / 2 * Real.sqrt |t| * 1 + _ = _
  rw [zero_add, mul_one]
  rfl

/-- No right derivative along the actual forward path, even without negative time. -/
theorem no_right :
    ¬ DifferentiableWithinAt ℝ (S.autonomousPsi X α 2 ∘ trial.x) (Ici 0) 0 := by
  rw [line]
  exact psi_not_diff_right

theorem singular : ¬ DifferentiableAt ℝ (S.autonomousPsi X α 2) z₀ :=
  fun h ↦ no_right (h.comp (f := trial.x) 0 (exact_path 0).differentiableAt).differentiableWithinAt

theorem singular_time (t : ℝ) :
    ¬ DifferentiableAt ℝ (S.hocbfPsi (X ∘ Prod.snd) α 2) (t, z₀) := by
  rw [hocbfPsi_autonomous]
  intro h
  exact singular (h.comp (f := fun z : State ↦ (t, z)) z₀
    (hasFDerivAt_prodMk_right t z₀).differentiableAt)

theorem not_regular : ¬ O.Regular (3 / 2) trial :=
  fun h ↦ singular_time 0 (h.diff () 2 (by decide) 0 (by norm_num [O, Schedule.periodic]))

theorem not_classifier_regular : ¬ C.Regular S :=
  fun h ↦ singular_time 0 ((h.chain ()).regular 2 (by decide) 0 le_rfl z₀)

/-- Defaulting the derivative of the singular layer to zero eliminates
all input dependence in the recursive expression (5.4). -/
theorem row (t u : ℝ) : O.value (3 / 2) () (t, z₀) u = 1 := by
  change S.hocbfValue (X ∘ Prod.snd) α 3 (t, z₀) u = _
  rw [hocbfValue, hocbfPsi_autonomous, hocbfPsi_autonomous]
  change S.lieF (S.autonomousPsi X α 2) z₀ + α 2 (S.autonomousPsi X α 2 z₀) +
    S.lieG (S.autonomousPsi X α 2) z₀ u = _
  rw [levels.2.2, linear (by decide : 2 ≠ 0), lieF, lieG,
    fderiv_zero_of_not_differentiableAt singular]
  simp

theorem iterated_singular : ¬ DifferentiableAt ℝ (S.lieF (α 0 ∘ X)) z₀ := by
  intro hd
  have h := hd.comp (f := trial.x) 0 (exact_path 0).differentiableAt
  have he : S.lieF (α 0 ∘ X) ∘ trial.x = fun x : ℝ ↦ 3 / 2 * Real.sqrt |x| := by
    funext t
    rw [Function.comp_apply, drift_gain]
    exact mul_one _
  rw [he] at h
  exact slope_not_diff h

/-- In (5.21) the same singularity sets only the second drift derivative of
the first gain to zero. The raw leading input term survives. -/
theorem expanded (u : ℝ) : S.autonomousValue X α 3 z₀ u = u + 1 := by
  have ht : S.iteratedLieF (α 0 ∘ S.autonomousPsi X α 0) 2 z₀ = 0 := by
    change fderiv ℝ (S.lieF (α 0 ∘ X)) z₀ (S.f z₀) = 0
    rw [fderiv_zero_of_not_differentiableAt iterated_singular]
    rfl
  have hs : S.iteratedLieF (α 1 ∘ S.autonomousPsi X α 1) 1 z₀ = 0 := by
    rw [linear one_ne_zero, Function.id_comp]
    change S.lieF (S.autonomousPsi X α 1) z₀ = _
    rw [drift_first]
    change 0 + 3 / 2 * Real.sqrt |(0 : ℝ)| * 1 = 0
    simp
  have h2 : S.iteratedLieF X 2 = W := by
    change S.lieF (S.lieF X) = _
    rw [driftX, driftY]
  have h3 : S.iteratedLieF X 3 = 0 := by
    change S.lieF (S.iteratedLieF X 2) = _
    rw [h2, driftW]
  rw [autonomousValue, show (3 : ℕ) - 1 = 2 by rfl, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by rfl, ht, hs, h2, h3,
    leading, levels.2.2, linear (by decide : 2 ≠ 0)]
  simp

theorem inputs : (0 : ℝ) ∈ C.inputs S () z₀ ∧ (-2 : ℝ) ∉ C.inputs S () z₀ ∧
    (0 : ℝ) ≤ O.value (3 / 2) () (0, z₀) (-2) ∧ (-2 : ℝ) ∈ S.inputs := by
  change (0 ∈ S.inputs ∧ 0 ≤ S.autonomousValue X α 3 z₀ 0) ∧
    ¬ (-2 ∈ S.inputs ∧ 0 ≤ S.autonomousValue X α 3 z₀ (-2)) ∧ _
  rw [expanded, expanded, row]
  norm_num [S]

theorem energy_sample (u : ℝ) : S.clfValue energy 1 z₀ u = 0 := by
  have hx := X.hasFDerivAt (x := z₀)
  have hy := Y.hasFDerivAt (x := z₀)
  have hw := W.hasFDerivAt (x := z₀)
  have hd := ((((hx.sub hy).pow 2).add (hy.pow 2)).add (hw.pow 2)).fderiv
  change fderiv ℝ energy z₀ (1, 0, 0) + fderiv ℝ energy z₀ (0, 0, u) + 1 * energy z₀ = 0
  erw [hd]
  norm_num [energy, X, Y, W, z₀]

theorem optimal (t : ℝ) : (O.problem (3 / 2) (t, z₀)).IsOptimal (0, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · change (0 : ℝ) ∈ Icc (-2 : ℝ) 2
    norm_num
  · rintro ⟨⟩
    rw [row]
    exact zero_le_one
  · exact (energy_sample 0).le
  · intro z _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
    simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)

theorem solves : O.Solves (3 / 2) trial where
  screened := initial
  start := by simp [trial, O, Schedule.periodic, z₀]
  optimal := by
    intro n hn
    change n < 1 at hn
    obtain rfl : n = 0 := by omega
    have h0 : trial.x (O.τ.tick 0) = z₀ := by simp [trial, O, Schedule.periodic, z₀]
    rw [h0]
    exact optimal _
  ode := fun _ _ t _ ↦ (exact_path t).hasDerivWithinAt

/-- This is a failure of regularity, compatible with actual safety. -/
theorem safe : O.Safe trial := by
  intro t ht _
  change 0 ≤ t
  simpa [O, Schedule.periodic] using ht.1

/-- 108. Actual relative degree, parameter validity, all initial levels and
one full optimal replay coexist with a singular differentiated level. -/
theorem counterexample :
    S.HasRelativeDegreeOn X univ 3 ∧ O.Valid (3 / 2) ∧ O.InitialOK (3 / 2) ∧
    O.Solves (3 / 2) trial ∧ z₀ ∈ C.core S ∧ (0 : ℝ) ∈ C.inputs S () z₀ ∧
    ¬ O.Regular (3 / 2) trial ∧ ¬ C.Regular S ∧
    ¬ DifferentiableWithinAt ℝ (S.autonomousPsi X α 2 ∘ trial.x) (Ici 0) 0 :=
  ⟨degree, valid, initial, solves, core, inputs.1, not_regular, not_classifier_regular, no_right⟩

end
end PowerRegularityTests
