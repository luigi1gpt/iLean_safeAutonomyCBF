module

import ILeanSafeAutonomyCBF.Learning.Replay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.1, SP1. One optimal two-second hold and counterexample 87

For an initial position a in [1,4], the optimum is zero and x(t) = a - t.
The thresholds for passing SP1, actual safety and a hold certificate differ.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ControlAffineSystem

namespace OnlineChecks

noncomputable section

def O (a : ℝ) : Online (ℝ × ℝ) ℝ ℝ Unit where
  S := {
    f := fun _ ↦ -1
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := Icc (-1) 1
    closed_inputs := isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := Schedule.periodic 0 2 (by norm_num)
  steps := 1
  initial := a
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun θ _ _ ↦ θ.1
  exponent := fun θ _ _ ↦ θ.2
  V := fun x ↦ x ^ 2
  rate := 1 / 2
  C := fun v ↦ v ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def θ : ℝ × ℝ := (1, 1)

def run (a : ℝ) : Trial ℝ ℝ where
  x := fun t ↦ a - t
  z := fun _ ↦ (0, 0)

example (a : ℝ) : (O a).Valid θ :=
  fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩

example (a : ℝ) :
    ((O a).problem θ (0, a)).IsQuadraticProgram ((Unit × Bool) ⊕ Option Unit) :=
  Online.isQP_box (InputBox.scalar (-1) 1) (by
    ext u
    change u ∈ Icc (-1 : ℝ) 1 ↔ ∀ _ : Unit, -1 ≤ u ∧ u ≤ 1
    simp) isQuadraticObjective_norm_sq

example (a : ℝ) :
    ((O a).problem θ (0, a)).HasOptimum ↔
      ∃ u ∈ (O a).S.inputs, ∀ j, 0 ≤ (O a).value θ j (0, a) u :=
  Online.hasOptimum_iff isCompact_Icc (continuous_id.pow 2)

theorem row (a t x u : ℝ) : (O a).value θ () (t, x) u = -1 + x + u := by
  have hpower : powerGain 1 1 x = x := by
    unfold powerGain
    split <;> simp
  change fderiv ℝ Prod.snd (t, x) (1, -1) + powerGain 1 1 x +
    fderiv ℝ (fun z : ℝ ↦ z) x u = _
  rw [hpower, hasFDerivAt_snd.fderiv, fderiv_fun_id]
  rfl

theorem tick (a : ℝ) (n : ℕ) : (O a).τ.tick n = n * (2 : ℝ) :=
  zero_add _

theorem screened {a : ℝ} (ha : 0 ≤ a) : (O a).InitialOK θ := by
  intro _
  refine ⟨by exact Nat.zero_lt_one, ?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  exact ha

theorem regular (a : ℝ) : (O a).Regular θ (run a) where
  scale := fun _ _ _ ↦ zero_le_one
  diff := by
    intro j i hi t _
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  lower := by
    intro j i hi
    change i + 1 < 1 at hi
    omega

theorem optimal {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 4) :
    ((O a).problem θ (0, a)).IsOptimal (0, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨neg_one_lt_zero.le, zero_le_one⟩
  · rintro ⟨⟩
    rw [row]
    change 0 ≤ -1 + a + 0
    linarith
  · change fderiv ℝ (fun x : ℝ ↦ x ^ 2) a (-1) + fderiv ℝ (fun x : ℝ ↦ x ^ 2) a 0
      + 1 / 2 * a ^ 2 ≤ 0
    have hV : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a) a := by
      simpa using! (hasDerivAt_id' a).pow 2
    rw [hV.hasFDerivAt.fderiv]
    simp
    nlinarith
  · intro z _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
    simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)

theorem solves {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 4) : (O a).Solves θ (run a) where
  screened := screened (zero_le_one.trans ha)
  start := by simp [run, O, Schedule.periodic]
  optimal := by
    intro n hn
    change n < 1 at hn
    obtain rfl : n = 0 := by omega
    simpa only [tick, Nat.cast_zero, zero_mul, run, sub_zero] using! optimal ha hb
  ode := by
    intro n _ t _
    change HasDerivWithinAt (fun s ↦ a - s) (-1 + 0) _ t
    rw [add_zero]
    exact ((hasDerivAt_id' t).const_sub a).hasDerivWithinAt

theorem safe_iff (a : ℝ) : (O a).Safe (run a) ↔ 2 ≤ a := by
  unfold Online.Safe
  rw [tick, tick]
  change (∀ t ∈ Icc ((↑(0 : ℕ) : ℝ) * 2) ((↑(1 : ℕ) : ℝ) * 2),
    ∀ _ : Unit, 0 ≤ a - t) ↔ _
  norm_num
  constructor
  · exact fun h ↦ h 2 (by norm_num) le_rfl
  · exact fun h t _ ht ↦ ht.trans h

def Reserve (a : ℝ) : Prop :=
  HasHoldMargin 0 2 (fun t ↦ (O a).value θ () (t, a - t) 0)

theorem reserve_iff (a : ℝ) : Reserve a ↔ 3 ≤ a := by
  constructor
  · intro h
    have h' := HasHoldMargin.nonneg h (t := 2) ⟨by norm_num, le_rfl⟩
    rw [row] at h'
    linarith
  · intro ha
    refine ⟨1, zero_le_one, ?_, ?_⟩
    · simp only [row]
      linarith
    · intro t _
      simp only [row]
      linarith

/-- Counterexample 87. True SP1 success, active at the first sample, unsafe execution. -/
theorem optimal_unsafe :
    (O 1).Solves θ (run 1) ∧ (O 1).value θ () (0, 1) 0 = 0 ∧ ¬ (O 1).Safe (run 1) := by
  rw [row, safe_iff]
  exact ⟨solves le_rfl (by norm_num), by norm_num, by norm_num⟩

/-- Safety can hold without the row remaining feasible throughout the hold. -/
example : (O 2).Solves θ (run 2) ∧ (O 2).Safe (run 2) ∧ ¬ Reserve 2 := by
  rw [safe_iff, reserve_iff]
  exact ⟨solves (by norm_num) (by norm_num), le_rfl, by norm_num⟩

/-- Apply the general sufficient condition with a nonzero loss rate. -/
example : (O 3).Safe (run 3) := by
  apply (solves (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)).safe_of_margin (regular 3)
  intro n hn j
  change n < 1 at hn
  obtain rfl : n = 0 := by omega
  rw [tick, tick]
  norm_num
  exact (reserve_iff 3).mpr le_rfl

/-- The held row has one zero. For a = 3 this is the final endpoint. -/
theorem first_physical {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 3) :
    ((O a).physical () θ (run a) 1).First (a - 1) := by
  have hrow (t : ℝ) : ((O a).physical () θ (run a) 1).residual t = -1 + (a - t) + 0 := by
    simp only [Online.physical, row]
    split <;> rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change a - 1 ∈ Icc ((O a).τ.tick 0) ((O a).τ.tick 1) ∧ 0 < (1 : ℕ)
    rw [tick, tick]
    norm_num
    constructor <;> linarith
  · rw [hrow]
    ring
  · intro t ht
    have h := ht.2
    rw [hrow] at h
    linarith

/-- The observed physical score is identical for both safe and unsafe runs.
The optional terminal test is disabled. -/
theorem verified_score {a : ℝ} (ha : 1 ≤ a) (hb : a ≤ 3) :
    ((O a).offline () (fun _ ↦ run a) (fun _ ↦ 1) univ true).Verified (θ, 1) := by
  refine ⟨⟨fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩, screened (zero_le_one.trans ha)⟩,
    ⟨rfl, solves ha (by linarith), mem_univ _⟩, ?_⟩
  change ((O a).physical () θ (run a) 1).Score 1
  refine ⟨a - 1, first_physical ha hb, ?_⟩
  change a - (a - 1) = 1
  ring

/-- The single decision time misses every contact after the first instant. -/
theorem no_grid_score {a : ℝ} (ha : 1 < a) :
    ¬ ∃ d, ((O a).sampled () θ (run a) 1).Score d := by
  rw [Online.sampled_score_iff]
  rintro ⟨k, hk, h⟩
  obtain rfl : k = 0 := by omega
  rw [row, tick] at h
  simp only [run, Nat.cast_zero, zero_mul] at h
  linarith

example : ((O 1).offline () (fun _ ↦ run 1) (fun _ ↦ 1) univ true).Verified (θ, 1) ∧
    ¬ (O 1).Safe (run 1) :=
  ⟨verified_score le_rfl (by norm_num), optimal_unsafe.2.2⟩

example : IsClassK (powerGain 1 (3 / 2)) 4 ∧
    HasDerivWithinAt (powerGain 1 (3 / 2)) 0 (Ici 0) 0 := by
  refine ⟨powerGain_isClassK zero_lt_one (by norm_num) (by norm_num), ?_⟩
  have h := powerGain_hasDerivWithinAt (p := 1) (q := 3 / 2) (s := 0) (by norm_num) le_rfl
  rw [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 - 1 ≠ 0), mul_zero, mul_zero] at h
  exact h

end
end OnlineChecks
