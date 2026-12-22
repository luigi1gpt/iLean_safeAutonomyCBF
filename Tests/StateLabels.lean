module

import ILeanSafeAutonomyCBF.Learning.StateLabels
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Regular obstacle, prefix restriction and relative features -/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace StateLabelChecks

noncomputable section

def O : Online Unit ℝ ℝ Unit where
  S := {
    f := fun _ ↦ -1
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := Icc 0 1
    closed_inputs := isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 2
  initial := 2
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ x ^ 2
  rate := 1 / 2
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def run (a : ℝ) : Trial ℝ ℝ where
  x t := a - t
  z _ := (0, 0)

theorem optimum {x : ℝ} (t : ℝ) (ha : 1 ≤ x) (hb : x ≤ 4) :
    (O.problem () (t, x)).IsOptimal (0, 0) := by
  refine ⟨Online.feasible_iff.mpr ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩
  · intro _
    change 0 ≤ fderiv ℝ Prod.snd (t, x) (1, -1) + powerGain 1 1 x +
      fderiv ℝ (fun z : ℝ ↦ z) x 0
    rw [hasFDerivAt_snd.fderiv, powerGain_of_nonneg (zero_le_one.trans ha)]
    simp
    linarith
  · change fderiv ℝ (fun v : ℝ ↦ v ^ 2) x (-1) + fderiv ℝ (fun v : ℝ ↦ v ^ 2) x 0
      + 1 / 2 * x ^ 2 ≤ 0
    have hV : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * x) x := by
      simpa using! (hasDerivAt_id' x).pow 2
    rw [hV.hasFDerivAt.fderiv]
    simp
    nlinarith
  · intro z _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖z.1‖ ^ 2 + 1 * z.2 ^ 2
    simpa using add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg z.2)

theorem solves {a : ℝ} (ha : a ∈ Icc (2 : ℝ) 4) :
    ({O with initial := a} : Online Unit ℝ ℝ Unit).Solves () (run a) where
  screened := by
    refine fun _ ↦ ⟨Nat.zero_lt_one, ?_⟩
    intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact (by norm_num : (0 : ℝ) ≤ 2).trans ha.1
  start := by simp [run, O, SampledData.Schedule.periodic]
  optimal := by
    intro n hn
    change n < 2 at hn
    change (O.problem () (O.τ.tick n, a - O.τ.tick n)).IsOptimal (0, 0)
    apply optimum
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        norm_num [O, SampledData.Schedule.periodic] <;> linarith [ha.1]
    · exact (sub_le_self a (by simp [O, SampledData.Schedule.periodic])).trans ha.2
  ode := by
    intro i _ t _
    change HasDerivWithinAt (fun s ↦ a - s) (-1 + 0) _ t
    rw [add_zero]
    exact ((hasDerivAt_id' t).const_sub a).hasDerivWithinAt

theorem passed {a : ℝ} (ha : a ∈ Icc (2 : ℝ) 4) :
    O.QPLabel () 2 a (run a) 1 := by
  obtain ⟨hn, hp, hf⟩ := Online.positive_label_iff.mp
    ((solves ha).positive_label (show 0 < 2 by decide))
  exact Online.positive_label_iff.mpr ⟨hn, ⟨hp.start, hp.optimal, hp.ode⟩, hf⟩

theorem regular : O.IsRegularObstacle () () (Icc 2 4) :=
  ⟨⟨2, by norm_num⟩, show 0 < 2 by decide, fun _ hx _ hy ↦
    iff_of_true ⟨_, passed hx⟩ ⟨_, passed hy⟩⟩

example : O.LabelDepth () () (Icc 2 4) 1 := .inl ⟨regular, rfl⟩

example : ¬ O.IsIrregularObstacle () () (Icc 2 4) :=
  fun h ↦ (Online.irregular_iff_not_regular regular.1 regular.2.1).mp h regular

example : O.QPLabel () 1 3 (run 3) 1 :=
  (passed (by norm_num : (3 : ℝ) ∈ Icc 2 4)).prefix Nat.zero_lt_one (by decide)

example : ∃ u ∈ O.S.inputs, 0 ≤ O.value () () (O.τ.tick 0, 4) u := by
  have h := regular.all_of_witness (x := 2) (by norm_num)
    ⟨run 2, passed (by norm_num)⟩ 4 (by norm_num)
  exact Online.isolated_feasible_iff.mp
    (Online.hasQPPath_one_iff.mp (h.prefix Nat.zero_lt_one regular.2.1))

example (ℓ : ℤ) : ¬ O.QPLabel () 0 2 (run 2) ℓ := by
  rintro ⟨i, hi, _⟩
  exact Nat.not_lt_zero _ hi

example : ¬ O.IsRegularObstacle () () ∅ := fun h ↦ not_nonempty_empty h.1

example : (-1 : ℝ) ∈ O.unsafeSet () 0 := (neg_one_lt_zero : (-1 : ℝ) < 0)

example (c d : ℝ) (x : ℝ × ℝ) (H : ℝ × ℝ → ℝ) :
    H (relativeState (c + d) (x.1 + d, x.2)) = H (relativeState c x) :=
  congrArg H (relativeState_translate c d x)

/-- Dropping velocity can identify states whose labels are opposite. -/
example : ¬ ∃ H, FitsStates Prod.fst H (fun x : ℝ × ℝ ↦ 0 ≤ x.2) univ := by
  intro h
  exact (not_le.mpr neg_one_lt_zero)
    ((exists_fitsStates_iff.mp h (0, 0) trivial (0, -1) trivial rfl).mp le_rfl)

end
end StateLabelChecks
