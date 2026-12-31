module

import ILeanSafeAutonomyCBF.OptimalControl.HardRows
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 172. Nominal hard rows under additive disturbance

The reference plan starts at 1/4 and reaches 3/4. Exact replay of its input
with w = −1 satisfies the three strict nominal tests but crosses b = 0.
All three gains use the identity on the whole real line. For comparison,
robustifying against the closed unit interval singles out u = 1 − x.
-/

open SafeAutonomyCBF SafeAutonomyCBF.FreeOCP Set

namespace Counterexamples.HardSafety

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-1) 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  states := InputBox.scalar (-2) 2
  X := univ
  t₀ := 0
  initial := 1 / 4
  target := 3 / 4
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - 1 / 2) ^ 2
  nonneg _ _ _ := sq_nonneg _

def nominal : Plan ℝ ℝ := ⟨1, fun t ↦ 1 / 4 + t / 2, fun _ ↦ 1 / 2⟩

def D : P.Tracking where
  plan := nominal
  time := one_pos
  w _ := -1
  high _ _ x := {u | 0 ≤ x + u ∧ 0 ≤ 2 - x - u ∧ 0 ≤ 2 + x + u}

def actual : Plan ℝ ℝ := ⟨1, fun t ↦ 1 / 4 - t / 2, fun _ ↦ 1 / 2⟩

theorem reference_feasible : P.Feasible nominal := by
  refine ⟨⟨one_pos, by norm_num [P, nominal], ?_, fun _ _ ↦ InputBox.mem_scalar.mpr
    (by norm_num [nominal]), fun _ _ ↦ mem_univ _, ?_, ?_⟩, by norm_num [P, nominal]⟩
  · intro t _
    simpa [ControlAffineSystem.closedLoop, nominal, model, P] using!
      (((hasDerivAt_id' t).div_const 2).const_add (1 / 4)).hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    apply InputBox.mem_scalar.mpr
    change -2 ≤ 1 / 4 + t / 2 ∧ 1 / 4 + t / 2 ≤ 2
    constructor <;> linarith [ht.1, ht.2]
  · intro _ t ht
    change 0 ≤ 1 / 4 + t / 2
    linarith [show 0 ≤ t from ht.1]

theorem strict_rows (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < actual.x t + actual.u t ∧ 0 < 2 - actual.x t - actual.u t ∧
      0 < 2 + actual.x t + actual.u t := by
  simp only [actual]
  constructor
  · linarith [ht.2]
  constructor <;> linarith [ht.1, ht.2]

theorem accepted : D.Feasible actual := by
  refine ⟨rfl, by norm_num [P, actual], ?_, fun _ _ ↦ InputBox.mem_scalar.mpr
    (by norm_num [actual]), fun _ _ ↦ mem_univ _, ?_, ?_, fun _ _ ↦ mem_univ _⟩
  · intro t _
    have h := (((hasDerivAt_id' t).div_const 2).const_sub (1 / 4)).hasDerivWithinAt
      (s := Icc 0 1)
    convert h using 1 <;>
      norm_num [FreeOCP.Tracking.field, ControlAffineSystem.closedLoop, actual, D, model, P]
  · intro t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    apply InputBox.mem_scalar.mpr
    change -2 ≤ 1 / 4 - t / 2 ∧ 1 / 4 - t / 2 ≤ 2
    constructor <;> linarith [ht.1, ht.2]
  · intro _ t ht
    obtain ⟨hs, hu, hl⟩ := strict_rows t ht
    exact ⟨hs.le, hu.le, hl.le⟩

theorem crossing (t : ℝ) : P.b () (actual.x t) < 0 ↔ 1 / 2 < t := by
  change 1 / 4 - t / 2 < 0 ↔ 1 / 2 < t
  constructor <;> intro h <;> linarith

/-- The signed rows for b = x, bmax = 2 − x and bmin = x + 2. -/
def residual (j : HardRow Unit Unit) (x u : ℝ) : ℝ :=
  match j with
  | .inl _ => x + u
  | .inr (.inl _) => 2 - x - u
  | .inr (.inr _) => 2 + x + u

theorem computed (j : HardRow Unit Unit) (t x u : ℝ) :
    P.hardValue HardSpec.unitLinear j t x u = residual j x u ∧
    ‖P.hardGradient HardSpec.unitLinear j t x‖ = 1 := by
  rw [P.hardValue_unitLinear, P.hardGradient_unitLinear]
  have hid := hasFDerivAt_id (𝕜 := ℝ) x
  rcases j with _ | _ | _
  · change fderiv ℝ id x (0 + u) + x = x + u ∧ ‖fderiv ℝ id x‖ = 1
    simp [ContinuousLinearMap.norm_id, add_comm]
  · change fderiv ℝ (fun y : ℝ ↦ 2 - y) x (0 + u) + (2 - x) = 2 - x - u ∧
      ‖fderiv ℝ (fun y : ℝ ↦ 2 - y) x‖ = 1
    erw [(hid.const_sub 2).fderiv]
    simp [ContinuousLinearMap.norm_id]
    ring
  · change fderiv ℝ (fun y : ℝ ↦ y - -2) x (0 + u) + (x - -2) = 2 + x + u ∧
      ‖fderiv ℝ (fun y : ℝ ↦ y - -2) x‖ = 1
    erw [(hid.sub_const (-2)).fderiv]
    simp [ContinuousLinearMap.norm_id]
    ring

theorem inputs_iff (M t x u : ℝ) :
    u ∈ P.hardInputs HardSpec.unitLinear M t x ↔
      (-1 ≤ u ∧ u ≤ 1) ∧ M ≤ x + u ∧ M ≤ 2 - x - u ∧ M ≤ 2 + x + u := by
  have row (j : HardRow Unit Unit) :
      ‖P.hardGradient HardSpec.unitLinear j t x‖ * M ≤ P.hardValue HardSpec.unitLinear j t x u ↔
      M ≤ residual j x u := by
    rw [(computed j t x u).1, (computed j t x u).2, one_mul]
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨InputBox.mem_scalar.mp hu, (row (.inl ())).mp (h _),
      (row (.inr (.inl ()))).mp (h _), (row (.inr (.inr ()))).mp (h _)⟩
  · rintro ⟨hu, hs, hm, hl⟩
    refine ⟨InputBox.mem_scalar.mpr hu, fun j ↦ (row j).mpr ?_⟩
    rcases j with _ | _ | _
    · exact hs
    · exact hm
    · exact hl

theorem nominal_passes (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    actual.u t ∈ P.hardInputs HardSpec.unitLinear 0 t (actual.x t) ∧
    (∀ j, 0 < P.hardValue HardSpec.unitLinear j t (actual.x t) (actual.u t)) ∧
    actual.u t ∉ P.hardInputs HardSpec.unitLinear 1 t (actual.x t) := by
  obtain ⟨hs, hu, hl⟩ := strict_rows t ht
  refine ⟨(inputs_iff ..).mpr ⟨by norm_num [actual], hs.le, hu.le, hl.le⟩, ?_, ?_⟩
  · intro j
    rw [(computed ..).1]
    rcases j with _ | _ | _
    · exact hs
    · exact hu
    · exact hl
  · intro h
    have h₁ := ((inputs_iff ..).mp h).2.1
    simp only [actual] at h₁
    linarith [ht.1]

theorem smooth (j : HardRow Unit Unit) : Differentiable ℝ (P.hardBarrier j) := by
  rcases j with _ | _ | _
  · exact differentiable_id
  · exact differentiable_id.const_sub 2
  · exact differentiable_id.sub_const (-2)

theorem degree (j : HardRow Unit Unit) :
    P.sys.HasRelativeDegreeOn (P.hardBarrier j) univ 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun x _ ↦ smooth j x, ?_⟩
  intro x _ h
  have hn := (computed j 0 x 0).2
  have he : fderiv ℝ (P.hardBarrier j) x = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun h u
  rw [P.hardGradient_unitLinear, he, norm_zero] at hn
  exact zero_ne_one hn

theorem expansion (j : HardRow Unit Unit) (t x : ℝ) : P.ExpansionAt HardSpec.unitLinear j t x := by
  constructor
  · intro i hi
    rw [HardSpec.unitLinear_order] at hi
    obtain rfl : i = 0 := by omega
    exact smooth j
  · intro i k hik
    rw [HardSpec.unitLinear_order] at hik
    omega
  · rw [HardSpec.unitLinear_order]
    rfl

theorem printed_strict (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (j : HardRow Unit Unit) :
    0 < P.printedValue HardSpec.unitLinear j (actual.x t) (actual.u t) := by
  rw [← P.hardValue_eq_printed _ _ t _ _ (expansion j t _)]
  exact (nominal_passes t ht).2.1 j

/-- All nominal rows are strict, including at the first boundary contact.
The actual derivative at contact is −1/2. -/
theorem counterexample172 :
    P.Feasible D.plan ∧ 0 < P.b () P.initial ∧ D.Execution actual ∧ D.Feasible actual ∧
    (∀ t ∈ Icc (0 : ℝ) 1, actual.u t = D.reference t (actual.x t) ∧ D.w t = -1 ∧
      0 < actual.x t + actual.u t ∧ 0 < 2 - actual.x t - actual.u t ∧
      0 < 2 + actual.x t + actual.u t) ∧
    (∀ j, P.sys.HasRelativeDegreeOn (P.hardBarrier j) univ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, actual.u t ∈ P.hardInputs HardSpec.unitLinear 0 t (actual.x t) ∧
      (∀ j, 0 < P.printedValue HardSpec.unitLinear j (actual.x t) (actual.u t)) ∧
      actual.u t ∉ P.hardInputs HardSpec.unitLinear 1 t (actual.x t)) ∧
    actual.x (1 / 2) = 0 ∧ D.field actual.u (1 / 2, 0) = -1 / 2 ∧
    (∀ t ∈ Ioc (1 / 2 : ℝ) 1, P.b () (actual.x t) < 0) ∧
    actual.x 1 = -1 / 4 ∧ ¬ D.Physical actual := by
  refine ⟨reference_feasible, by norm_num [P], accepted.execution, accepted,
    fun t ht ↦ ⟨rfl, rfl, strict_rows t ht⟩, degree,
    fun t ht ↦ ⟨(nominal_passes t ht).1, printed_strict t ht, (nominal_passes t ht).2.2⟩,
    by norm_num [actual], ?_,
    fun t ht ↦ (crossing t).mpr ht.1, by norm_num [actual], ?_⟩
  · norm_num [FreeOCP.Tracking.field, ControlAffineSystem.closedLoop, actual, D, model, P]
  · intro hp
    exact ((crossing 1).mpr (by norm_num)).not_ge (hp.safe () 1 (right_mem_Icc.mpr zero_le_one))

/-- Repair with the same initial state and the same disturbance w = −1. -/
def repaired : Plan ℝ ℝ :=
  ⟨1, fun t ↦ Real.exp (-t) / 4, fun t ↦ 1 - Real.exp (-t) / 4⟩

theorem repaired_bounds (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < repaired.x t ∧ repaired.x t ≤ 1 / 4 := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  change 0 < Real.exp (-t) / 4 ∧ Real.exp (-t) / 4 ≤ 1 / 4
  constructor <;> linarith [Real.exp_pos (-t)]

theorem repaired_execution : D.Execution repaired := by
  refine ⟨rfl, by norm_num [P, repaired], ?_⟩
  · intro t _
    have h := ((hasDerivAt_id' t).neg.exp.div_const 4).hasDerivWithinAt (s := Icc 0 1)
    convert h using 1 <;>
      simp [FreeOCP.Tracking.field, ControlAffineSystem.closedLoop, D, repaired, model, P]
    ring

theorem repaired_physical : D.Physical repaired := by
  refine ⟨repaired_execution, ?_, fun _ _ ↦ mem_univ _, ?_,
    fun _ t ht ↦ (repaired_bounds t ht).1.le⟩
  · intro t ht
    obtain ⟨hp, hu⟩ := repaired_bounds t ht
    apply InputBox.mem_scalar.mpr
    change -1 ≤ 1 - repaired.x t ∧ 1 - repaired.x t ≤ 1
    constructor <;> linarith
  · intro t ht
    obtain ⟨hp, hu⟩ := repaired_bounds t ht
    apply InputBox.mem_scalar.mpr
    constructor <;> linarith

/-- A common input from the box exists up to noise radius one. -/
theorem threshold (M t x : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
    (P.hardInputs HardSpec.unitLinear M t x).Nonempty ↔ M ≤ 1 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨_, hs, hm, _⟩ := (inputs_iff ..).mp hu
    linarith
  · intro h
    refine ⟨1 - x, (inputs_iff ..).mpr ?_⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

/-- At the threshold, both the safety and upper rows must bind. -/
theorem feedback_iff (t x u : ℝ) (hx : x ∈ Icc (0 : ℝ) 2) :
    u ∈ P.hardInputs HardSpec.unitLinear 1 t x ↔ u = 1 - x := by
  rw [inputs_iff]
  constructor
  · rintro ⟨_, hs, hm, _⟩
    linarith
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

theorem repaired_robust (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    repaired.u t ∈ P.hardInputs HardSpec.unitLinear 1 t (repaired.x t) := by
  obtain ⟨hp, hu⟩ := repaired_bounds t ht
  exact (feedback_iff t _ _ ⟨hp.le, by linarith⟩).mpr rfl

/-- At x = 1 with radius 5/4, all three individual robust rows are attainable
inside the input box but no single input satisfies all rows. -/
theorem conflict :
    (∀ j, ∃ u ∈ P.sys.inputs,
      ‖P.hardGradient HardSpec.unitLinear j 0 1‖ * (5 / 4) ≤
        P.hardValue HardSpec.unitLinear j 0 1 u) ∧
    ¬ (P.hardInputs HardSpec.unitLinear (5 / 4) 0 1).Nonempty := by
  refine ⟨?_, fun h ↦ ?_⟩
  · intro j
    simp only [(computed j 0 1 0).2, one_mul]
    rcases j with _ | _ | _
    · refine ⟨1, InputBox.mem_scalar.mpr (by norm_num), ?_⟩
      rw [(computed ..).1]
      norm_num [residual]
    · refine ⟨-1, InputBox.mem_scalar.mpr (by norm_num), ?_⟩
      rw [(computed ..).1]
      norm_num [residual]
    · refine ⟨0, InputBox.mem_scalar.mpr (by norm_num), ?_⟩
      rw [(computed ..).1]
      norm_num [residual]
  · have := (threshold _ _ _ (by norm_num : (1 : ℝ) ∈ Icc 0 2)).mp h
    norm_num at this

end

end Counterexamples.HardSafety
