module

import ILeanSafeAutonomyCBF.Learning.AugmentedQP
import ILeanSafeAutonomyCBF.HOCBF.Book
import ILeanSafeAutonomyCBF.OptimalControl.Problem
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 92b: the literal common order in (5.22)

Both rows use m = 1 and the identity gain. Multiplication by the positive
state-dependent factor exp(v) preserves every label but changes the row.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace EqualOrderQPCounterexample

noncomputable section

abbrev State := ℝ × ℝ
abbrev Input := EuclideanSpace ℝ (Fin 2)

def box : InputBox Input (Fin 2) := InputBox.euclidean ![-2, -1] 0

def drift (q : ℝ) := -1 - 4 * (2 * q - 1) / (1 + q ^ 2)

def S : ControlAffineSystem State Input where
  f z := (0, drift z.1)
  g _ := (EuclideanSpace.proj 0).prod
    ((-2 : ℝ) • EuclideanSpace.proj 0 + EuclideanSpace.proj 1)
  inputs := box.inputs
  closed_inputs := box.isClosed_inputs
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    unfold drift
    fun_prop (disch := intros; nlinarith)
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem inputs (a : Input) :
    a ∈ S.inputs ↔ (-2 ≤ a 0 ∧ a 0 ≤ 0) ∧ (-1 ≤ a 1 ∧ a 1 ≤ 0) := by
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2

def b : State → ℝ := Prod.fst
def H (z : State) := z.1 * Real.exp z.2
def C : StateClassifier State Unit := ⟨fun _ ↦ H, fun _ ↦ 1, fun _ _ ↦ id⟩

def O : Online Unit State Input Unit where
  S := S
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 1
  initial := (1, 0)
  b := fun _ ↦ b ∘ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun z ↦ z.1 ^ 2 + z.2 ^ 2
  rate := 1
  C := fun x ↦ x ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem quadratic (t : ℝ) (z : State) :
    (O.augmented () C (t, z)).IsQuadraticProgram
      ((Fin 2 × Bool) ⊕ Option (Unit ⊕ Unit)) :=
  Online.augmented_isQP_box box rfl isQuadraticObjective_norm_sq

theorem db (z v : State) : fderiv ℝ b z v = v.1 := by
  erw [hasFDerivAt_fst.fderiv]
  rfl

theorem dH (z v : State) :
    fderiv ℝ H z v = Real.exp z.2 * (v.1 + z.1 * v.2) := by
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul hasFDerivAt_snd.exp).fderiv]
  simp
  ring

theorem input_H (z : State) (a : Input) :
    S.lieG H z a = Real.exp z.2 * ((1 - 2 * z.1) * a 0 + z.1 * a 1) := by
  change fderiv ℝ H z (a 0, -2 * a 0 + a 1) = _
  rw [dH]
  ring

theorem degree_b : S.HasRelativeDegreeOn b univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiable_fst _, ?_⟩
  intro z _ h
  have he := DFunLike.congr_fun h (!₂[1, 0] : Input)
  change fderiv ℝ b z (S.g z _) = 0 at he
  rw [db] at he
  exact one_ne_zero he

theorem degree_H : S.HasRelativeDegreeOn H univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, ?_, ?_⟩
  · intro z _
    unfold H
    fun_prop
  · intro z _ h
    have vanish (a : Input) : (1 - 2 * z.1) * a 0 + z.1 * a 1 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (Real.exp_pos z.2).ne'
      rw [← input_H, h]
      rfl
    have hu : (1 - 2 * z.1) * 1 + z.1 * 0 = 0 := vanish !₂[1, 0]
    have hw : (1 - 2 * z.1) * 0 + z.1 * 1 = 0 := vanish !₂[0, 1]
    linarith

theorem regular : C.Regular S := by
  refine ⟨fun _ ↦ ?_, ?_, fun _ _ _ _ hr ↦ hr.le⟩
  · change S.HasHOCBFChain (H ∘ Prod.snd) (fun _ ↦ id) 1 0
    refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree_H.mono (subset_univ _)
      ((nonempty_Ici.prod univ_nonempty).image _)), ?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · intro t _ z
      unfold H
      fun_prop
    · intro i _
      exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
        strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      change DifferentiableAt ℝ (H ∘ Prod.snd) (t, z)
      unfold H
      fun_prop
    · intro i hi
      omega
  · intro _ i l h
    change i + l + 1 < 1 at h
    omega

theorem physical (t : ℝ) (z : State) (a : Input) :
    O.value () () (t, z) a = z.1 + a 0 := by
  change S.hocbfValue (b ∘ Prod.snd) (O.gain () ()) 1 (t, z) a = _
  rw [hocbfValue, hocbfPsi_autonomous]
  change fderiv ℝ b z (0, drift z.1) + powerGain 1 1 z.1 +
    fderiv ℝ b z (a 0, -2 * a 0 + a 1) = _
  rw [db, db]
  simp only [powerGain, Real.rpow_one]
  split <;> ring

def r (q : ℝ) := 4 * q / (1 + q ^ 2)

theorem learned (z : State) (a : Input) :
    S.autonomousValue H (fun _ ↦ id) 1 z a =
      Real.exp z.2 * ((1 - 2 * z.1) * (a 0 + r z.1) + z.1 * a 1) := by
  rw [autonomousValue, Nat.sub_self, Finset.sum_range_zero, add_zero]
  change fderiv ℝ H z (0, drift z.1) + S.lieG H z a + H z = _
  rw [dH, input_H]
  unfold H drift r
  ring

theorem learned_iff (z : State) (a : Input) :
    a ∈ C.jointInputs S z ↔ a ∈ S.inputs ∧
      0 ≤ (1 - 2 * z.1) * (a 0 + r z.1) + z.1 * a 1 := by
  have he : a ∈ C.inputs S () z ↔ a ∈ S.inputs ∧
      0 ≤ (1 - 2 * z.1) * (a 0 + r z.1) + z.1 * a 1 := by
    change (a ∈ S.inputs ∧ 0 ≤ S.autonomousValue H (fun _ ↦ id) 1 z a) ↔ _
    rw [learned, mul_nonneg_iff_of_pos_left (Real.exp_pos _)]
  exact ⟨fun h ↦ he.mp (h.2 ()), fun h ↦ ⟨h.1, fun _ ↦ he.mpr h⟩⟩

theorem original (t : ℝ) (z : State) :
    (O.problem () (t, z)).IsFeasible ↔ 0 ≤ z.1 := by
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    have hp := h ()
    rw [physical] at hp
    linarith [((inputs a).mp ha).1.2]
  · intro hz
    refine ⟨0, (inputs 0).mpr (by norm_num), ?_⟩
    rintro ⟨⟩
    simpa [physical] using hz

theorem r_bounds {q : ℝ} (hq : 0 ≤ q) : 0 ≤ r q ∧ r q ≤ 2 := by
  have hd : 0 < 1 + q ^ 2 := by nlinarith
  refine ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  nlinarith [sq_nonneg (q - 1)]

def pick (z : State) : Input := !₂[-r z.1, 0]

theorem selected (z : State) (hz : 0 ≤ z.1) : pick z ∈ C.jointInputs S z := by
  rw [learned_iff, inputs]
  change ((-2 ≤ -r z.1 ∧ -r z.1 ≤ 0) ∧ (-1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0)) ∧
    0 ≤ (1 - 2 * z.1) * (-r z.1 + r z.1) + z.1 * 0
  have h := r_bounds hz
  exact ⟨⟨⟨neg_le_neg h.2, neg_nonpos.mpr h.1⟩, by norm_num⟩, by simp⟩

theorem conflict (t : ℝ) : ¬ (O.augmented () C (t, 1, 0)).IsFeasible := by
  rw [Online.augmented_isFeasible_iff]
  rintro ⟨a, ha, h⟩
  obtain ⟨hu, hl⟩ := (learned_iff _ _).mp ha
  have hp := h ()
  rw [physical] at hp
  norm_num [r] at hl hp
  linarith [((inputs a).mp hu).2.2]

/-- The entire open strip between q = 1/2 and q = √3 is lost. -/
theorem exact_augmented (t : ℝ) (z : State) :
    (O.augmented () C (t, z)).IsFeasible ↔ 0 ≤ z.1 ∧ (z.1 ≤ 1 / 2 ∨ 3 ≤ z.1 ^ 2) := by
  have hd : 0 < 1 + z.1 ^ 2 := by nlinarith
  rw [Online.augmented_isFeasible_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨hu, hl⟩ := (learned_iff z a).mp ha
    have hp := h ()
    rw [physical] at hp
    have hz : 0 ≤ z.1 := by linarith [((inputs a).mp hu).1.2]
    refine ⟨hz, or_iff_not_imp_left.mpr fun hn ↦ ?_⟩
    have hw := mul_nonpos_of_nonneg_of_nonpos hz ((inputs a).mp hu).2.2
    have hneg : 1 - 2 * z.1 < 0 := by linarith
    have hm := nonpos_of_mul_nonneg_right
      (by linarith : 0 ≤ (1 - 2 * z.1) * (a 0 + r z.1)) hneg
    have hr : r z.1 ≤ z.1 := by linarith
    have hb := (div_le_iff₀ hd).mp hr
    exact le_of_mul_le_mul_left (by linarith : z.1 * 3 ≤ z.1 * z.1 ^ 2) (by linarith)
  · rintro ⟨hz, hq | hq⟩
    · refine ⟨0, (learned_iff _ _).mpr ⟨(inputs 0).mpr (by norm_num), ?_⟩, ?_⟩
      · simpa using mul_nonneg (by linarith : 0 ≤ 1 - 2 * z.1) (r_bounds hz).1
      · rintro ⟨⟩
        simpa [physical] using hz
    · have hr : r z.1 ≤ z.1 := (div_le_iff₀ hd).mpr
        (by linarith [mul_le_mul_of_nonneg_left hq hz])
      refine ⟨pick z, selected z hz, ?_⟩
      rintro ⟨⟩
      rw [physical]
      exact sub_nonneg.mpr hr

def P (z : State) : OCP State Input (Fin 2) where
  sys := S
  box := box
  inputs_eq := rfl
  T := 1
  T_pos := zero_lt_one
  initial := z
  target := 0
  running := fun s ↦ s ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := b
  smooth := contDiff_fst

def coast (z : State) (t : ℝ) : State := (z.1, z.2 + t * drift z.1)

/-- Zero input keeps the physical barrier constant throughout the horizon. -/
theorem exact_ocp (z : State) : (P z).IsFeasible ↔ 0 ≤ z.1 := by
  refine ⟨fun h ↦ h.initial_safe, fun hz ↦ ⟨coast z, fun _ ↦ 0, ⟨?_, ?_,
    fun _ _ ↦ (inputs 0).mpr (by norm_num)⟩, fun _ _ ↦ hz⟩⟩
  · change coast z 0 = z
    simp [coast]
  · intro t _
    change HasDerivWithinAt (coast z) (S.closedLoop (fun _ ↦ 0) (t, coast z t)) (Icc 0 1) t
    rw [closedLoop, map_zero, add_zero]
    have hd := (hasDerivAt_const t z.1).prodMk
      (((hasDerivAt_id' t).mul_const (drift z.1)).const_add z.2)
    rw [one_mul] at hd
    exact hd.hasDerivWithinAt

theorem score (z : State) : 0 ≤ H z ↔ 0 ≤ z.1 :=
  mul_nonneg_iff_of_pos_right (Real.exp_pos _)

theorem exact_region : C.Exact (P (1, 0)).feasibleStarts := by
  apply Set.ext
  intro z
  change (∀ _ : Unit, 0 ≤ H z) ↔ (P z).IsFeasible
  rw [exact_ocp, ← score]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem counterexample (t : ℝ) :
    S.HasRelativeDegreeOn b univ 1 ∧ S.HasRelativeDegreeOn H univ 1 ∧
    C.Regular S ∧ C.Exact (P (1, 0)).feasibleStarts ∧
    (∀ s z, (O.problem () (s, z)).IsFeasible ↔ 0 ≤ H z) ∧
    (∀ z, 0 ≤ H z → pick z ∈ C.jointInputs S z) ∧
    0 < b (1, 0) ∧ 0 < H (1, 0) ∧ (1, 0) ∈ C.core S ∧
    (P (1, 0)).IsFeasible ∧ (O.problem () (t, 1, 0)).IsFeasible ∧
    ¬ (O.augmented () C (t, 1, 0)).IsFeasible := by
  refine ⟨degree_b, degree_H, regular, exact_region, fun s z ↦ (original s z).trans (score z).symm,
    fun z h ↦ selected z ((score z).mp h), zero_lt_one, by simp [H], ?_,
    (exact_ocp _).mpr zero_le_one, (original _ _).mpr zero_le_one, conflict t⟩
  rw [C.core_eq_of_order_one S (fun _ ↦ rfl)]
  exact fun _ ↦ (score _).mpr zero_le_one

end

end EqualOrderQPCounterexample
