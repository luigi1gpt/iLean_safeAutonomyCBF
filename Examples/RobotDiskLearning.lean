module

public import Examples.RobotDiskStop
public import ILeanSafeAutonomyCBF.Learning.Horizon
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A learned half-space for the composite obstacle

A synthetic score, not an inferred fit to the numerical data in Figure 5.6.
Both indices share one row. The physical constraints keep both disks.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning

namespace Examples.RobotDisks

@[expose] public noncomputable section

def score (k : ℝ) (z : State) : ℝ := 1.5 - z.2.2.2 - k * (z.1 - 1)

def cap (k : ℝ) : StateClassifier State Bool :=
  ⟨fun _ ↦ score k, fun _ ↦ 1, fun _ _ ↦ id⟩

theorem score_diff (k : ℝ) (z : State) :
    DifferentiableAt ℝ (score k) z ∧
      ∀ w, fderiv ℝ (score k) z w = -w.2.2.2 - k * w.1 := by
  have h := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have g := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have d := (h.snd.snd.const_sub (1.5 : ℝ)).sub ((g.sub_const 1).const_mul k)
  refine ⟨d.differentiableAt, fun w ↦ ?_⟩
  erw [d.fderiv]
  simp

theorem score_degree (k : ℝ) : S.HasRelativeDegreeOn (score k) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun z _ ↦ (score_diff k z).1, ?_⟩
  intro z _ he
  have h : S.lieG (score k) z !₂[0, 1] = 0 := by rw [he]; rfl
  rw [lieG, ContinuousLinearMap.comp_apply, (score_diff k z).2] at h
  change -(1 : ℝ) - k * 0 = 0 at h
  norm_num at h

theorem score_core (k : ℝ) : good ∈ (cap k).core S := by
  rw [StateClassifier.core_eq_of_order_one _ _ (fun _ ↦ rfl)]
  intro j
  change 0 ≤ score k good
  simp [score, good, axis]

theorem cap_inputs (k : ℝ) (z : State) (u : Input) :
    u ∈ (cap k).jointInputs S z ↔
      u ∈ S.inputs ∧ 0 ≤ -u 1 - k * (z.2.2.2 * Real.cos z.2.2.1) + score k z := by
  have row (j : Bool) : u ∈ (cap k).inputs S j z ↔
      u ∈ S.inputs ∧ 0 ≤ -u 1 - k * (z.2.2.2 * Real.cos z.2.2.1) + score k z := by
    rw [(cap k).inputs_eq_bookInputs S j Nat.one_pos 0 z, mem_bookInputs_iff]
    change (u ∈ S.inputs ∧ 0 ≤ S.bookValue (score k ∘ Prod.snd)
      (fun _ ↦ id) 1 (0, z) u) ↔ _
    rw [bookValue_one_autonomous, cbfValue, lieF, lieG, ContinuousLinearMap.comp_apply,
      ← map_add, dynamics, (score_diff k z).2]
    rfl
  exact ⟨fun h ↦ (row false).mp (h.2 false), fun h ↦ ⟨h.1, fun j ↦ (row j).mpr h⟩⟩

theorem cap_good (k : ℝ) (u : Input) :
    u ∈ (cap k).jointInputs S good ↔ u ∈ S.inputs ∧ u 1 ≤ -(1.5 * k) := by
  rw [cap_inputs]
  simp only [good, axis, score, Real.cos_zero, mul_one, sub_self, mul_zero, add_zero]
  exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith

def command (k : ℝ) : Input × ℝ := (!₂[0, -(1.5 * k)], 0)

theorem command_feasible (t k : ℝ) (hk : 0 ≤ k) (hb : k ≤ 1 / 3) :
    (O.augmented () (cap k) (t, good)).Feasible (command k) := by
  have ha : -(1.5 * k) ∈ Icc (-0.5 : ℝ) 0 := ⟨by linarith, by linarith⟩
  have hu : (command k).1 ∈ S.inputs := by
    rw [inputs]
    change (-0.2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0.2) ∧ -0.5 ≤ -(1.5 * k) ∧ -(1.5 * k) ≤ 0.5
    exact ⟨by norm_num, ha.1, ha.2.trans (by norm_num)⟩
  refine Online.augmented_feasible_iff.mpr ⟨Online.feasible_iff.mpr ⟨hu, ?_, ?_⟩,
    (cap_good k _).mpr ⟨hu, le_rfl⟩⟩
  · intro j
    cases j
    · rw [good, axis_row _ _ _ (by norm_num)]
      change 0 ≤ 15 - (1 : ℝ) - 2 * 1.5 - -(1.5 * k)
      linarith
    · exact far_row 1 1.5 t _ (by norm_num) (by norm_num) ha
  · change S.clfValue O.V O.rate (axis 1 1.5) _ ≤ 0
    rw [clf_axis]
    norm_num

theorem augmented_threshold (t k : ℝ) (hk : 0 ≤ k) :
    (O.augmented () (cap k) (t, good)).IsFeasible ↔ k ≤ 1 / 3 := by
  refine ⟨?_, fun hb ↦ ⟨_, command_feasible t k hk hb⟩⟩
  rintro ⟨z, hz⟩
  obtain ⟨hu, ha⟩ := (cap_good k _).mp (Online.augmented_feasible_iff.mp hz).2
  linarith [((inputs _).mp hu).2.1]

theorem command_optimal (t k : ℝ) (hk : 0 ≤ k) (hb : k ≤ 1 / 3) :
    (O.augmented () (cap k) (t, good)).IsOptimal (command k) := by
  refine ⟨command_feasible t k hk hb, fun w hw ↦ ?_⟩
  have ha := ((cap_good k _).mp (Online.augmented_feasible_iff.mp hw).2).2
  change ‖(command k).1‖ ^ 2 + 1 * (0 : ℝ) ^ 2 ≤ ‖w.1‖ ^ 2 + 1 * w.2 ^ 2
  rw [norm_sq, norm_sq]
  change (0 : ℝ) ^ 2 + (-(1.5 * k)) ^ 2 + 1 * 0 ^ 2 ≤ _
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ 1.5 * k)
    (by linarith : 1.5 * k ≤ -w.1 1) 2
  linarith [sq_nonneg (w.1 0), sq_nonneg w.2]

end

end Examples.RobotDisks
