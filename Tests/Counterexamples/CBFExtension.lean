module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A one-sided class K witness need not control negative barrier values

The derivative row of (2.20) holds along the entire trajectory, including
after it leaves the safe set. This does not satisfy the all-state selection
hypothesis of Theorem 2.1. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace CBFExtensionCounterexample

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 0
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def α (s : ℝ) : ℝ := if s < 0 then 2 else s
def x (t : ℝ) : ℝ := -(t * t)
def u (t : ℝ) : ℝ := -(t + t)

theorem alpha_of_nonneg {s : ℝ} (hs : 0 ≤ s) : α s = s := ite_eq_right (not_lt.mpr hs)

theorem classK : ClassKOn α (Ici 0) := by
  refine ⟨⟨1, ?_⟩, ?_, alpha_of_nonneg le_rfl⟩
  · intro a ha b hb
    rw [alpha_of_nonneg ha, alpha_of_nonneg hb]
    exact LipschitzWith.id a b
  · intro a ha b hb hab
    rwa [alpha_of_nonneg ha, alpha_of_nonneg hb]

theorem value (s v : ℝ) : S.cbfValue id α s v = v + α s := by
  simp [cbfValue, lieF, lieG, S, fderiv_id]

theorem barrier : S.IsCBFWith id α := by
  refine ⟨contDiff_id, Or.inr classK, ?_, ?_⟩
  · intro s hs
    have h0 : (0 : ℝ) ∈ S.inputs := by norm_num [S]
    refine le_iSup_of_le (⟨0, h0⟩ : S.inputs) (EReal.coe_nonneg.mpr ?_)
    change 0 ≤ s at hs
    simpa [value, alpha_of_nonneg hs] using hs
  · intro s _ h
    have h1 := DFunLike.congr_fun h 1
    simp [lieG, S, fderiv_id] at h1

theorem initial : x 0 = 0 := by simp [x]

theorem solution : IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 1) := by
  intro t _
  have hd := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).neg
  unfold x
  simpa [u, closedLoop, S, Pi.neg_def, Pi.mul_def] using
    (hd.hasDerivWithinAt (s := Icc 0 1))

theorem input_row (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    u t ∈ S.safeInputs id α (x t) := by
  have hu : u t ∈ S.inputs := by
    change -(2 : ℝ) ≤ -(t + t) ∧ -(t + t) ≤ 2
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨hu, ?_⟩
  rw [value]
  by_cases h : t = 0
  · simp [h, u, initial, classK.zero]
  · have ht' := lt_of_le_of_ne ht.1 (Ne.symm h)
    have hx : x t < 0 := neg_neg_of_pos (mul_pos ht' ht')
    rw [α, ite_eq_left hx]
    exact neg_le_iff_add_nonneg.mp (show -(2 : ℝ) ≤ u t from hu.1)

theorem unsafe_end : x 1 < 0 := by norm_num [x]

def P (z : ℝ) : OCP ℝ ℝ Unit where
  sys := S
  box := InputBox.scalar (-2) 2
  inputs_eq := by ext v; exact InputBox.mem_scalar.symm
  T := 1
  T_pos := zero_lt_one
  initial := z
  target := 0
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def data : (P 0).CBFData where
  α := α
  classK := Or.inr classK
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

/-- Even a valid class K witness on the safe side is insufficient on this path.
The statement concerns the same trajectory, not nonexistence of another safe one. -/
theorem unsafe_path :
    (∃ δ, data.Feasible x u δ) ∧ ¬ (P 0).Feasible x u := by
  constructor
  · apply OCP.CBFData.exists_slack_iff.mpr
    exact ⟨⟨initial, solution, fun t ht ↦ (input_row t ht).1⟩, fun t ht ↦ (input_row t ht).2⟩
  · intro h
    exact unsafe_end.not_ge (h.safe 1 ⟨zero_le_one, le_rfl⟩)

/-- The zero trajectory is a different, safe witness for this same initial state. -/
theorem other_safe_path : (P 0).IsFeasible := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, ⟨rfl, ?_, ?_⟩, fun _ _ ↦ le_rfl⟩
  · intro t _
    change HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (0 + 0) (Icc 0 1) t
    rw [zero_add]
    exact hasDerivWithinAt_const _ _ _
  · intro _ _
    change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2
    norm_num

def fromOutside : (P (-1)).CBFData where
  α := id
  classK := Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

/-- With α = id and unsafe initial state, x(t) = t - 1 passes the derivative
constraint, while every original trajectory violates (2.18) at time zero. -/
theorem unsafe_initial : fromOutside.IsFeasible ∧ ¬ (P (-1)).IsFeasible := by
  constructor
  · refine ⟨fun t ↦ t - 1, fun _ ↦ 1, OCP.CBFData.exists_slack_iff.mpr ?_⟩
    refine ⟨⟨by change (0 : ℝ) - 1 = -1; simp, ?_, ?_⟩, ?_⟩
    · intro t _
      change HasDerivWithinAt (fun s : ℝ ↦ s - 1) (0 + 1) (Icc 0 1) t
      rw [zero_add]
      exact ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt
    · intro _ _
      change (-2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2
      norm_num
    · intro t ht
      change 0 ≤ S.cbfValue id id (t - 1) 1
      simp [cbfValue, lieF, lieG, S]
      linarith [ht.1]
  · intro h
    exact (by norm_num : ¬ (0 : ℝ) ≤ -1) h.initial_safe

end

end CBFExtensionCounterexample
