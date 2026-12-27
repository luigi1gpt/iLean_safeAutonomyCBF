module

import ILeanSafeAutonomyCBF.EventDriven.JointControl
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two neighboring agents and a shared velocity command

The ego integrator starts at zero. The two neighbors start at -1 and 1.
Their signed speed toward the ego is v. Both velocity-error radii are 1/8.
This is a pointwise test of robust rows, with no assumption of future holds.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven

namespace Tests.PairControl

noncomputable section

def d : Bool → ℝ
  | false => 1
  | true => -1

def sensor (c : ℝ) : AgentBox ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := c
  w _ := 1
  v _ := 1 / 8
  s _ := 1

def neighbor (i : Bool) : AgentBox ℝ Unit := sensor (-d i)

def slope (i : Bool) : (ℝ × ℝ) →L[ℝ] ℝ :=
  d i • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

def b (i : Bool) (p : ℝ × ℝ) : ℝ := slope i p - 1

def model (v : ℝ) (i : Bool) : ControlAffineSystem (ℝ × ℝ) ℝ where
  f _ := (0, d i * v)
  g _ := ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def R (i : Bool) : Envelope Unit := ⟨0, 0, 0, fun _ ↦ d i, fun _ ↦ d i⟩

def j (v : ℝ) (_ : Bool) : ℝ := -v - 1 / 4

def rows (v : ℝ) (i : Bool) : Set ℝ := scalarInputs (j v i) (R i)

theorem derivative (i : Bool) (p : ℝ × ℝ) : fderiv ℝ (b i) p = slope i :=
  ((slope i).hasFDerivAt.sub_const 1).fderiv

theorem sensor_center (c : ℝ) : (c, 0, 0) ∈ (sensor c).samples := by
  refine ⟨mem_modelBox_iff.mpr ⟨mem_univ _, ?_⟩, ?_, ?_⟩ <;> norm_num [sensor]

theorem domain :
    ((0, 0, 0), fun i ↦ (-d i, 0, 0)) ∈ jointPoints (sensor 0) neighbor b := by
  apply jointPoints_sync (sensor_center 0) (fun i ↦ sensor_center (-d i))
  rintro (_ | _) <;> norm_num [sensor, neighbor, b, slope, d]

theorem bounds (v : ℝ) (i : Bool) :
    Bound (pairCell (sensor 0) (neighbor i) (b i)) (model v i) id (fun _ ↦ 1) (R i) (j v i) := by
  have col (p : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :
      (pairCell (sensor 0) (neighbor i) (b i)).col (model v i) 1 p = d i := by
    simp [Cell.col, pairCell, derivative, model, slope]
  refine ⟨?_, fun p _ _ ↦ (col p).ge, fun p _ _ ↦ (col p).le⟩
  intro p hp
  have h₁ : |p.2.2.1| ≤ 1 / 8 := hp.2.2.2 (.inl ())
  have h₂ : |p.2.2.2| ≤ 1 / 8 := hp.2.2.2 (.inr ())
  have hb : 0 ≤ b i (p.1 + p.2.1) := hp.2.2.1
  simp only [Cell.base, Cell.drift, Cell.noise, Cell.comparison, pairCell, derivative, id_eq]
  cases i <;> norm_num [j, slope, model, d] <;> linarith [abs_le.mp h₁, abs_le.mp h₂]

theorem row_iff (i : Bool) (u v : ℝ) : u ∈ rows v i ↔ v + 1 / 4 ≤ d i * u := by
  simp only [rows, scalarInputs, pairInputs, mem_ofPred_eq, Robust.robustRow, Fintype.sum_unique,
    Robust.signedTerm, R, ite_self, j]
  constructor <;> intro h <;> linarith

theorem common_iff (u v : ℝ) :
    u ∈ jointInputs (Icc (-1) 1) (rows v) ↔
      u ∈ Icc (-1) 1 ∧ v + 1 / 4 ≤ u ∧ u ≤ -(v + 1 / 4) := by
  rw [mem_jointInputs, Bool.forall_bool, row_iff, row_iff]
  simp only [d, one_mul, neg_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro <;> linarith

theorem speed_threshold (v : ℝ) :
    IsJointlyFeasible (Icc (-1) 1) (rows v) ↔ v ≤ -(1 / 4) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨_, hl, hh⟩ := (common_iff u _).mp hu
    linarith
  · intro hv
    exact ⟨0, (common_iff 0 _).mpr ⟨by norm_num, by linarith, by linarith⟩⟩

theorem approach :
    IsIndividuallyFeasible (Icc (-1) 1) (rows (1 / 2)) ∧
    ¬ IsJointlyFeasible (Icc (-1) 1) (rows (1 / 2)) := by
  constructor
  · rintro (_ | _)
    · exact ⟨3 / 4, by norm_num, by norm_num [row_iff, d]⟩
    · exact ⟨-(3 / 4), by norm_num, by norm_num [row_iff, d]⟩
  · rintro ⟨u, hu⟩
    obtain ⟨_, hl, hh⟩ := (common_iff u _).mp hu
    linarith

theorem retreat : jointInputs (Icc (-1) 1) (rows (-(1 / 2))) = Icc (-(1 / 4)) (1 / 4) := by
  ext u
  rw [common_iff, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨_, hl, hh⟩
    constructor <;> linarith
  · rintro ⟨hl, hh⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- A single choice with zero velocity certifies both physical rows
at every joint search point, independently of velocity-error signs. -/
theorem retreat_rows {p : (ℝ × ℝ × ℝ) × (Bool → ℝ × ℝ × ℝ)}
    (hp : p ∈ jointPoints (sensor 0) neighbor b) (i : Bool) :
    0 ≤ modelCBFValue (model (-(1 / 2)) i) (b i) id
      (p.1.1, (p.2 i).1) (p.1.2.1, (p.2 i).2.1) (p.1.2.2, (p.2 i).2.2) 0 := by
  have hu : (0 : ℝ) ∈ jointInputs (Icc (-1) 1) (rows (-(1 / 2))) := by
    rw [retreat]
    norm_num
  have hv : (fun _ : Unit ↦ (0 : ℝ)) ∈ jointInputs {u | u () ∈ Icc (-1) 1}
      (fun k ↦ pairInputs (j (-(1 / 2)) k) (R k)) :=
    mem_jointInputs.mpr ⟨(mem_jointInputs.mp hu).1, (mem_jointInputs.mp hu).2⟩
  simpa [command] using Bound.joint_value (bounds (-(1 / 2))) hp hv i

/-- A zero lower endpoint cannot compensate for a negative base term,
even with a positive upper endpoint and an arbitrarily large input box. -/
example (a z : ℝ) :
    ¬ IsJointlyFeasible (Icc a z)
      (fun _ : Unit ↦ scalarInputs (-1) ⟨0, 0, 0, fun _ ↦ 0, fun _ ↦ 1⟩) := by
  intro h
  have hc := (scalar_rows_feasible_iff (fun _ ↦ by norm_num)).mp h
  have hz : (0 : ℝ) ≤ -1 := hc.1 () (Or.inl rfl)
  norm_num at hz

/-- The two cut families both bind when the coefficient interval crosses zero. -/
example : jointInputs (Icc (-2) 2)
    (fun _ : Unit ↦ scalarInputs 1 ⟨0, 0, 0, fun _ ↦ -1, fun _ ↦ 1⟩) = Icc (-1) 1 := by
  ext u
  rw [mem_jointInputs, mem_Icc, mem_Icc]
  simp only [scalarInputs, pairInputs, mem_ofPred_eq, Robust.robustRow, Fintype.sum_unique,
    Robust.signedTerm, forall_const]
  split <;> constructor
  all_goals intro h; repeat' apply And.intro
  all_goals linarith

example (a z : ℝ) :
    IsJointlyFeasible (Icc a z) (fun _ : Empty ↦ scalarInputs 0 (R false)) ↔ a ≤ z := by
  rw [scalar_rows_feasible_iff (fun _ ↦ le_rfl)]
  simp [lowerCuts, upperCuts, ZeroCuts]

/-- Independent pair searches can pick incompatible ego triples. -/
def side (i : Bool) (z : ℝ × ℝ) : ℝ := d i * z.1 - 1

theorem incompatible_ego :
    (∀ i, (pairPoints (sensor 0) (neighbor i) (side i)).Nonempty) ∧
      ¬ (jointPoints (sensor 0) neighbor side).Nonempty := by
  constructor
  · intro i
    refine ⟨((d i, 0, 0), -d i, 0, 0), ?_, sensor_center _, ?_⟩
    · refine ⟨mem_modelBox_iff.mpr ⟨mem_univ _, ?_⟩, ?_, ?_⟩ <;>
        cases i <;> norm_num [sensor, d]
    · cases i <;> norm_num [side, d]
  · rw [jointPoints_nonempty_iff]
    rintro ⟨p, _, h⟩
    obtain ⟨_, _, _, hp⟩ := h false
    obtain ⟨_, _, _, hn⟩ := h true
    norm_num [side, d] at hp hn
    linarith

end

end Tests.PairControl
