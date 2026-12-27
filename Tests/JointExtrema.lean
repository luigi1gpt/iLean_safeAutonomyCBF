module

import ILeanSafeAutonomyCBF.EventDriven.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict conservatism of separate extrema in Remark 7.1

For the scalar model y' = -y + u, the drift and the linear comparison
term cancel their dependence on y. The minimum of their sum plus velocity
error is strictly above the sum of the three minima, even on the same
safe search domain and with an exact, constant input coefficient.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven

namespace JointExtremaTests

noncomputable section

def A : ControlAffineSystem ℝ ℝ where
  f := fun y ↦ -y
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := LipschitzWith.id.neg.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def C : Cell ℝ Unit where
  c := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := 0
  w := fun _ ↦ 1
  v := fun _ ↦ 1
  s := fun _ ↦ 2
  b := id

def R : Envelope Unit := ⟨-2, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩

theorem face : ((2, -1, -1) : ℝ × ℝ × ℝ) ∈ C.points := by
  norm_num [Cell.points, modelBox, C]

theorem contact : ((1, -1, -1) : ℝ × ℝ × ℝ) ∈ C.points := by
  norm_num [Cell.points, modelBox, C]

theorem drift (p) : C.drift A p = -p.1 := by
  simp [Cell.drift, C, A, fderiv_id]

theorem noise (p) : C.noise p = p.2.2 := by
  simp [Cell.noise, C, fderiv_id]

theorem col (p) : C.col A 1 p = 1 := by
  simp [Cell.col, C, A, fderiv_id]

/-- All five bounds are attained. The drift uses a different witness
from the comparison term. -/
theorem separate : Exact C A id (fun _ : Unit ↦ 1) R := by
  constructor
  · refine ⟨⟨_, face, drift _⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [drift]
    have hy : p.1 ≤ 2 := by simpa [C] using (hp.1.2 ()).2
    exact neg_le_neg hy
  · refine ⟨⟨_, contact, show (1 : ℝ) + -1 = 0 by norm_num⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2.2.1
  · refine ⟨⟨_, contact, noise _⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [noise]
    exact (abs_le.mp (hp.2.2.2 ())).1
  · intro i
    refine ⟨⟨_, contact, col _⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact (col p).ge
  · intro i
    refine ⟨⟨_, contact, col _⟩, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact (col p).le

theorem cancellation (p) : C.base A id p = p.2.1 + p.2.2 := by
  rw [Cell.base, drift, noise]
  exact congrArg (· + p.2.2) (neg_add_cancel_left p.1 p.2.1)

theorem joint : IsLeast (C.base A id '' C.points) (-2) := by
  refine ⟨⟨_, contact, by rw [cancellation]; norm_num⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [cancellation]
  have he : -1 ≤ p.2.1 := (abs_le.mp (hp.2.1 ())).1
  have hd : -1 ≤ p.2.2 := (abs_le.mp (hp.2.2.2 ())).1
  linarith

/-- Separate minimization excludes the entire input interval [2,3). -/
theorem thresholds (u : ℝ) :
    (0 ≤ R.row (fun _ ↦ u) ↔ 3 ≤ u) ∧
      (0 ≤ Robust.robustRow (-2) R.lo R.hi (fun _ ↦ u) ↔ 2 ≤ u) := by
  suffices 0 ≤ -2 + -1 + u ↔ 3 ≤ u by
    simpa [Envelope.row, Robust.robustRow, Robust.signedTerm, R] using this
  constructor <;> intro h <;> linarith

/-- The combined row is exact for the whole search domain in this model. -/
theorem pointwise (u : ℝ) :
    (∀ p ∈ C.points, 0 ≤ C.base A id p + C.col A 1 p * u) ↔ 2 ≤ u := by
  constructor
  · intro h
    have hc := h _ contact
    rw [cancellation, col] at hc
    norm_num at hc
    linarith
  · intro hu p hp
    have hb : -2 ≤ C.base A id p := joint.2 (mem_image_of_mem _ hp)
    rw [col, one_mul]
    linarith

theorem excluded (u : ℝ) :
    ((∀ p ∈ C.points, 0 ≤ C.base A id p + C.col A 1 p * u) ∧ R.row (fun _ ↦ u) < 0) ↔
      u ∈ Ico 2 3 := by
  rw [pointwise, ← not_le, (thresholds u).1, not_le, mem_Ico]

example : R.row (fun _ ↦ 2) = -1 ∧
    Robust.robustRow (-2) R.lo R.hi (fun _ ↦ 2) = 0 := by
  norm_num [Envelope.row, Robust.robustRow, Robust.signedTerm, R]

end

end JointExtremaTests
