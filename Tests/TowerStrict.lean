module

import all Tests.FlatPlant
import ILeanSafeAutonomyCBF.EventDriven.TowerSafety
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.NormNum

/-! # Two limits of the tower test

At order one there is just the reconstructed output. For the strict-row
alternative we test a constant positive output along the plant of 163.
This second check exercises the high-order chain interface only, without
assigning any relative degree to a constant output.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven FlatPlant

namespace TowerStrict

noncomputable section

def firstData : HighData State ℝ (Fin 3) Unit 1 where
  A := model
  b := p
  α _ := id
  dir _ := 1
  c := coord
  X := X
  center := 0
  w _ := 1
  v _ _ := 1
  s _ := 1 / 4
  level _ z := p (z.1 + z.2 0)

theorem first_order (z : Jet State 1) : firstData.highest z = p := by
  have hs : ∀ i < 1, DifferentiableAt ℝ (firstData.level i) z := by
    intro i _
    have slot : DifferentiableAt ℝ (fun w : Jet State 1 ↦ w.2 0) z :=
      (ContinuousLinearMap.proj (0 : Fin 1) : (Fin 1 → State) →L[ℝ] State).differentiableAt.comp z
        differentiableAt_snd
    exact p.differentiableAt.comp z (differentiableAt_fst.add slot)
  rw [firstData.highest_eq_of_tower (by decide) (by
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl) hs]
  exact p.hasFDerivAt.fderiv

def K : HighData State ℝ (Fin 3) Unit 2 :=
  { P with b := fun _ ↦ 1, level := fun _ _ ↦ 1 }

def R : Envelope Unit := ⟨1, 0, 0, 0, 0⟩

theorem flat (i : ℕ) (z : Jet State 2) : fderiv ℝ (K.level i) z = 0 :=
  (hasFDerivAt_const (1 : ℝ) z).fderiv

theorem levels (i : ℕ) (_ : i < 2) : K.level i = K.tower i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [HighData.tower, ← ih (by omega), flat, zero_apply, zero_add]
    rfl

theorem consistent (z : Jet State 2) (u : ℝ) (d : State) : K.Consistent z u d := by
  refine ⟨rfl, fun _ _ ↦ differentiableAt_const _, fun i _ ↦ ?_⟩
  rw [flat, zero_apply, zero_add]
  rfl

theorem degenerate (z : Jet State 2) : K.highest z = 0 := by
  rw [HighData.highest_eq_of_tower (by decide) levels (consistent z 0 0).smooth]
  exact (hasFDerivAt_const (1 : ℝ) _).fderiv

theorem bounds : HighBound K R := by
  constructor
  · intro q _
    rw [HighData.base, HighData.remainder, HighData.noise, HighData.grad, flat, degenerate,
      zero_apply, zero_apply, add_sub_cancel, add_zero]
    norm_num [HighData.comparison, K, R, P]
  · intro q _ i
    rw [HighData.col, HighData.grad, flat, zero_apply]
    exact le_rfl
  · intro q _ i
    rw [HighData.col, HighData.grad, flat, zero_apply]
    exact le_rfl

theorem strict : 0 < R.row 0 := by
  norm_num [Envelope.row, R, Robust.robustRow, Robust.signedTerm]

theorem confirmed : ∀ t ∈ T, 0 ≤ K.b (x t) ∧ K.Safe (jetAt 2 x x T t) ∧
    0 ≤ K.terminal (jetAt 2 x x T t) (command K.dir 0)
      (iteratedDerivWithin 2 (stateError x x) T t) := by
  refine bounds.on_hold_of_tower (F := field model) (x := x) (y := x) (a := 0) (b := 1 / 4)
    (by decide) (by norm_num) strict.le domain x_initial.symm ?_ smooth levels
    (fun _ _ ↦ consistent _ _ _) (fun _ _ ↦ .inl strict)
    (fun _ _ _ h ↦ h.le) rfl (fun _ _ ↦ zero_le_one) inside within
  rw [show command K.dir 0 = 0 by simp [command]]
  exact run

end

end TowerStrict
