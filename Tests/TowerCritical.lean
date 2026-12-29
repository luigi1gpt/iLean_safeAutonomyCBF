module

import all Tests.Counterexamples.RelativeDegree
import ILeanSafeAutonomyCBF.EventDriven.HighestTower
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A critical output on a singleton degree domain

Reuse x' = 1 + u from the isolated-degree example, scaling the output
to x²/2. Structural degree two on {0} allows a zero output differential.
This test makes no assertion about holds leaving that domain.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.EventDriven
open RelativeDegreeCounterexample (unitGain)

namespace TowerCritical

noncomputable section

def b (x : ℝ) : ℝ := x * x / 2

theorem db (x : ℝ) : HasDerivAt b x x := by
  convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2 using 1
  · rfl
  · ring

theorem drift : unitGain.lieF b = id := by
  funext x
  simp [lieF, unitGain, (db x).deriv]

theorem input (x u : ℝ) : unitGain.lieG b x u = x * u := by
  simp [lieG, unitGain, (db x).deriv, mul_comm]

theorem leading (x : ℝ) : unitGain.lieG (unitGain.lieF b) x 1 = 1 := by
  rw [drift, lieG, fderiv_id]
  rfl

theorem degree : unitGain.HasRelativeDegreeOn b {0} 2 := by
  refine ⟨singleton_nonempty _, zero_lt_two, ?_, ?_, ?_⟩
  · intro i hi x _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (db x).differentiableAt
    · change DifferentiableAt ℝ (unitGain.lieF b) x
      rw [drift]
      exact differentiableAt_id
  · intro i hi x hx
    obtain rfl : i = 0 := by omega
    obtain rfl : x = 0 := hx
    exact ContinuousLinearMap.ext fun u ↦ (input 0 u).trans (zero_mul u)
  · intro x _ hz
    exact one_ne_zero ((leading x).symm.trans (DFunLike.congr_fun hz 1))

theorem only_zero {D : Set ℝ} (h : unitGain.HasRelativeDegreeOn b D 2) : D = {0} := by
  have sub (x : ℝ) (hx : x ∈ D) : x = 0 := by
    have he : unitGain.lieG b x 1 = 0 := DFunLike.congr_fun (h.lower 0 (by decide) x hx) 1
    simpa [input] using he
  obtain ⟨x, hx⟩ := h.nonempty
  exact Subset.antisymm (fun y hy ↦ sub y hy) (singleton_subset_iff.mpr (sub x hx ▸ hx))

abbrev J := Jet ℝ 2

def total : J →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) +
  (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _)

def root (z : J) : ℝ := b (total z)
def upper (z : J) : ℝ := total z * (1 + z.2 1) + root z

def P : HighData ℝ ℝ Unit Unit 2 where
  A := unitGain
  b := b
  α _ := id
  dir _ := 1
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := {0}
  center := 0
  w _ := 1
  v _ _ := 1
  s _ := 1
  level i := if i = 0 then root else upper

theorem levels : ∀ i < 2, P.level i = P.tower i := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · funext z
    change upper z = fderiv ℝ (b ∘ ⇑total) z (P.driftVec z) + root z
    rw [fderiv_comp _ (db _).differentiableAt total.differentiableAt, total.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul, (db _).deriv]
    rfl

theorem smooth (z : J) : ∀ i < 2, DifferentiableAt ℝ (P.level i) z := by
  have hr : DifferentiableAt ℝ root z := (db _).differentiableAt.comp z total.differentiableAt
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact hr
  · change DifferentiableAt ℝ upper z
    unfold upper
    exact (total.differentiableAt.mul (by fun_prop)).add hr

/-- The highest coefficient vanishes exactly at a critical reconstructed
state, including the zero jet where the structural leading row is one. -/
theorem coefficient (z : J) (d : ℝ) : P.highest z d = total z * d := by
  rw [P.highest_eq_of_tower (by decide) levels (smooth z)]
  change fderiv ℝ b (total z) d = _
  rw [fderiv_eq_deriv_mul, (db _).deriv]

theorem critical (z : J) : P.highest z = 0 ↔ total z = 0 := by
  constructor
  · intro h
    simpa [coefficient] using (show P.highest z 1 = 0 from DFunLike.congr_fun h 1)
  · intro h
    exact ContinuousLinearMap.ext fun d ↦ (coefficient z d).trans (by rw [h, zero_mul]; rfl)

theorem boundary :
    unitGain.HasRelativeDegreeOn b {0} 2 ∧ unitGain.lieG (unitGain.lieF b) 0 1 = 1 ∧
    fderiv ℝ b 0 = 0 ∧ P.highest 0 = 0 := by
  refine ⟨degree, leading 0, ?_, (critical 0).mpr (map_zero _)⟩
  exact ContinuousLinearMap.ext fun d ↦ by simp [(db 0).deriv]

end

end TowerCritical
