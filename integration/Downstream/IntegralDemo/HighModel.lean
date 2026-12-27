module

public import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum

/-! # Double integrator with a two-level safety certificate -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace IntegralDemo.HighHold

@[expose] public noncomputable section

abbrev E := ℝ × ℝ
abbrev J := Jet E 2

def S : ControlAffineSystem E ℝ where
  f z := (z.2, 0)
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.prod_snd.prodMk (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def base (z : J) : ℝ := z.1.1 + (z.2 0).1
def upper (z : J) : ℝ := z.1.2 + (z.2 1).1 + base z

def P : HighData E ℝ Bool Unit 2 where
  A := S
  b := Prod.fst
  α _ := id
  dir _ := 1
  c := coord
  X := univ
  center := 0
  w _ := 1
  v _ _ := 1 / 4
  s _ := 1 / 2
  level i := if i = 0 then base else upper

def R : Envelope Unit := ⟨0, 0, -(1 / 4), fun _ ↦ 1, fun _ ↦ 1⟩

def modelState : J →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _

def errorSlot (i : Fin 2) : J →L[ℝ] E :=
  (ContinuousLinearMap.proj i : (Fin 2 → E) →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ _ _)

def baseMap : J →L[ℝ] ℝ := (coord false).comp modelState + (coord false).comp (errorSlot 0)

def upperMap : J →L[ℝ] ℝ :=
  (coord true).comp modelState + (coord false).comp (errorSlot 1) + baseMap

theorem grad (z h : J) : P.grad z h = upper h := by
  change fderiv ℝ (⇑upperMap) z h = upper h
  rw [upperMap.hasFDerivAt.fderiv]
  rfl

theorem highest (z : J) : P.highest z = ContinuousLinearMap.fst ℝ ℝ ℝ := by
  refine ContinuousLinearMap.ext fun h ↦ ?_
  rw [HighData.highest, ContinuousLinearMap.comp_apply, grad]
  norm_num [upper, base, injectLast]

end

end IntegralDemo.HighHold
