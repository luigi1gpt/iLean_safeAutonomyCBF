module

import ILeanSafeAutonomyCBF.EventDriven.Hold
import ILeanSafeAutonomyCBF.EventDriven.Seven
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A nondegenerate input row that meets a coordinate hyperplane

The first coordinate of the stationary neighbor is its longitudinal
position. Both monitors use the same paired dynamics and the exact model.
Only the box center changes when the model synchronizes.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.RestartSign

noncomputable section

abbrev E := ℝ × ℝ

def A : ControlAffineSystem (E × E) E where
  f _ := ((1, 0), 0)
  g _ := ContinuousLinearMap.inl ℝ E E
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def dir : Bool → E
  | false => (1, 0)
  | true => (0, 1)

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def axes : Bool ⊕ Bool → (E × E) →L[ℝ] ℝ :=
  Sum.elim (fun i ↦ (coord i).comp (ContinuousLinearMap.fst ℝ E E))
    (fun i ↦ (coord i).comp (ContinuousLinearMap.snd ℝ E E))

def x (t : ℝ) : E := (t - 1, 0)
def y (_ : ℝ) : E := 0
def p (t : ℝ) := (x t, y t)
def g (z : E × E) := 100 + z.1.1 ^ 2 / 2 + z.1.2 - z.2.1

theorem dynamics (z : E × E) (u : E) :
    field A z u = ((1 + u.1, u.2), 0) := by
  rcases u with ⟨u, v⟩
  simp [field, A, Prod.mk_add_mk]

theorem run : IsJointRunOn (field A) A (fun _ ↦ 0) p p univ := by
  have h (t : ℝ) : HasDerivAt p (field A (p t) 0) t := by
    simp only [field, map_zero, add_zero]
    exact (((hasDerivAt_id' t).sub_const 1).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk
      (hasDerivAt_const t (0 : E))
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ (h t).hasDerivWithinAt,
    fun t _ ↦ (h t).hasDerivWithinAt⟩

theorem reset (a : ℝ) : IsModelReset A A (p a) (p a) (p a) 0 :=
  ⟨rfl, (add_zero _).symm⟩

theorem dg (z : E × E) : HasFDerivAt g
    (z.1.1 • axes (.inl false) + axes (.inl true) - axes (.inr false)) z := by
  have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) z.1.1 z.1.1 := by
    convert ((hasDerivAt_id' z.1.1).pow 2).div_const 2 using 1
    norm_num
  have h := hq.comp_hasFDerivAt z (axes (.inl false)).hasFDerivAt
  exact (((h.const_add 100).add (axes (.inl true)).hasFDerivAt).sub
    (axes (.inr false)).hasFDerivAt)

theorem diff (z : E × E) : DifferentiableAt ℝ g z := (dg z).differentiableAt

theorem derivative (z v : E × E) :
    fderiv ℝ g z v = z.1.1 * v.1.1 + v.1.2 - v.2.1 := by
  rw [(dg z).fderiv]
  rfl

theorem degree : HasInputDegreeOn (field A) g univ 1 := by
  refine hasInputDegreeOn_field_iff.mpr (hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ diff z, ?_⟩)
  intro z _ h
  have he := DFunLike.congr_fun h (dir true)
  norm_num [lieG, derivative, A, dir] at he

def col (j : Bool) (t : ℝ) := fderiv ℝ g (p t) ((A.g (p t) (dir j)).1, 0)

theorem columns (t : ℝ) : col false t = t - 1 ∧ col true t = 1 := by
  norm_num [col, derivative, p, x, A, dir]

theorem safe (t : ℝ) : g (p t) = 100 + (t - 1) ^ 2 / 2 ∧ 0 < g (p t) ∧
    0 < fderiv ℝ g (p t) (field A (p t) 0) + g (p t) := by
  rw [derivative, dynamics]
  simp only [g, p, x, y, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero, mul_one]
  exact ⟨trivial, by nlinarith [sq_nonneg (t - 1)], by nlinarith [sq_nonneg t]⟩

def ego (a : ℝ) := observe (fun i ↦ axes (.inl i)) (field A) A p p 0 a
  (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2)

def neighbor (a : ℝ) := observe (fun i ↦ axes (.inr i)) (field A) A p p 0 a
  (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2)

def obs (a : ℝ) := observe axes (field A) A p p 0 a
  (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2)

theorem split_obs (a : ℝ) : obs a = (ego a).pair (neighbor a) := by
  unfold obs ego neighbor observe Monitor.pair
  congr 1
  all_goals first | funext t i; cases i <;> rfl | funext i; cases i <;> rfl

theorem inside {a t : ℝ} (ht : t ∈ Ico a (a + 2)) :
    (ego a).Inside t ∧ (neighbor a).Inside t := by
  refine ⟨⟨by simp [ego, observe, stateError], by simp [ego, observe, errorRate], ?_⟩,
    ⟨by simp [neighbor, observe, stateError], by simp [neighbor, observe, errorRate], ?_⟩⟩
  · rintro (_ | _)
    · change |(t - 1) - (a - 1)| < 2
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · change |(0 : ℝ) - 0| < 2
      norm_num
  · intro i
    change |coord i (0 - 0)| < 2
    norm_num

theorem first_six (a : ℝ) :
    FirstAfter (fun t ↦ (ego a).Hit t ∨ (neighbor a).Hit t) a (a + 2) := by
  refine ⟨by linarith, .inl (.inr (.inr ⟨false, ?_⟩)), ?_⟩
  · change |a + 2 - 1 - (a - 1)| = 2
    rw [show a + 2 - 1 - (a - 1) = 2 by ring]
    norm_num
  intro t ht
  obtain ⟨he, hn⟩ := inside (a := a) (t := t) ⟨ht.1.le, ht.2⟩
  exact fun h ↦ h.elim he.not_hit hn.not_hit

end

end Counterexamples.RestartSign
