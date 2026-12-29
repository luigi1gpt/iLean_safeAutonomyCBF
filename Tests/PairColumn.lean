module

import ILeanSafeAutonomyCBF.EventDriven.PairColumn
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two double integrators with accelerations u and r u. The position
output q − k y has relative degree two when 1 − k r is nonzero. Even for
a smooth consistent tower the full row can have the opposite sign. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.EventDriven

namespace PairColumnTests

noncomputable section

abbrev D := ℝ × ℝ
abbrev E := D × D
abbrev J := Jet E 2

def shift : D →L[ℝ] D :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

def drift : E →L[ℝ] E := (shift.comp (ContinuousLinearMap.fst ℝ D D)).prod
  (shift.comp (ContinuousLinearMap.snd ℝ D D))

def A (r : ℝ) : ControlAffineSystem E ℝ where
  f := drift
  g _ := (ContinuousLinearMap.inr ℝ ℝ ℝ).prod (r • ContinuousLinearMap.inr ℝ ℝ ℝ)
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := drift.lipschitzWith.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def state : J →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _

def slot (i : Fin 2) : J →L[ℝ] E :=
  (ContinuousLinearMap.proj i : (Fin 2 → E) →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ _ _)

def gap (k : ℝ) : E →L[ℝ] D :=
  ContinuousLinearMap.fst ℝ D D - k • ContinuousLinearMap.snd ℝ D D

def pos (k : ℝ) : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (gap k)
def vel (k : ℝ) : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (gap k)

def base (k : ℝ) : J →L[ℝ] ℝ := (pos k).comp (state + slot 0)

def next (k : ℝ) : J →L[ℝ] ℝ :=
  (vel k).comp state + (pos k).comp (slot 1) + base k

def P (r k : ℝ) : HighData E ℝ Unit Unit 2 where
  A := A r
  b := pos k
  α _ := id
  dir _ := 1
  c _ := pos k
  X := univ
  center := 0
  w _ := 1
  v _ _ := 1
  s _ := 1
  level i := if i = 0 then base k else next k

theorem consistent (r k : ℝ) (z : J) (u : ℝ) (d : E) : (P r k).Consistent z u d := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i _
    by_cases hi : i = 0
    · subst i; exact (base k).differentiableAt
    · simpa only [P, ite_eq_right hi] using (next k).differentiableAt (x := z)
  · intro i h
    obtain rfl : i = 0 := by omega
    change next k z = fderiv ℝ (base k) z ((P r k).velocity z u d) + base k z
    rw [(base k).hasFDerivAt.fderiv]
    norm_num [next, base, pos, vel, gap, state, slot, HighData.velocity, HighData.driftVec,
      HighData.inputVec, injectLast, P, A, drift, shift]

theorem gradient (r k : ℝ) (z : J) : (P r k).grad z = next k :=
  (next k).hasFDerivAt.fderiv

theorem gain (r k : ℝ) (z : J) :
    (P r k).A.g z.1 ((P r k).dir ()) = ((0, 1), (0, r)) := by
  norm_num [P, A]

theorem ego (r k : ℝ) (z : J) :
    (P r k).projectedCol (ContinuousLinearMap.id ℝ E) z (0, 1) 0 = 1 := by
  rw [HighData.projectedCol, gradient]
  norm_num [next, base, pos, vel, gap, state, slot]

theorem peer (r k : ℝ) (z : J) :
    (P r k).projectedCol (ContinuousLinearMap.id ℝ E) z 0 (0, r) = -(k * r) := by
  rw [HighData.projectedCol, gradient]
  norm_num [next, base, pos, vel, gap, state, slot]

theorem complete (r k : ℝ) (z : J) (d : E) : (P r k).col () (z, d) = 1 - k * r := by
  have h := (P r k).col_sub_ego (ContinuousLinearMap.id ℝ E) (i := ()) (z := z)
    (x := (0, 1)) (y := (0, r)) (gain r k z) d
  rw [ego, peer] at h
  exact (sub_eq_iff_eq_add.mp h).trans (by ring)

theorem iff_test (r k : ℝ) (z : J) (d : E) :
    (P r k).col () (z, d) = (P r k).projectedCol (ContinuousLinearMap.id ℝ E) z (0, 1) 0 ↔
      k = 0 ∨ r = 0 := by
  rw [(P r k).col_eq_ego_iff (ContinuousLinearMap.id ℝ E) (y := (0, r)) (gain r k z),
    peer, neg_eq_zero, mul_eq_zero]

theorem degree_iff (r k : ℝ) :
    (A r).HasRelativeDegreeOn (pos k) univ 2 ↔ 1 - k * r ≠ 0 := by
  have hf : (A r).lieF (pos k) = vel k := by
    funext v
    rw [lieF, (pos k).hasFDerivAt.fderiv]
    rfl
  have hg (v : E) (u : ℝ) : (A r).lieG (vel k) v u = (1 - k * r) * u := by
    rw [lieG, (vel k).hasFDerivAt.fderiv]
    norm_num [A, vel, gap]
    ring
  constructor
  · intro h hz
    apply h.leading 0 (mem_univ _)
    change (A r).lieG ((A r).lieF (pos k)) 0 = 0
    rw [hf]
    exact ContinuousLinearMap.ext fun u ↦ by simp [hg, hz]
  · intro h
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi v _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (pos k).differentiableAt
      · change DifferentiableAt ℝ ((A r).lieF (pos k)) v
        rw [hf]
        exact (vel k).differentiableAt
    · intro i hi v _
      obtain rfl : i = 0 := by omega
      change (A r).lieG (pos k) v = 0
      rw [lieG, (pos k).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext fun u ↦ by norm_num [pos, gap, A]
    · intro v _
      change (A r).lieG ((A r).lieF (pos k)) v ≠ 0
      rw [hf]
      intro he
      have h1 := hg v 1
      rw [he, mul_one] at h1
      exact h h1.symm

theorem direct_iff (r k : ℝ) (z : J) (d : E) :
    (P r k).col () (z, d) = (P r k).grad z (((0, 1), 0), 0) ↔
    (P r k).grad z ((0, (0, r)), 0) = 0 := by
  have h := (P r k).pair_col_eq_ego_iff () z d
  rw [gain] at h
  exact h

theorem independent (k : ℝ) (z : J) (d : E) :
    (P 0 k).col () (z, d) = (P 0 k).projectedCol (ContinuousLinearMap.id ℝ E) z (0, 1) 0 :=
  (P 0 k).col_eq_ego_of_peer_zero (ContinuousLinearMap.id ℝ E) (y := (0, 0)) (gain 0 k z) rfl d

theorem invisible (z : J) (d : E) :
    ((P 2 0).A.g z.1 ((P 2 0).dir ())).2 ≠ 0 ∧
    (P 2 0).col () (z, d) = (P 2 0).projectedCol (ContinuousLinearMap.id ℝ E) z (0, 1) 0 := by
  refine ⟨?_, (iff_test 2 0 z d).mpr (.inl rfl)⟩
  rw [gain]
  norm_num

theorem cancellation (z : J) (d : E) :
    (P 1 1).col () (z, d) = 0 ∧
    (P 1 1).projectedCol (ContinuousLinearMap.id ℝ E) z (0, 1) 0 = 1 := by
  rw [complete, ego]
  norm_num

theorem opposite (z : J) (d : E) :
    (P 2 1).col () (z, d) = -1 ∧
    (P 2 1).projectedCol (ContinuousLinearMap.id ℝ E) z (0, 1) 0 = 1 := by
  rw [complete, ego]
  norm_num

/-- In gap coordinates the gain is the projection of the same pair input.
The shifted position origin has no effect on this calculation. -/
def relative (r : ℝ) : HighData D ℝ Unit Unit 2 where
  A := {
    f := shift
    g := fun _ ↦ (1 - r) • ContinuousLinearMap.inr ℝ ℝ ℝ
    inputs := univ
    closed_inputs := isClosed_univ
    drift_lip := shift.lipschitzWith.locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  b := Prod.fst
  α _ := id
  dir _ := 1
  c _ := ContinuousLinearMap.fst ℝ ℝ ℝ
  X := univ
  center := 0
  w _ := 1
  v _ _ := 1
  s _ := 1
  level i z := if i = 0 then z.1.1 + (z.2 0).1
    else z.1.2 + (z.2 1).1 + (z.1.1 + (z.2 0).1)

theorem projected (r : ℝ) (w : Jet D 2) (d : D) :
    (relative r).col () (w, d) =
      (relative r).grad w ((0, 1), 0) - (relative r).grad w ((0, r), 0) := by
  apply HighData.relative_col
  norm_num [relative]

theorem same (r : ℝ) (w : Jet D 2) (d : D) (z : J) (δ : E) :
    (relative r).col () (w, d) = (P r 1).col () (z, δ) := by
  let C := ContinuousLinearMap.fst ℝ ℝ ℝ
  let V := ContinuousLinearMap.snd ℝ ℝ ℝ
  let Y := ContinuousLinearMap.fst ℝ D (Fin 2 → D)
  let B := ContinuousLinearMap.snd ℝ D (Fin 2 → D)
  let e (i : Fin 2) := (ContinuousLinearMap.proj i : (Fin 2 → D) →L[ℝ] D).comp B
  let L := V.comp Y + C.comp (e 1) + (C.comp Y + C.comp (e 0))
  have hg : (relative r).grad w = L := L.hasFDerivAt.fderiv
  rw [projected, hg, complete]
  norm_num [L, V, Y, C, e, B]

end

end PairColumnTests
