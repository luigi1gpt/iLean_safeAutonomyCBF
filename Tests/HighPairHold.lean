module

import all Tests.PairColumn
import ILeanSafeAutonomyCBF.EventDriven.HighPair
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A two-peer physical convoy. The same zero command drives both the
ego and its peers. The true joint input coefficient is −1 despite the
ego-only coefficient +1. Certificates are renewed at each unit of time. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ModelMatching
open PairColumnTests hiding ego

namespace HighPairHoldTests

noncomputable section

def x (t : ℝ) : D := (t, 1)
def y (i : Bool) (_ : ℝ) : D := (if i then -12 else -10, 0)
def path (i : Bool) (t : ℝ) := (x t, y i t)
def τ := Schedule.periodic 0 1 zero_lt_one

abbrev Face := Unit ⊕ Unit

def axes : Face → E →L[ℝ] ℝ
  | .inl _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ D D)
  | .inr _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ D D)

def data (n : ℕ) (i : Bool) : HighData E ℝ Face Unit 2 where
  A := A 2
  b := pos 1
  α _ := id
  dir _ := 1
  c := axes
  X := {q | q.1.2 = 1 ∧ q.2.2 = 0}
  center := path i (τ.tick n)
  w _ := 1
  v _ _ := 1 / 8
  s _ := 1
  level := (P 2 1).level

def R : Envelope Unit := ⟨1 / 2, 0, 0, fun _ ↦ -1, fun _ ↦ -1⟩

theorem full (n : ℕ) (i : Bool) (p : J × E) : (data n i).col () p = -1 := by
  change (P 2 1).col () (p.1, p.2) = -1
  exact (opposite p.1 p.2).1

theorem directional (n : ℕ) (i : Bool) (z : J) :
    (data n i).grad z ((data n i).driftVec z) =
      z.1.1.2 - z.1.2.2 + ((z.2 1).1.1 - (z.2 1).2.1) := by
  change (P 2 1).grad z ((P 2 1).driftVec z) = _
  rw [gradient]
  norm_num [PairColumnTests.next, base, pos, vel, gap, state, slot, HighData.driftVec,
    P, A, drift, shift]

theorem noise (n : ℕ) (i : Bool) (p : J × E) :
    (data n i).noise p = p.2.1.1 - p.2.2.1 := by
  change (P 2 1).grad p.1 (injectLast E 2 p.2) = _
  rw [gradient]
  norm_num [PairColumnTests.next, base, pos, vel, gap, state, slot, injectLast]

theorem bound (n : ℕ) (i : Bool) : HighBound (data n i) R := by
  refine ⟨?_, fun p _ _ ↦ (full n i p).ge, fun p _ _ ↦ (full n i p).le⟩
  intro p hp
  have hv : p.1.1.1.2 = 1 ∧ p.1.1.2.2 = 0 := hp.1.1
  have h1 : -(1 / 8) ≤ (p.1.2 1).1.1 := (abs_le.mp (hp.2.2.1 1 (by decide) (.inl ()))).1
  have h2 : (p.1.2 1).2.1 ≤ 1 / 8 := (abs_le.mp (hp.2.2.1 1 (by decide) (.inr ()))).2
  have h3 : -(1 / 8) ≤ p.2.1.1 := (abs_le.mp (hp.2.2.2.2 (.inl ()))).1
  have h4 : p.2.2.1 ≤ 1 / 8 := (abs_le.mp (hp.2.2.2.2 (.inr ()))).2
  have hk : 0 ≤ (data n i).comparison p := hp.2.2.2.1 1 (by decide)
  rw [HighData.base, HighData.remainder, directional, noise, hv.1, hv.2]
  change (1 : ℝ) / 2 + 0 + 0 ≤ _
  linarith only [h1, h2, h3, h4, hk]

theorem error_zero (i : Bool) : stateError (path i) (path i) = fun _ ↦ (0 : E) :=
  funext fun _ ↦ sub_self _

theorem joint (n : ℕ) (i : Bool) : IsJointRunOn (field (A 2)) (A 2)
    (fun _ ↦ command (data n i).dir (fun _ ↦ 0)) (path i) (path i) (eventWindow τ n) := by
  have hd (t : ℝ) : HasDerivAt (path i) (field (A 2) (path i t) 0) t := by
    rw [field, map_zero, add_zero]
    exact ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1 : ℝ))).prodMk
      (hasDerivAt_const t (y i t))
  rw [show command (data n i).dir (fun _ ↦ 0) = 0 by simp [command]]
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ (hd t).hasDerivWithinAt,
    fun t _ ↦ (hd t).hasDerivWithinAt⟩

theorem positive : 0 < R.row (fun _ ↦ 0) := by
  norm_num [R, Envelope.row, Robust.robustRow, Robust.signedTerm]

def piece (n : ℕ) (i : Bool) : HighPiece Face Unit (field (A 2)) (pos 1)
    (fun t ↦ (x t, y i t)) (fun _ ↦ id) 2 (τ.tick n) (eventWindow τ n) where
  y := path i
  P := data n i
  u _ := 0
  R := R
  out := rfl
  gains := rfl
  bound := bound n i
  row := positive.le
  model _ _ := ⟨rfl, rfl⟩
  center := rfl
  run := joint n i
  smooth := by
    change ContDiffOn ℝ _ (stateError (path i) (path i)) _
    rw [error_zero]
    exact contDiffOn_const
  consistent t _ := by
    have h := PairColumnTests.consistent 2 1
      (jetAt 2 (path i) (path i) (eventWindow τ n) t)
      (command (data n i).dir (fun _ ↦ 0))
      (iteratedDerivWithin 2 (stateError (path i) (path i)) (eventWindow τ n) t)
    exact ⟨h.root, h.smooth, h.lower⟩
  strict _ _ _ := .inl positive
  sign _ _ _ h := h.le
  zero := rfl
  inside := by
    change (highObserve (m := 2) (data n i).c (path i) (path i) (eventWindow τ n)
      (τ.tick n) (data n i).w (data n i).v (data n i).s).Inside (τ.tick n)
    norm_num [HighMonitor.Inside, highObserve, error_zero, data]

theorem shared (n : ℕ) (i : Bool) : command (piece n i).P.dir (piece n i).u = 0 := by
  simp [piece, command]

def ego (n : ℕ) : HighMonitor Unit 2 :=
  ⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun t _ ↦ t - τ.tick n,
    fun _ ↦ 1, fun _ _ ↦ 1 / 8, fun _ ↦ 1⟩

def peers (_ : ℕ) (_ : Bool) : HighMonitor Unit 2 :=
  ⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ 1 / 8, fun _ ↦ 1⟩

theorem split_monitor (n : ℕ) (i : Bool) :
    (piece n i).monitor = (ego n).pair (peers n i) := by
  change highObserve (m := 2) (data n i).c (path i) (path i) (eventWindow τ n)
    (τ.tick n) (data n i).w (data n i).v (data n i).s = _
  simp only [highObserve, error_zero, map_zero, data, HighMonitor.pair, ego, peers,
    HighMonitor.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext t j
    cases j <;> rfl
  · funext k t j
    cases j <;> simp
  · funext t j
    cases j <;> simp [axes, path, x, y]
  · funext j
    cases j <;> rfl
  · funext k j
    cases j <;> rfl
  · funext j
    cases j <;> rfl

theorem still (n : ℕ) (r : ℝ) (hr : 1 / 8 ≤ r) :
    FaceDwell (fun _ ↦ 0) r (τ.tick n) (τ.tick (n + 1)) (1 / 8) 1 :=
  ⟨by simpa using hr, fun _ ht ↦ by simpa using sub_nonneg.mpr ht.1⟩

theorem egod (n : ℕ) : (ego n).Dwell (τ.tick n) (τ.tick (n + 1)) (1 / 8) 1 := by
  refine ⟨fun _ ↦ still n 1 (by norm_num), fun _ _ _ _ ↦ still n _ le_rfl, ?_⟩
  intro j
  refine ⟨by norm_num [ego], ?_⟩
  intro t ht
  simp [ego, abs_of_nonneg (sub_nonneg.mpr ht.1)]

theorem peerd (n : ℕ) (i : Bool) :
    (peers n i).Dwell (τ.tick n) (τ.tick (n + 1)) (1 / 8) 1 :=
  ⟨fun _ ↦ still n 1 (by norm_num), fun _ _ _ _ ↦ still n _ le_rfl,
    fun _ ↦ still n 1 (by norm_num)⟩

theorem column (n : ℕ) (i : Bool) (t : ℝ) : (piece n i).inputColumn () t = -1 :=
  full n i _

end

end HighPairHoldTests
