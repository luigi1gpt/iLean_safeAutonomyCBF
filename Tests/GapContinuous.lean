module

import ILeanSafeAutonomyCBF.EventDriven.GapRegular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous range disturbance with a corner at a switch

Both speeds are one. The disturbance rises from zero to one and falls back
to zero over two seconds. The physical rate is continuous, although its
one-sided derivatives have opposite signs. At one second the model is
synchronized and the nominal rate is changed from zero to one.
-/

open Set SafeAutonomyCBF.EventDriven.Gap

namespace GapContinuous

noncomputable section

def σ (t : ℝ) := min t (2 - t)
def v (_ : ℝ) := (1 : ℝ)
def q := pathRate σ v 1

theorem left_formula {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : σ t = t :=
  min_eq_left (by linarith [ht.2])

theorem right_formula {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) : σ t = 2 - t :=
  min_eq_right (by linarith [ht.1])

theorem support (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 0 ≤ σ t ∧ σ t ≤ 1 := by
  rcases le_total t 1 with h | h
  · rw [left_formula ⟨ht.1, h⟩]
    exact ⟨ht.1, h⟩
  · rw [right_formula ⟨h, ht.2⟩]
    constructor <;> linarith [ht.2]

theorem left_path : RegularRate σ v (fun _ ↦ 1) (fun _ ↦ 0) (Icc 0 1) 1 0 := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
  exact (hasDerivAt_id' t).hasDerivWithinAt.congr (fun _ hs ↦ left_formula hs)
    (left_formula ht)

theorem right_path : RegularRate σ v (fun _ ↦ -1) (fun _ ↦ 0) (Icc 1 2) 1 0 := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
  exact ((hasDerivAt_id' t).const_sub 2).hasDerivWithinAt.congr
    (fun _ hs ↦ right_formula hs) (right_formula ht)

theorem growth :
    ContinuousOn q (Icc 0 1) ∧ ContinuousOn q (Icc 1 2) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → |q t - q s| ≤ t - s) ∧
    |q 1 - q 0| = 1 := by
  refine ⟨left_path.continuous 1, right_path.continuous 1, fun _ hs _ ht hst ↦ ?_, ?_⟩
  · simpa [q] using left_path.change 1 hs ht hst
  · norm_num [q, pathRate, σ, v]

/-- The physical rate has no ordinary derivative at the switch. -/
theorem corner : ¬ DifferentiableAt ℝ q 1 := by
  intro hd
  have hl : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have le := (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _ hl).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt (left_path.deriv 1 hl)
  have re := (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) _ hr).eq_deriv _
    hd.hasDerivAt.hasDerivWithinAt (right_path.deriv 1 hr)
  norm_num at le re
  linarith

def A (h : ℝ) : Model := ⟨1, by norm_num, fun _ ↦ 1, 1, 0, h⟩

def B (z : ℝ) : Box := ⟨1, z, 1/20, 1, 1, 1, 2, by norm_num⟩

theorem vertex (h z : ℝ) : Minimum (A h) (B z) (21/20) := by
  refine ⟨by norm_num [Box.speeds, B], fun y hy ↦ ?_⟩
  have hu : y ≤ 1 + 1/20 := hy.2
  norm_num [A]
  linarith

def Q (h z : ℝ) : Decision :=
  ⟨A h, B z, 21/20, vertex h z, -2, 2, by norm_num, 1, 1, 1, by norm_num, 1, by norm_num⟩

def obs (a h z k t : ℝ) : Reading :=
  ⟨1, z + h * (t - a), k * (t - a) ^ 2 / 2, k * (t - a), k⟩

def L : Channel → ℝ
  | .speed | .accel => 0
  | _ => 1

theorem run (a h z k : ℝ) (T : Set ℝ) : Follows (A h) 1 (obs a h z k) T := by
  constructor <;> intro t _
  · norm_num [A, Model.speedDrift, obs]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · simpa [obs, A] using!
      ((((hasDerivAt_id' t).sub_const a).const_mul h).const_add z).hasDerivWithinAt (s := T)
  · have H := (((((hasDerivAt_id' t).sub_const a).pow 2).const_mul k).div_const 2)
    convert H.hasDerivWithinAt (s := T) using 1
    · rfl
    · change k * (t - a) = _
      ring
  · simpa [obs] using!
      (((hasDerivAt_id' t).sub_const a).const_mul k).hasDerivWithinAt (s := T)

def guard (a h z k : ℝ) (hh : |h| ≤ 1) (hk : |k| = 1) :
    Guard (B z) (obs a h z k) (Icc a (a + 1)) := by
  refine (run a h z k (Icc a (a + 1))).guard (B z) (fun _ ↦ 0) L
    (fun t _ ↦ (hasDerivAt_const t k).hasDerivWithinAt) ?_ ?_ ?_
  · intro i
    cases i <;> norm_num [L]
  · intro t ht i
    have hΔ : |t - a| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    cases i <;> norm_num [L, A, Model.speedDrift, monitorSlope, obs, abs_mul, hk] <;>
      assumption
  · intro i
    cases i <;> norm_num [L, B, Box.radius, Box.signal, obs, hk]

def left := obs 0 0 20 1
def right := obs 1 1 (41/2) (-1)

theorem left_track : TracksRate (A 0) left σ v (Icc 0 1) := by
  intro t ht
  rw [left_formula ht]
  simp [A, v, left, obs]

theorem right_track : TracksRate (A 1) right σ v (Icc 1 2) := by
  intro t ht
  rw [right_formula ht]
  simp [A, v, right, obs]
  ring

/-- The old rate monitor reaches the boundary. The synchronized reading
is different, yet physical clearance, rate and first layer agree. -/
theorem transfer :
    (left 1).r = (B 20).ν ∧ (right 1).r = 0 ∧
    (left 1).gap = (right 1).gap ∧
    (A 0).rate (left 1) = (A 1).rate (right 1) ∧
    (A 0).rate (left 1) + (left 1).gap = (A 1).rate (right 1) + (right 1).gap := by
  have hg : (left 1).gap = (right 1).gap := by norm_num [left, right, obs, Reading.gap]
  exact ⟨by norm_num [left, obs, B], by norm_num [right, obs], hg,
    left_track.link right_track (by norm_num) (by norm_num) rfl hg⟩

theorem acceleration :
    (A 0).second (left 1) 1 = 1 ∧ (A 1).second (right 1) 1 = -1 := by
  have hl : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  constructor
  · simpa [left] using left_path.second (run 0 0 20 1 _) left_track hl
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) _ hl)
  · simpa [right] using right_path.second (run 1 1 (41/2) (-1) _) right_track hr
      (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) _ hr)

/-- With unit mass, constant unit resistance and unit held force, the
speed equation has zero acceleration. The same physical rate supplies
both gap derivatives on the closed intervals. -/
theorem physical :
    (∀ t ∈ Icc (0 : ℝ) 2, HasDerivWithinAt v
      (0 + 1 / (A 0).mass * 1 - (A 0).drag (v t) / (A 0).mass) (Icc 0 2) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ (left s).gap) (q t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, HasDerivWithinAt (fun s ↦ (right s).gap) (q t) (Icc 1 2) t) := by
  refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · norm_num [A]
    exact (hasDerivAt_const t _).hasDerivWithinAt
  · rw [show q t = (A 0).rate (left t) from (left_track.rate ht).symm]
    exact (run 0 0 20 1 _).gap_deriv ht
  · rw [show q t = (A 1).rate (right t) from (right_track.rate ht).symm]
    exact (run 1 1 (41/2) (-1) _).gap_deriv ht

theorem safe :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (left t).gap ∧ 0 ≤ q t + (left t).gap) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, 0 ≤ (right t).gap ∧ 0 ≤ q t + (right t).gap) := by
  have h0 : (1 : ℝ) ∈ (Q 0 20).qp.hard := by
    norm_num [Q, Decision.qp, Decision.cap, A, B, Box.corner, Model.row,
      Model.second, Model.rate, Reading.gap]
  have h1 : (1 : ℝ) ∈ (Q 1 (41/2)).qp.hard := by
    norm_num [Q, Decision.qp, Decision.cap, A, B, Box.corner, Model.row,
      Model.second, Model.rate, Reading.gap]
  have g0 : Guard (B 20) left (Icc 0 1) := by
    simpa [left] using guard 0 0 20 1 (by norm_num) (by norm_num)
  have g1 : Guard (B (41/2)) right (Icc 1 2) := by
    simpa [right, show (1 : ℝ) + 1 = 2 by norm_num] using
      guard 1 1 (41/2) (-1) (by norm_num) (by norm_num)
  have l := Decision.safe_hold (Q := Q 0 20) g0 (run 0 0 20 1 _) h0
    (by norm_num [left, obs, Reading.gap])
    (by norm_num [Q, A, left, obs, Model.rate, Reading.gap])
  obtain ⟨hg, hp⟩ := l 1 (by norm_num)
  change 0 ≤ (A 0).rate (left 1) + (left 1).gap at hp
  rw [transfer.2.2.1] at hg
  rw [transfer.2.2.2.2] at hp
  have r := Decision.safe_hold (Q := Q 1 (41/2)) g1 (run 1 1 (41/2) (-1) _) h1 hg hp
  constructor
  · intro t ht
    exact ⟨(l t ht).1, by rw [show q t = (A 0).rate (left t) from (left_track.rate ht).symm]
                          exact (l t ht).2⟩
  · intro t ht
    exact ⟨(r t ht).1, by rw [show q t = (A 1).rate (right t) from (right_track.rate ht).symm]
                          exact (r t ht).2⟩

end

end GapContinuous
