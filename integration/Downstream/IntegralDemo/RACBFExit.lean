module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Successor failure with a constant acceleration box

Both second-order chains have unit gains and reserve one. The plant is a
double integrator with no disturbance. Changing the initial gap increases
the initial projected margin from 1/100 to 1/10 in the positive example.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.RACBF.Gap

namespace IntegralDemo.RACBFExit

noncomputable section

def program (b s r q : ℝ) : PointProblem (ℝ × ℝ) where
  hard := {w | w.1 ∈ Icc (-1/2) 1 ∧ 0 ≤ aux 1 1 1 r q w.2 ∧
    0 ≤ main 1 1 0 0 b s r q w.1 w.2}
  residual w := 1 + w.1
  effort w := w.1 ^ 2 + w.2 ^ 2
  weight := 1
  weight_nonneg := zero_le_one

def initial (p : ℝ) := program (9/2 + p) (-2) 2 0
def gap (p u t : ℝ) := 9/2 + p - 2*t - u/2 * t^2
def rel (u t : ℝ) := -2 - u*t
def pos (ν t : ℝ) := 2 + ν/2 * t^2
def vel (ν t : ℝ) := ν*t
def frozen (p u ν t : ℝ) := program (gap p u t) (rel u t) (pos ν t) (vel ν t)
def margin (p u t : ℝ) := 2 * rel u t + (gap p u t - 1) + 1/2
def rate (u t : ℝ) := -2*u + rel u t

theorem dynamics (p u ν t : ℝ) :
    HasDerivAt (gap p u) (rel u t) t ∧ HasDerivAt (rel u) (-u) t ∧
    HasDerivAt (pos ν) (vel ν t) t ∧ HasDerivAt (vel ν) ν t := by
  have hi := hasDerivAt_id' t
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! (((hi.const_mul 2).const_sub (9/2 + p)).sub
      ((hi.pow 2).const_mul (u/2))) using 1
    unfold rel
    ring
  · convert! (hi.const_mul u).const_sub (-2) using 1
    simp
  · convert! (((hi.pow 2).const_mul (ν/2)).const_add 2) using 1
    unfold vel
    ring
  · convert! hi.const_mul ν using 1
    simp

theorem start (p u ν : ℝ) : frozen p u ν 0 = initial p ∧ margin p u 0 = p := by
  simp [frozen, initial, margin, rel, gap, pos, vel]
  ring

theorem point_iff (p u ν t : ℝ) :
    (frozen p u ν t).IsFeasible ↔ 0 ≤ margin p u t := by
  have h := box_iff 1 1 1 1 1 0 0 (gap p u t) (rel u t) (pos ν t) (vel ν t)
    (-1/2) 1 (acc := id) monotone_id
  rw [matched] at h
  rw [PointProblem.isFeasible_iff]
  unfold margin
  constructor
  · rintro ⟨⟨a, w⟩, ha, hw, hm⟩
    have hx := (h.mp ⟨a, ha, w, hw, hm⟩).2
    simp only [id] at hx
    linarith
  · intro hx
    obtain ⟨a, ha, w, hw, hm⟩ := h.mpr ⟨by norm_num, by simp only [id]; linarith⟩
    exact ⟨(a, w), ha, hw, hm⟩

theorem margin_deriv (p u : ℝ) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (1/10)) :
    HasDerivWithinAt (margin p u) (rate u t) (Icc (0 : ℝ) (1/10)) t := by
  obtain ⟨hb, hs, hr, hq⟩ := dynamics p u 0 t
  have ha : HasDerivWithinAt (fun _ : ℝ ↦ (-1/2 : ℝ)) 0 (Icc 0 (1/10)) t :=
    (hasDerivAt_const t _).hasDerivWithinAt
  convert! hasDerivWithinAt_margin 1 1 1 1 1 0 0 hb.hasDerivWithinAt hs.hasDerivWithinAt
    hr.hasDerivWithinAt hq.hasDerivWithinAt ha using 1
  · funext s
    rw [margin, matched]
    ring
  · unfold marginRate rate
    ring

theorem witness {p : ℝ} (hp : 0 ≤ p) :
    (initial p).Feasible (((-1/2), -1), 1/2) := by
  change ((-1/2 : ℝ) ∈ Icc (-1/2) 1 ∧ 0 ≤ aux 1 1 1 2 0 (-1) ∧
    0 ≤ main 1 1 0 0 (9/2+p) (-2) 2 0 (-1/2) (-1)) ∧ 1 + -1/2 ≤ (1/2 : ℝ)
  norm_num [aux, main]
  linarith

theorem controls {p u ν δ : ℝ} (hz : (initial p).Feasible ((u, ν), δ)) :
    u ∈ Icc (-1/2) (-1/2+p) ∧ ν ∈ Icc (-1) (-1+p) := by
  have hu : -1/2 ≤ u := hz.1.1.1
  have hν : 0 ≤ aux 1 1 1 2 0 ν := hz.1.2.1
  have hm : 0 ≤ main 1 1 0 0 (9/2+p) (-2) 2 0 u ν := hz.1.2.2
  unfold aux at hν
  unfold main at hm
  exact ⟨⟨hu, by linarith⟩, by constructor <;> linarith⟩

theorem strict_on {p u ν δ : ℝ} (hp : p ∈ Icc (0 : ℝ) (1/10))
    (hz : (initial p).Feasible ((u, ν), δ)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1/10)) :
    StrictQualified 1 1 0 (gap p u t) (rel u t) (pos ν t) (vel ν t) := by
  obtain ⟨hu, hν⟩ := controls hz
  have hu₀ : u ≤ 0 := by linarith [hu.2, hp.2]
  have hν₀ : ν ≤ 0 := by linarith [hν.2, hp.2]
  have hb : 43/10 ≤ gap p u t := by
    unfold gap
    linarith [hp.1, ht.2, mul_nonpos_of_nonpos_of_nonneg hu₀ (sq_nonneg t)]
  have hs : -2 ≤ rel u t := by
    unfold rel
    linarith [mul_nonpos_of_nonpos_of_nonneg hu₀ ht.1]
  have hr : pos ν t ∈ Icc (399/200 : ℝ) 2 := by
    unfold pos
    constructor
    · linarith [mul_le_mul_of_nonneg_right hν.1 (sq_nonneg t),
        pow_le_pow_left₀ ht.1 ht.2 2]
    · linarith [mul_nonpos_of_nonpos_of_nonneg hν₀ (sq_nonneg t)]
  have hq : vel ν t ∈ Icc (-1/10 : ℝ) 0 := by
    exact ⟨by unfold vel; linarith [mul_le_mul_of_nonneg_right hν.1 ht.1, ht.2],
      mul_nonpos_of_nonpos_of_nonneg hν₀ ht.1⟩
  unfold StrictQualified level
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hr.1, hr.2, hq.1, hq.2]

theorem failure {u ν δ : ℝ} (hz : (initial (1/100)).Feasible ((u, ν), δ)) :
    (∀ t ∈ Icc (0 : ℝ) (1/10),
      StrictQualified 1 1 0 (gap (1/100) u t) (rel u t) (pos ν t) (vel ν t)) ∧
    margin (1/100) u (1/10) ≤ -17/200 ∧ ¬ (frozen (1/100) u ν (1/10)).IsFeasible := by
  have hu := (controls hz).1.1
  have h : ∀ t ∈ Icc (0 : ℝ) (1/10), rate u t ≤ -19/20 := by
    intro t ht
    unfold rate rel
    linarith [mul_le_mul_of_nonneg_right hu ht.1, ht.2]
  have hd := margin_deriv (1/100) u
  have hi := (start (1/100) u ν).2
  refine ⟨strict_on (by norm_num) hz, ?_, step_failure (by norm_num) hd h ?_ (point_iff ..)⟩
  · linarith [margin_upper hd h (right_mem_Icc.mpr (by norm_num))]
  · linarith

theorem reserve :
    (initial (1/10)).Feasible (((-1/2), -1), 1/2) ∧
    (∀ t ∈ Icc (0 : ℝ) (1/10), 0 ≤ margin (1/10) (-1/2) t) ∧
    (frozen (1/10) (-1/2) (-1) (1/10)).IsFeasible := by
  have h : ∀ t ∈ Icc (0 : ℝ) (1/10), -1 ≤ rate (-1/2) t := by
    intro t ht
    unfold rate rel
    linarith [ht.1]
  have hd := margin_deriv (1/10) (-1/2)
  have hi := (start (1/10) (-1/2) (-1)).2
  refine ⟨witness (by norm_num), ?_, step_feasible (by norm_num) hd h ?_ (point_iff ..)⟩
  · intro t ht
    linarith [margin_lower_on hd h ht, ht.2]
  · linarith

end

end IntegralDemo.RACBFExit
