module

import all Tests.Counterexamples.CandidateEscapeModel
import ILeanSafeAutonomyCBF.Feasibility.Candidate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 70: an actual auxiliary trajectory for every nonnegative time

The input is one until the first coordinate reaches 1/4, then ramps down to
zero. At every time either 1 − u or the positive part of x − 1/4 vanishes.
Both the auxiliary and the candidate rows hold, including the two switches.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.CandidateEscape

noncomputable section

def drive (t : ℝ) := max 0 (min 1 (4 - 4 * t))

def path (t : ℝ) : State :=
  (1 - t + 2 * (max (t - 3 / 4) 0) ^ 2 - 2 * (max (t - 1) 0) ^ 2, 1)

theorem drive_lip : LocallyLipschitz drive :=
  ((((LipschitzWith.const (4 : ℝ)).sub (lipschitzWith_smul (β := ℝ) (4 : ℝ))).const_min
    1).const_max 0).locallyLipschitz

theorem start : path 0 = (1, 1) := by norm_num [path]

private theorem cruise (t : ℝ) (ht : t ≤ 3 / 4) : drive t = 1 ∧ path t = (1 - t, 1) := by
  rw [drive, min_eq_left (by linarith : 1 ≤ 4 - 4 * t), max_eq_right zero_le_one,
    path, max_eq_right (sub_nonpos.mpr ht), max_eq_right (by linarith : t - 1 ≤ 0)]
  norm_num

theorem early (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : drive t = 1 ∧ path t = (1 - t, 1) :=
  cruise t (by linarith [ht.2])

private theorem ramp (t : ℝ) (hl : 3 / 4 ≤ t) (hr : t ≤ 1) :
    path t = (1 / 8 + 2 * (1 - t) ^ 2, 1) := by
  rw [path, max_eq_left (sub_nonneg.mpr hl), max_eq_right (sub_nonpos.mpr hr)]
  congr 1
  ring

theorem late (t : ℝ) (ht : 1 ≤ t) : path t = (1 / 8, 1) := by
  rw [path, max_eq_left (by linarith : 0 ≤ t - 3 / 4), max_eq_left (sub_nonneg.mpr ht)]
  congr 1
  ring

theorem level (t : ℝ) (_ht : 0 ≤ t) : 1 / 8 ≤ (path t).1 := by
  rcases le_total t (3 / 4) with h | h
  · rw [(cruise t h).2]
    change 1 / 8 ≤ 1 - t
    linarith
  rcases le_total t 1 with h' | h'
  · rw [ramp t h h']
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (sq_nonneg _))
  rw [late t h']

private theorem cutoff (t : ℝ) (h : 3 / 4 ≤ t) : (path t).1 ≤ 1 / 4 := by
  rcases le_total t 1 with h' | h'
  · rw [ramp t h h']
    change 1 / 8 + 2 * (1 - t) ^ 2 ≤ 1 / 4
    nlinarith
  rw [late t h']
  norm_num

/-- The squared positive part has matching derivatives at the switch. -/
private theorem shifted (a t : ℝ) :
    HasDerivAt (fun s ↦ 2 * (max (s - a) 0) ^ 2) (4 * max (t - a) 0) t := by
  have left (h : t ≤ a) :
      HasDerivWithinAt (fun s ↦ 2 * (max (s - a) 0) ^ 2) (4 * max (t - a) 0) (Iic a) t := by
    rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ h
    intro s hs
    rw [max_eq_right (sub_nonpos.mpr hs)]
    norm_num
  have right (h : a ≤ t) :
      HasDerivWithinAt (fun s ↦ 2 * (max (s - a) 0) ^ 2) (4 * max (t - a) 0) (Ici a) t := by
    have hd : HasDerivAt (fun s ↦ 2 * (s - a) ^ 2) (4 * max (t - a) 0) t := by
      convert! ((((hasDerivAt_id' t).sub_const a).pow 2).const_mul 2) using 1
      rw [max_eq_left (sub_nonneg.mpr h)]
      ring
    refine hd.hasDerivWithinAt.congr_of_mem ?_ h
    exact fun s hs ↦ by rw [max_eq_left (sub_nonneg.mpr hs)]
  rcases lt_trichotomy t a with h | h | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · have hd := (left h.le).union (right h.ge)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hd
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

private theorem velocity (t : ℝ) :
    HasDerivAt (fun s ↦ (path s).1) (-drive t) t := by
  convert! (((hasDerivAt_id' t).const_sub 1).add (shifted (3 / 4) t)).sub (shifted 1 t)
    using 1
  rcases le_total t (3 / 4) with h | h
  · rw [(cruise t h).1, max_eq_right (sub_nonpos.mpr h), max_eq_right (by linarith : t - 1 ≤ 0)]
    ring
  rw [drive, max_eq_left (sub_nonneg.mpr h), min_eq_right (by linarith : 4 - 4 * t ≤ 1)]
  rcases le_total t 1 with h' | h'
  · rw [max_eq_right (sub_nonpos.mpr h'), max_eq_right (by linarith : 0 ≤ 4 - 4 * t)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h'), max_eq_left (by linarith : 4 - 4 * t ≤ 0)]
  ring

theorem solution : IsSolution (S.closedLoop fun p ↦ drive p.1) path := by
  intro t _
  have he : S.closedLoop (fun p ↦ drive p.1) (t, path t) = (-drive t, 0) := by
    rw [closedLoop, field_eq]
    rcases le_total t (3 / 4) with h | h
    · simp [(cruise t h).1]
    rw [max_eq_right (sub_nonpos.mpr (cutoff t h)), mul_zero, zero_mul, zero_mul]
  rw [he]
  exact ((velocity t).prodMk (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt

theorem control (t : ℝ) (ht : 0 ≤ t) :
    drive t ∈ S.safeInputs (S.feasibilityBarrier b id (-1)) αf (path t) ∩
      S.safeInputs ψ id (path t) := by
  have hu : drive t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hv : drive t ∈ S.inputs :=
    ⟨neg_one_lt_zero.le.trans (le_max_left _ _), hu⟩
  refine ⟨⟨hv, ?_⟩, hv, ?_⟩
  · rw [auxRow]
    linarith [level t ht]
  rw [candidateRow]
  linarith [level t ht]

end

end Counterexamples.CandidateEscape
