module

import ILeanSafeAutonomyCBF.Recovery.FiniteTime
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Critical equality, strict deadlines, and restart tests for (8.39)–(8.40). -/

open Set SafeAutonomyCBF.Recovery

namespace RecoveryPhase

noncomputable section

def y : ℕ → ℝ → ℝ
  | 0 => fun t ↦ t - 1
  | 1 => fun _ ↦ 1
  | _ => fun _ ↦ 0

def ψ : ℕ → ℝ → ℝ
  | 0 => y 0
  | _ => fun _ ↦ 0

def slope : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | _ => fun _ ↦ 0

theorem degree {t : ℝ} (ht : t ≤ 1) : positiveDegree 2 y t = 1 := by
  apply (positiveDegree_eq_iff (by decide : 1 < 2)).mpr
  refine ⟨one_pos, fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := by omega
  exact sub_nonpos.mpr ht

theorem bounds (t : ℝ) :
    positiveDegree 2 y t ≤ 2 ∧ positiveDegree 2 y t ≤ 1 ∧
    (positiveDegree 2 y t < 1 ↔ ∃ i < 1, 0 < y i t) :=
  ⟨positiveDegree_le _ _ _, positiveDegree_le_of_pos (by decide) one_pos,
    positiveDegree_lt_iff (by decide)⟩

theorem equality :
    y 0 1 ≤ 0 ∧ positiveDegree 2 y 1 ≠ 0 ∧
      ¬ 0 < liveLayer 2 y 1 1 1 id (y 0 1) (y 1 1) := by
  refine ⟨nonpos_before (m := 2) (by rw [degree le_rfl]; decide), ?_, ?_⟩
  · rw [ne_eq, positiveDegree_zero_iff (by decide : 0 < 2)]
    norm_num [y]
  · rw [live_critical_iff (degree le_rfl)]
    norm_num [y]

theorem jet (a d : ℝ) : JetOn 2 y a d := by
  intro i hi t _
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt
  · exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt

def phase (a d : ℝ) : Phase 2 1 y a d 1 where
  pos := by decide
  le := by decide
  rate := one_pos
  jet := jet a d
  ψ := ψ
  slope := slope
  gain _ := id
  base _ _ := rfl
  deriv i hi t _ := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  row i hi _ _ := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      norm_num [ψ, slope, activeLayer]
  init i hlo hhi := by
    obtain rfl : i = 1 := by omega
    exact le_rfl
  sign _ _ _ _ _ hn := hn.le
  top _ _ := le_rfl

theorem live : LiveRecursion 2 1 y ψ slope (fun _ ↦ id) 0 1 := by
  refine ⟨(phase 0 1).base, (phase 0 1).deriv, fun i hi t ht ↦ ?_⟩
  rw [degree ht.2]
  exact (phase 0 1).row i hi t ht

theorem frozen : RecursionOn 2 (fun _ ↦ 1) 1 y ψ slope (fun _ ↦ id) 0 1 :=
  live.freeze fun _ ht ↦ degree ht.2

theorem rows {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ψ 0 t = y 0 t ∧ ψ 1 t = y 1 t - 1 ∧ (0 ≤ ψ 1 0 ↔ 1 ≤ y 1 0) ∧ 0 ≤ ψ 1 t :=
  ⟨frozen.jet_eq_of_lt (jet 0 1) zero_lt_one (by decide) (by decide) _ ht,
    frozen.critical (jet 0 1) zero_lt_one (by decide) (by decide) ht,
    frozen.restart_iff (jet 0 1) zero_lt_one (by decide) (by decide),
    frozen.tail_nonneg (phase 0 1).init (phase 0 1).sign (phase 0 1).top
      le_rfl (by decide) ht⟩

theorem certificate :
    RecursionOn 2 (fun _ ↦ 1) 1 y ψ slope (fun _ ↦ id) 0 2 ∧
      Evolves (y 0) (y 1) 0 2 ∧ 0 ≤ ψ 1 2 ∧ 1 ≤ y 1 2 ∧
      1 * (2 - 0) ≤ y 0 2 - y 0 0 ∧ 1 ≤ y 0 2 ∧ positiveDegree 2 y 2 < 1 := by
  have h : (0 : ℝ) < 2 := by norm_num
  have ht := right_mem_Icc.mpr h.le
  let p := phase 0 2
  exact ⟨p.recursion, p.previous, p.preserves le_rfl (by decide) ht,
    p.net h _ ht, p.estimate h ht, p.target h (by norm_num [y]),
    p.drop h (by norm_num [y])⟩

theorem progress :
    (0 : ℝ) < 2 ∧ 1 ≤ y 0 2 ∧ positiveDegree 2 y 2 < 1 :=
  (phase 0 2).reach (degree zero_le_one) one_pos (by norm_num [y])

theorem schedule : Steps 2 y 0 2 1 2 := by
  have h := Steps.cons (phase 0 2) (degree zero_le_one) one_pos
    (by norm_num [y]) (.nil _)
  norm_num [y] at h
  exact h

theorem after_switch :
    let z : ℕ → ℝ → ℝ := fun i t ↦ t - 1 + i
    ∀ i < 2, ∀ t ∈ Icc (2 : ℝ) 5, 0 ≤ z i t := by
  intro z
  refine schedule.safe_after (gain := fun _ ↦ id) (by decide) (degree zero_le_one).le
    (by norm_num [z, y]) ?_ ?_ (fun _ _ _ _ hn ↦ hn.le) ?_
  · intro i _ t _
    have he : z (i + 1) t - id (z i t) = 1 := by simp [z]
    rw [he]
    exact (((hasDerivAt_id' t).sub_const 1).add_const (i : ℝ)).hasDerivWithinAt
  · intro i _ _
    dsimp [z]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · intro t ht
    simp [z]
    linarith [ht.1]

/-- A restart may skip a degree. Both position and velocity start nonpositive. -/
def fast : ℕ → ℝ → ℝ
  | 0 => fun t ↦ t ^ 2 / 2 - 1
  | 1 => id
  | _ => fun _ ↦ 1

theorem skip :
    positiveDegree 2 fast 0 = 2 ∧ positiveDegree 2 fast 2 = 0 ∧ Steps 2 fast 0 2 1 2 := by
  have hstart : positiveDegree 2 fast 0 = 2 := by
    apply positiveDegree_eq_top_iff.mpr
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> norm_num [fast]
  have hj : JetOn 2 fast 0 2 := by
    intro i hi t _
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h := ((((hasDerivAt_id' t).pow 2).div_const 2).sub_const 1)
      change HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / 2 - 1) t _ _
      refine h.hasDerivWithinAt.congr_deriv ?_
      norm_num
    · exact (hasDerivAt_id t).hasDerivWithinAt
  let p := Phase.highest (by decide : 0 < 2) one_pos hj (fun _ _ ↦ le_rfl)
  refine ⟨hstart, (positiveDegree_zero_iff (by decide)).mpr (by norm_num [fast]), ?_⟩
  have h := Steps.cons p hstart (by norm_num : (0 : ℝ) < 2)
    (by norm_num [fast]) (.nil _)
  norm_num [fast] at h
  exact h

theorem changed_top (z : ℕ → ℝ → ℝ) (low : ∀ i < 2, z i 1 = y i 1) :
    positiveDegree 2 z 1 = 1 := (positiveDegree_congr low).trans (degree le_rfl)

end

end RecoveryPhase
