module

public import Examples.PACBFHoldData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exact optimizer of the frozen ACC problem with a holding margin

The objective gap splits into nonnegative terms. Vanishing of all five
terms determines the force, derivative, last gain and both slacks.
-/

open Set SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model desired rate)
open Examples.PACBFACC

namespace Examples.PACBFHold

@[expose] public noncomputable section

def accel (u : ℝ) := (u - 2001 / 10) / 1650
def lowerSlack (u : ℝ) := 160 - 8 * accel u
def excess (m : ℝ) (z : Cmd) :=
  90 * z.1.2 - (accel z.1.1 + 1261 / 1000 - 89 / 100 * z.2.1 + m)

theorem main_row (m : ℝ) (z : Cmd) :
    (tightened m).offset z.1 + z.2.1 * (tightened m).slope = excess m z := by
  norm_num [tightened, Q, point, RobustGap.program, RobustGap.row, RobustGap.level,
    gap, rel, PACBFForce.start, table, Model.acceleration, Model.resistance, Real.sign_of_pos,
    excess, accel]
  ring

theorem best_margin (m : ℝ) :
    Q.offset (best m).1 + (best m).2.1 * Q.slope = m := by
  rw [← tightened_zero, main_row]
  change 90 * nu m - (aStar + 1261 / 1000 - 89 / 100 * rStar + 0) = m
  unfold nu
  ring

theorem tracking (w : ℝ × ℝ) :
    Q.soft w 0 = 0 ∧ Q.soft w 1 = lowerSlack w.1 := by
  norm_num [Q, point, RobustGap.program, soft, Model.soft, table, desired, rate, PACBFForce.start,
    Model.acceleration, Model.resistance, Real.sign_of_pos, lowerSlack, accel]
  ring

theorem best_feasible {m : ℝ} (hm : 0 ≤ m) : (tightened m).Feasible (best m) := by
  refine ⟨?_, le_trans zero_le_one rStar_bounds.1, ?_, ?_⟩
  · change uStar ∈ Icc (noisyRoad.lower 0) (noisyRoad.upper 0) ∧ 0 ≤ nu m + 1 / 10
    norm_num [mem_Icc, uStar, ForceBounds.lower, ForceBounds.upper, noisyRoad,
      PACBFForce.limits, table]
    linarith [nu_nonneg hm]
  · rw [main_row]
    change 0 ≤ 90 * nu m - (aStar + 1261 / 1000 - 89 / 100 * rStar + m)
    unfold nu
    linarith
  · intro i
    change Q.soft (best m).1 i ≤ (best m).2.2 i
    fin_cases i
    · exact (tracking _).1.le
    · exact (tracking _).2.le

theorem original_feasible {m : ℝ} (hm : 0 ≤ m) : Q.Feasible (best m) :=
  ⟨(best_feasible hm).1, (best_feasible hm).2.1, (best_margin m).symm ▸ hm,
    (best_feasible hm).2.2.2⟩

theorem scale_pos : 0 < scale := by norm_num [scale, table]

/-- Magnitude of the negative derivative of the reduced cost at the upper
force endpoint, using acceleration as the variable and removing η. -/
def gain := 2560 - 128 * aStar - 2 * (uStar / 1650) - 1 / 45

theorem gain_pos : 0 < gain := by norm_num [gain, aStar, uStar]

theorem gap_identity (m : ℝ) (z : Cmd) :
    (cost η z - cost η (best m)) * scale =
      η * ((aStar - accel z.1.1) * (65 * (aStar - accel z.1.1) + gain) +
        excess m z / 45 +
        (z.2.2 1 - lowerSlack z.1.1) * (z.2.2 1 + lowerSlack z.1.1)) +
      (z.2.2 0 ^ 2 + (z.2.1 - rStar) ^ 2) / 2 := by
  unfold cost
  rw [sub_mul, div_mul_cancel₀ _ scale_pos.ne', div_mul_cancel₀ _ scale_pos.ne']
  norm_num [best, table, nu, rStar, lowerSlack, accel, excess, gain, aStar, uStar]
  ring

theorem cost_bound {m : ℝ} {z : Cmd} (hz : (tightened m).Feasible z) :
    cost η (best m) ≤ cost η z ∧ (cost η z ≤ cost η (best m) → z = best m) := by
  have hu : z.1.1 ≤ noisyRoad.upper 0 := hz.1.1.2
  have hd : 0 ≤ aStar - accel z.1.1 := by
    norm_num [ForceBounds.upper, noisyRoad, PACBFForce.limits, table] at hu
    unfold aStar uStar accel
    linarith
  have hg : 0 < 65 * (aStar - accel z.1.1) + gain :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hd) gain_pos
  have ht : lowerSlack z.1.1 ≤ z.2.2 1 := (tracking _).2.symm.le.trans (hz.2.2.2 1)
  have hp : 0 < z.2.2 1 + lowerSlack z.1.1 := by
    unfold lowerSlack at *
    norm_num [aStar, uStar] at hd
    linarith only [hd, ht]
  have he : 0 ≤ excess m z := (main_row m z) ▸ hz.2.2.1
  have h₁ := mul_nonneg hd hg.le
  have h₂ := div_nonneg he (show (0 : ℝ) ≤ 45 by norm_num)
  have h₃ := mul_nonneg (sub_nonneg.mpr ht) hp.le
  have h₄ := sq_nonneg (z.2.2 0)
  have h₅ := sq_nonneg (z.2.1 - rStar)
  have hleft := mul_nonneg η_pos.le (add_nonneg (add_nonneg h₁ h₂) h₃)
  have hright := div_nonneg (add_nonneg h₄ h₅) (show (0 : ℝ) ≤ 2 by norm_num)
  have hcost : cost η (best m) ≤ cost η z := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ scale_pos
    rw [gap_identity]
    exact add_nonneg hleft hright
  refine ⟨hcost, fun h ↦ ?_⟩
  have heq := gap_identity m z
  rw [le_antisymm h hcost, sub_self, zero_mul, eq_comm,
    add_eq_zero_iff_of_nonneg hleft hright] at heq
  have hf := (mul_eq_zero.mp heq.1).resolve_left η_pos.ne'
  rw [add_eq_zero_iff_of_nonneg (add_nonneg h₁ h₂) h₃,
      add_eq_zero_iff_of_nonneg h₁ h₂] at hf
  have hs : z.2.2 0 ^ 2 + (z.2.1 - rStar) ^ 2 = 0 := by linarith only [heq.2]
  rw [add_eq_zero_iff_of_nonneg h₄ h₅, sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hs
  have hd0 := (mul_eq_zero.mp hf.1.1).resolve_right hg.ne'
  have hforce : z.1.1 = uStar := by
    unfold aStar accel at hd0
    linarith only [hd0]
  have hnu : z.1.2 = nu m := by
    have hex := hf.1.2
    unfold excess at hex
    rw [hs.2, hforce] at hex
    unfold nu aStar
    unfold accel at hex
    linarith only [hex]
  refine Prod.ext (Prod.ext hforce hnu) (Prod.ext hs.2 ?_)
  funext i
  fin_cases i
  · exact hs.1
  · have hv := sub_eq_zero.mp ((mul_eq_zero.mp hf.2).resolve_right hp.ne')
    rw [hforce] at hv
    exact hv

theorem optimal {m : ℝ} (hm : 0 ≤ m) : (tightened m).IsOptimal (best m) :=
  ⟨best_feasible hm, fun _ hz ↦ (cost_bound hz).1⟩

theorem unique {m : ℝ} (hm : 0 ≤ m) (z : Cmd) (hz : (tightened m).IsOptimal z) :
    z = best m :=
  (cost_bound hz.1).2 (hz.2 _ (best_feasible hm))

theorem initial_optimal : Q.IsOptimal (best 0) := by
  simpa only [tightened_zero] using optimal (le_refl (0 : ℝ))

theorem initial_unique (z : Cmd) (hz : Q.IsOptimal z) : z = best 0 :=
  unique (le_refl _) z (by rwa [tightened_zero])

end

end Examples.PACBFHold
