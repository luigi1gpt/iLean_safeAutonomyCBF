module

public import Examples.RACBFHoldData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The exact full-noise RACBF minimizer and two independent reserves

At the initial sample the auxiliary row gives a lower bound on ν and the
main row gives an upper bound on the sum of acceleration and ν. Both bind
at the optimizer. The gap certificate includes both free tracking slacks.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples.ACC (gap rel)
open Examples.ACCResistance (table Model desired rate)
open Examples.PACBFACC (noisyRoad scale)
open Examples.PACBFForce (start)
open Examples.RACBFOptimalRun Examples.RACBFACC

namespace Examples.RACBFHold

@[expose] public noncomputable section

/-- Require reserves b in the auxiliary row and m in the main row. -/
def tightened (b m : ℝ) :=
  { Q with
    domain := {w : ℝ × ℝ | w.1 ∈ (noisyRoad.box.atTime 0).inputs ∧
      b ≤ RACBF.Gap.aux (1 / 10) 1 1 3 0 w.2 ∧
      m ≤ RACBF.Gap.main k 1 4 (9 / 10) (gap table.l₀ start) (rel table.vp start) 3 0
        (table.acceleration start.1 w.1) w.2} }

def best (b m : ℝ) : Cmd :=
  ((uStar - 1650 * (b + m), nuStar + b), 0, fun _ ↦ 160 - 8 * (aStar - (b + m)))

@[simp] theorem tightened_zero : tightened 0 0 = Q := rfl

@[simp] theorem best_zero : best 0 0 = zStar := by simp [best, zStar]

theorem initial_accel (u : ℝ) :
    table.acceleration start.1 u = aStar + (u - uStar) / 1650 := by
  norm_num [start, Model.acceleration, Model.resistance, table, Real.sign_of_pos, aStar, uStar]
  ring

theorem main_initial (u ν : ℝ) :
    RACBF.Gap.main k 1 4 (9 / 10) (gap table.l₀ start) (rel table.vp start) 3 0
      (table.acceleration start.1 u) ν = (uStar - u) / 1650 - (ν - nuStar) := by
  rw [initial_accel]
  norm_num [RACBF.Gap.main, k, gap, rel, table, start, aStar, nuStar]
  ring

theorem aux_initial (ν : ℝ) :
    RACBF.Gap.aux (1 / 10) 1 1 3 0 ν = ν - nuStar := by
  unfold RACBF.Gap.aux nuStar
  ring

theorem tightened_feasible_iff (b m : ℝ) (z : Cmd) :
    (tightened b m).Feasible z ↔
      z.1.1 ∈ Icc (noisyRoad.lower 0) (noisyRoad.upper 0) ∧
      b ≤ z.1.2 - nuStar ∧ m ≤ (uStar - z.1.1) / 1650 - (z.1.2 - nuStar) ∧
      0 ≤ z.2.1 ∧ 160 - 8 * (aStar + (z.1.1 - uStar) / 1650) ≤ z.2.2 0 := by
  have ht : Q.offset z.1 + z.2.1 * Q.slope = z.2.1 := by
    change -tracking 3 (1 / 10) 3 0 z.1.2 + z.2.1 * 1 = z.2.1
    norm_num [tracking]
  have hs (i : Fin 1) : Q.soft z.1 i = 160 - 8 * (aStar + (z.1.1 - uStar) / 1650) := by
    change table.soft desired rate start z.1.1 = _
    rw [Model.soft, initial_accel]
    norm_num [desired, rate, start]
    ring
  simp only [Program.Feasible, tightened, Set.mem_ofPred_eq, ForceBounds.mem_iff, aux_initial,
    main_initial, ht, hs, mem_Icc, and_assoc, and_self_left, Fin.forall_fin_one]

theorem upper : uStar ≤ noisyRoad.upper 0 := by
  norm_num [ForceBounds.upper, noisyRoad, PACBFForce.limits, table, uStar]

theorem lower : noisyRoad.lower 0 ≤ uStar := by
  norm_num [ForceBounds.lower, noisyRoad, PACBFForce.limits, table, uStar]

variable {b m : ℝ}

theorem best_feasible (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hu : noisyRoad.lower 0 ≤ uStar - 1650 * (b + m)) :
    (tightened b m).Feasible (best b m) := by
  rw [tightened_feasible_iff]
  simp only [best, mem_Icc]
  exact ⟨⟨hu, by linarith [upper]⟩, by linarith, by linarith, le_rfl, by linarith⟩

theorem tightened_isFeasible_iff (hb : 0 ≤ b) (hm : 0 ≤ m) :
    (tightened b m).IsFeasible ↔ noisyRoad.lower 0 ≤ uStar - 1650 * (b + m) := by
  refine ⟨?_, fun hu ↦ ⟨_, best_feasible hb hm hu⟩⟩
  rintro ⟨z, hz⟩
  obtain ⟨hbox, hν, hmain, _⟩ := (tightened_feasible_iff _ _ _).mp hz
  linarith [hbox.1]

theorem initial_feasible : Q.Feasible zStar := by
  simpa only [tightened_zero, best_zero] using
    best_feasible (le_refl 0) (le_refl 0) (by simpa using lower)

theorem ready : Ready k noisyRoad 0 init := by
  refine ⟨?_, ?_, ?_, ?_, ?_, (feasible_iff k (5 / 1000) (495 / 1000) 3 (1 / 10) noisyRoad
    0 4 (9 / 10) init.1 init.2.1 init.2.2).mp ⟨_, initial_feasible⟩⟩ <;>
    norm_num [RACBF.Gap.level, init, start, gap, rel, k, table]

theorem scale_pos : 0 < scale := by norm_num [scale, table]

/-- D is the lost force per mass, N the excess auxiliary acceleration
and S the increment of the speed slack relative to the candidate. -/
theorem gap_identity (b m : ℝ) (z : Cmd) :
    let y := best b m
    let D := (y.1.1 - z.1.1) / 1650
    let N := z.1.2 - y.1.2
    let S := z.2.2 0 - y.2.2 0
    (Q.cost z - Q.cost y) * scale * 200 =
      D ^ 2 + 99 * N ^ 2 + 99 * z.2.1 ^ 2 + S ^ 2 +
      ((16 * y.2.2 0 - 2 * (y.1.1 / 1650) - 40) * D + (40 + 198 * y.1.2) * N +
        40 * (D - N) + 2 * y.2.2 0 * (S - 8 * D)) := by
  dsimp only
  simp only [Q, program, gained, cost]
  rw [sub_mul, div_mul_cancel₀ _ scale_pos.ne', div_mul_cancel₀ _ scale_pos.ne']
  simp only [best, table]
  ring

theorem cost_bound (hb : 0 ≤ b) (hm : 0 ≤ m) {z : Cmd}
    (hz : (tightened b m).Feasible z) :
    Q.cost (best b m) ≤ Q.cost z ∧ (Q.cost z ≤ Q.cost (best b m) → z = best b m) := by
  let y := best b m
  let D := (y.1.1 - z.1.1) / 1650
  let N := z.1.2 - y.1.2
  let S := z.2.2 0 - y.2.2 0
  obtain ⟨_, hν, hr, _, ht⟩ := (tightened_feasible_iff _ _ _).mp hz
  have hn : 0 ≤ N := by simp only [N, y, best]; linarith only [hν]
  have hr' : 0 ≤ D - N := by simp only [D, N, y, best]; linarith only [hr]
  have hd : 0 ≤ D := hn.trans (sub_nonneg.mp hr')
  have hs : 0 ≤ S - 8 * D := by simp only [S, D, y, best]; linarith only [ht]
  have c₁ : 0 ≤ 16 * y.2.2 0 - 2 * (y.1.1 / 1650) - 40 := by
    norm_num [y, best, aStar, uStar]
    linarith only [hb, hm]
  have c₂ : 0 ≤ 40 + 198 * y.1.2 := by
    norm_num [y, best, nuStar]
    linarith only [hb]
  have c₃ : 0 ≤ 2 * y.2.2 0 := by
    norm_num [y, best, aStar]
    linarith only [hb, hm]
  have hrest := add_nonneg (add_nonneg (add_nonneg (mul_nonneg c₁ hd) (mul_nonneg c₂ hn))
    (mul_nonneg (show (0 : ℝ) ≤ 40 by norm_num) hr')) (mul_nonneg c₃ hs)
  have hquad : 0 ≤ D ^ 2 + 99 * N ^ 2 + 99 * z.2.1 ^ 2 + S ^ 2 := by
    linarith only [sq_nonneg D, sq_nonneg N, sq_nonneg z.2.1, sq_nonneg S]
  have hcost : Q.cost y ≤ Q.cost z := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ scale_pos
    apply nonneg_of_mul_nonneg_left _ (show (0 : ℝ) < 200 by norm_num)
    rw [show y = best b m from rfl, gap_identity]
    exact add_nonneg hquad hrest
  refine ⟨hcost, fun h ↦ ?_⟩
  have heq := gap_identity b m z
  dsimp only at heq
  rw [le_antisymm h hcost, sub_self, zero_mul, zero_mul, eq_comm,
    add_eq_zero_iff_of_nonneg hquad hrest] at heq
  have hzero : D ^ 2 + 99 * N ^ 2 + 99 * z.2.1 ^ 2 + S ^ 2 = 0 := heq.1
  have hv : D = 0 ∧ N = 0 ∧ z.2.1 = 0 ∧ S = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;>
      linarith only [hzero, sq_nonneg D, sq_nonneg N, sq_nonneg z.2.1, sq_nonneg S]
  have hu : z.1.1 = y.1.1 := by
    have hd₀ := hv.1
    unfold D at hd₀
    linarith only [hd₀]
  refine Prod.ext (Prod.ext hu (sub_eq_zero.mp hv.2.1)) (Prod.ext hv.2.2.1 ?_)
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact sub_eq_zero.mp hv.2.2.2

theorem optimal (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hu : noisyRoad.lower 0 ≤ uStar - 1650 * (b + m)) :
    (tightened b m).IsOptimal (best b m) :=
  ⟨best_feasible hb hm hu, fun _ hz ↦ (cost_bound hb hm hz).1⟩

theorem unique (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hu : noisyRoad.lower 0 ≤ uStar - 1650 * (b + m)) (z : Cmd)
    (hz : (tightened b m).IsOptimal z) : z = best b m :=
  (cost_bound hb hm hz.1).2 (hz.2 _ (best_feasible hb hm hu))

theorem initial_optimal : Q.IsOptimal zStar := by
  simpa only [tightened_zero, best_zero] using
    optimal (le_refl 0) (le_refl 0) (by simpa using lower)

theorem initial_unique (z : Cmd) (hz : Q.IsOptimal z) : z = zStar := by
  simpa only [best_zero] using
    unique (le_refl 0) (le_refl 0) (by simpa using lower) z (by rwa [tightened_zero])

end

end Examples.RACBFHold
