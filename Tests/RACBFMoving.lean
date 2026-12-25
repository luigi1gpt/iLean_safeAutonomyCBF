module

import Examples.RACBFOptimalRun
import Examples.RACBFFullPolicy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A moving auxiliary state on the very same 300 full-noise holds

We choose the auxiliary schedule, not an optimizer or a digitization of
Fig. 6.8. Its acceleration is held, while r and q evolve continuously.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF
open Examples Examples.RACBFOptimalRun
open Examples.ACC (gap rel)
open Examples.ACCResistance (table)
open Examples.PACBFACC (tick next_tick)
open Examples.RACBFFull (Noise Covers)

namespace RACBFMoving

noncomputable section

def r (t : ℝ) := 3 - t ^ 2 * (1 / 1000)
def q (t : ℝ) := t * (-(1 / 500))
def ν : ℝ := -(1 / 500)

def lift (t : ℝ) (x : ℝ × ℝ) : State := (x, r t, q t)

def issue (t : ℝ) (x : ℝ × ℝ) (u : ℝ) := RACBFACC.command x (r t) (q t) u ν

theorem derivatives (t s : ℝ) :
    HasDerivAt (fun τ ↦ r (t + τ)) (q (t + s)) s ∧
    HasDerivAt (fun τ ↦ q (t + τ)) ν s := by
  have h : HasDerivAt (fun τ ↦ t + τ) 1 s := (hasDerivAt_id' s).const_add t
  constructor
  · convert! (((h.pow 2).mul_const (1/1000)).const_sub 3) using 1
    unfold q
    ring
  · simpa [ν, q] using h.mul_const (-(1/500))

theorem bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 30) :
    r t ∈ Icc (21/10) 3 ∧ q t ∈ Icc (-(3/50)) 0 ∧
    21/500 ≤ RACBF.Gap.aux (1/10) 1 1 (r t) (q t) ν := by
  have hr : r t ∈ Icc (21/10) 3 := by
    unfold r
    constructor <;> linarith [pow_le_pow_left₀ ht.1 ht.2 2, sq_nonneg t]
  have hq : q t ∈ Icc (-(3/50)) 0 := by unfold q; constructor <;> linarith [ht.1, ht.2]
  refine ⟨hr, hq, ?_⟩
  unfold RACBF.Gap.aux ν
  linarith only [hr.1, hq.1]

theorem transfer {B : ForceBounds} {t u : ℝ} {x : ℝ × ℝ} (ht : t ∈ Icc (0 : ℝ) 30)
    (hv : x.1 ∈ Icc 3 20) (hg : RACBFFull.gapOK x)
    (hz : (RACBFFull.program B t x).Feasible (RACBFACC.command x 3 0 u 0)) :
    Ready (3/25) B t (lift t x) ∧
    (program (3/25) B t (lift t x)).Feasible (issue t x u) := by
  obtain ⟨hr, hq, ha⟩ := bounds ht
  have hmain : 0 ≤ RACBF.Gap.main (3/25) 1 4 (9/10) (gap table.l₀ x) (rel table.vp x)
      (r t) (q t) (table.acceleration x.1 u) ν := by
    have h := (RACBFACC.gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hz
    have hm := h.2.2
    unfold RACBF.Gap.main at hm ⊢
    unfold ν
    linarith only [hm, hr.2, hq.2]
  have hf : (program (3/25) B t (lift t x)).Feasible (issue t x u) :=
    (RACBFACC.gained_command_iff _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hz.1.1, le_trans (by norm_num) ha, hmain⟩
  refine ⟨⟨⟨by change 0 < x.1; linarith [hv.1], by change x.1 ≤ 30; linarith [hv.2]⟩,
    hr.2.trans hg.1, ?_, le_trans (by norm_num) hr.1, ?_, ?_⟩, hf⟩
  · have h := hg.2
    simp only [lift, RACBF.Gap.level] at h ⊢
    linarith only [h, hr.2, hq.2]
  · simp only [lift]
    linarith only [hq.1, hr.1]
  · exact (RACBFACC.feasible_iff (3/25) (5/1000) (495/1000) 3 (1/10)
      B t 4 (9/10) x (r t) (q t)).mp ⟨_, hf⟩

/-- The commands and both auxiliary states are linked from one hold to the
next, and the final point again admits an optimizer. -/
theorem paths (B : ForceBounds) (hc : Covers B) (ω : ℕ → Noise) :
    ∃ (y : ℕ → State) (f : ℕ → ℝ → State), y 0 = (PACBFForce.start, 3, 0) ∧
      (∀ i < 300, let z := issue (tick i) (y i).1 (RACBFFull.force (y i).1.1)
        (program (3/25) B (tick i) (y i)).Feasible z ∧ Flow (y i) z (ω i) (f i) ∧
        f i (1/10) = y (i+1) ∧ ∀ s ∈ Icc (0 : ℝ) (1/10),
          3 ≤ gap table.l₀ (f i s).1 ∧ Good (3/25) B (tick i + s) z (f i s)) ∧
      (y 300).2 = (21/10, -(3/50)) ∧ ∃ z, (program (3/25) B 30 (y 300)).IsOptimal z := by
  obtain ⟨x, p, hx, hs, _⟩ := Program.RobustRun.paths _ _ _ _ _
    (RACBFFull.all_steps B hc 300) ω
  let y i := lift (tick i) (x i)
  let f i s := lift (tick i + s) (p i s)
  have step (i : ℕ) (hi : i < 300) :
      let z := issue (tick i) (y i).1 (RACBFFull.force (y i).1.1)
      (program (3/25) B (tick i) (y i)).Feasible z ∧ Flow (y i) z (ω i) (f i) ∧
      f i (1/10) = y (i+1) ∧ ∀ s ∈ Icc (0 : ℝ) (1/10),
        3 ≤ gap table.l₀ (f i s).1 ∧ Good (3/25) B (tick i + s) z (f i s) := by
    have h := hs i hi
    rw [Nat.zero_add] at h
    obtain ⟨_, hf, h₀, hend, hg⟩ := h
    let z := issue (tick i) (y i).1 (RACBFFull.force (y i).1.1)
    have flow : Flow (y i) z (ω i) (f i) := by
      refine ⟨by simp [f, y, h₀], hf.1, fun s _ ↦ ?_⟩
      exact ⟨(derivatives _ _).1.hasDerivWithinAt, (derivatives _ _).2.hasDerivWithinAt⟩
    have safe (s : ℝ) (ht : s ∈ Icc (0 : ℝ) (1/10)) :
        Ready (3/25) B (tick i + s) (f i s) ∧
        (program (3/25) B (tick i + s) (f i s)).Feasible
          (issue (tick i + s) (p i s) z.1.1) := by
      have hn : (i : ℝ) ≤ 299 := by exact_mod_cast (show i ≤ 299 by omega)
      have hw : tick i + s ∈ Icc (0 : ℝ) 30 := by
        unfold tick
        constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) i]
      exact transfer hw (hg s ht).1 (hg s ht).2.1 (hg s ht).2.2.2.1
    have hi₀ := safe 0 (left_mem_Icc.mpr (by norm_num))
    rw [add_zero, flow.1, h₀] at hi₀
    have guard := guarded (by norm_num) hi₀.1 flow
      (fun s ht ↦ ⟨(safe s ht).1.1, (safe s ht).2.1⟩)
    exact ⟨hi₀.2, flow, by simp only [f, y, next_tick, hend],
      fun s ht ↦ ⟨(hg s ht).2.1.1, guard s ht⟩⟩
  refine ⟨y, f, by norm_num [y, lift, tick, r, q, hx], step,
    by norm_num [y, tick, lift, r, q], ?_⟩
  have hr := ((step 299 (by decide)).2.2.2 (1/10) (right_mem_Icc.mpr (by norm_num))).2.1
  rw [(step 299 (by decide)).2.2.1, show tick 299 + 1/10 = 30 by norm_num [tick]] at hr
  exact optimum hr

end
end RACBFMoving
