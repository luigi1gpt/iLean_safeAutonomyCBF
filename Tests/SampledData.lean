module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Switching, the margin condition, finite prefixes and an accumulating clock -/

open Filter Set SafeAutonomyCBF SafeAutonomyCBF.SampledData Examples.SingleIntegrator

section Interfaces

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {F : ℕ → ℝ × E → E} {τ : Schedule}
  {x : ℕ → ℝ → E} {C : Set E}

example (hx : IsExecution τ F x) (hd : Tendsto τ.tick atTop atTop)
    (h₀ : x 0 (τ.tick 0) ∈ C)
    (h : ∀ n, IsForwardInvariantOn (F n) C (τ.tick n) (τ.tick (n + 1))) :
    ∀ t ≥ τ.tick 0, τ.stitch x t ∈ C :=
  hx.safe_of_invariant (τ.covers_of_tendsto hd) h₀ h

-- No ODE beyond the last endpoint and no unbounded-clock assumption.
example (N : ℕ) (h₀ : x 0 (τ.tick 0) ∈ C)
    (hj : ∀ i ≤ N, x i (τ.tick (i + 1)) = x (i + 1) (τ.tick (i + 1)))
    (hs : ∀ i ≤ N, IsSolutionOn (F i) (x i) (Icc (τ.tick i) (τ.tick (i + 1))))
    (hi : ∀ i ≤ N, IsForwardInvariantOn (F i) C (τ.tick i) (τ.tick (i + 1))) :
    τ.stitch x (τ.tick (N + 1)) ∈ C :=
  safe_prefix (N := N) h₀ hj (fun i h ↦ hi i h (x i) (hs i h)) _
    ⟨τ.strict.monotone (Nat.zero_le _), le_rfl⟩

-- Equation (2.21) yields the row at an update, not a margin for the future.
example {ι : Type*} {P : OCP E U ι} {D : P.CBFData} {u : ℕ → U} {δ : ℝ × E → ℝ}
    {k : ℝ × E → U} (hf : D.FeasibleFeedback k δ) (hk : IsSampledFeedback τ k x u)
    (n : ℕ) (ht : 0 ≤ τ.tick n) (hs : x n (τ.tick n) ∈ safeSet P.b) :
    τ.hold u (τ.tick n) ∈ P.sys.safeInputs P.b D.α (x n (τ.tick n)) := by
  rw [τ.hold_tick, hk n]
  exact (hf _ ht _ hs).1

end Interfaces

namespace HeldMargin

noncomputable section

def clock := Schedule.periodic 0 1 zero_lt_one
def input : ℕ → ℝ
  | 0 => -1
  | _ + 1 => 0

def pieces : ℕ → ℝ → ℝ
  | 0 => fun t ↦ 2 - t
  | _ + 1 => fun _ ↦ 1

theorem tick (n : ℕ) : clock.tick n = n := by simp [clock, Schedule.periodic]

theorem feedback : IsSampledFeedback clock (fun p ↦ 1 - p.2) pieces input := by
  intro n
  cases n <;> norm_num [input, pieces, tick]

theorem held : IsHeldExecution clock integrator input pieces := by
  refine ⟨fun _ ↦ mem_univ _, ⟨?_, ?_⟩⟩
  · intro n t ht
    cases n with
    | zero =>
      simpa [ControlAffineSystem.closedLoop, integrator, input, pieces] using
        ((hasDerivAt_id' t).const_sub 2).hasDerivWithinAt
          (s := Icc (clock.tick 0) (clock.tick 1))
    | succ n =>
      simpa [ControlAffineSystem.closedLoop, integrator, input, pieces] using
        (hasDerivWithinAt_const (x := t)
          (s := Icc (clock.tick (n + 1)) (clock.tick (n + 1 + 1))) (1 : ℝ))
  · intro n
    cases n <;> norm_num [pieces, tick]

theorem continuous : ContinuousOn (clock.stitch pieces) (Ici 0) := by
  simpa only [tick, Nat.cast_zero] using
    held.execution.continuousOn_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)

theorem actual_input (t : ℝ) (ht : t ∈ Ico 0 1) :
    clock.hold input t = 1 - clock.stitch pieces 0 := by
  have hs : t ∈ Ico (clock.tick 0) (clock.tick (0 + 1)) := by simpa [tick]
  simpa [tick] using feedback.hold_eq hs

theorem switch : clock.hold input 1 = 0 := by
  simpa [input, tick] using clock.hold_tick input 1

-- The two derivatives at the join are taken on different sets.
theorem corner : ¬ DifferentiableAt ℝ (clock.stitch pieces) 1 := by
  have h₁ : IsSolutionOn (fun _ ↦ (-1 : ℝ)) (clock.stitch pieces) (Icc 0 1) := by
    simpa [IsSolutionOn, tick, input, ControlAffineSystem.closedLoop, integrator] using
      held.execution.solution_stitch 0
  have h₂ : IsSolutionOn (fun _ ↦ (0 : ℝ)) (clock.stitch pieces) (Icc 1 2) := by
    simpa [IsSolutionOn, tick, input, ControlAffineSystem.closedLoop, integrator] using
      held.execution.solution_stitch 1
  intro hd
  have l := uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num) 1 (by norm_num)
  have r := uniqueDiffOn_Icc (show (1 : ℝ) < 2 by norm_num) 1 (by norm_num)
  have hl := (hd.hasDerivAt.hasDerivWithinAt.derivWithin l).symm.trans
    ((h₁ 1 (by norm_num)).derivWithin l)
  have hr := (hd.hasDerivAt.hasDerivWithinAt.derivWithin r).symm.trans
    ((h₂ 1 (by norm_num)).derivWithin r)
  norm_num at hl hr
  exact neg_ne_zero.mpr one_ne_zero (hl.symm.trans hr)

example (n : ℕ) :
    IsSolutionOn (integrator.closedLoop fun p ↦ clock.hold input p.1) (clock.stitch pieces)
      (Ico (clock.tick n) (clock.tick (n + 1))) :=
  held.solution_hold n

/-- Unit drop budget. On the first segment the margin is exactly exhausted. -/
theorem safe : ∀ t ≥ 0, 0 ≤ clock.stitch pieces t := by
  have hc : clock.Covers (Ici 0) := by
    simpa only [tick, Nat.cast_zero] using
      clock.covers_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)
  refine held.safe_of_margin (b := id) (α := id) hc contDiff_id (fun _ hr ↦ hr.le)
    ?_ (L := fun _ ↦ 1) (fun _ ↦ zero_le_one) ?_ ?_
  · change 0 ≤ pieces 0 (clock.tick 0)
    norm_num [pieces, tick]
  · intro n _
    cases n <;> norm_num [value, tick, pieces, input]
  · intro n _ t ht
    have hl := ht.1
    cases n <;> norm_num [value, tick, pieces, input] at hl ⊢ <;> linarith

end
end HeldMargin

namespace AccumulatingClock

noncomputable section

/-- A strictly increasing clock with all samples below one. -/
def clock : Schedule where
  tick n := 1 - 1 / ((n : ℝ) + 1)
  strict := by
    intro i j h
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
      (add_lt_add_left (Nat.cast_lt.mpr h) _)) _

theorem misses_one : ¬ clock.Covers (Ici (clock.tick 0)) := by
  intro hc
  obtain ⟨n, hn⟩ := hc 1 (by norm_num [clock])
  have h : clock.tick (n + 1) < 1 := sub_lt_self _ (by positivity)
  exact h.not_ge hn.2

theorem not_divergent : ¬ Tendsto clock.tick atTop atTop :=
  fun h ↦ misses_one (clock.covers_ray_iff.mpr h)

end
end AccumulatingClock
