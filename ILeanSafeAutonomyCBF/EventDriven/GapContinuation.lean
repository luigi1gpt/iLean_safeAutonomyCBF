module

public import ILeanSafeAutonomyCBF.EventDriven.GapMargin

set_option linter.style.header false

/-!
# From a closed force window to recursive feasibility

The growth estimates below need only compare the actual readings to
the readings at the start of the hold. They are required for the selected
command. The start sample is exact and no sampling schedule is assumed
inside the piece. The more general Guard still allows sensor errors.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven.Gap

/-- The acceleration budget splits into a baseline residual, the extra
error due to the change of force, and drift during this hold. -/
structure HoldBudget (B : Box) (x : ℝ → Reading) (a b old radius u : ℝ) where
  L : Channel → ℝ
  base : ℝ
  gain : ℝ
  gain_nonneg : 0 ≤ gain
  accel : |(x a).d| ≤ base + gain * |u - old|
  slack : base + gain * radius < B.μ
  rate : |(x a).r| < B.ν
  growth : ∀ i, 0 ≤ L i
  change : ∀ t ∈ Icc a b, ∀ i, |B.signal (x t) i - B.signal (x a) i| ≤ L i * (t - a)
  budget : ∀ i, i ≠ .accel → |B.signal (x a) i| + L i * (b - a) ≤ B.radius i
  buffer : base + gain * radius + L .accel * (b - a) ≤ B.μ

namespace HoldBudget

variable {B : Box} {x : ℝ → Reading} {a b old radius u : ℝ}
  (H : HoldBudget B x a b old radius u)

theorem accel_le (hj : |u - old| ≤ radius) :
    |(x a).d| ≤ H.base + H.gain * radius :=
  H.accel.trans (add_le_add_right (mul_le_mul_of_nonneg_left hj H.gain_nonneg) _)

include H

theorem inside (hj : |u - old| ≤ radius) :
    GapReset.Inside ((x a).r, (x a).d) B.ν B.μ :=
  ⟨H.rate, (H.accel_le hj).trans_lt H.slack⟩

/-- Supply a singleton sample at the reset. The bounds must control the
entire closed interval, including the old command's final reading. -/
def guard (hj : |u - old| ≤ radius) : Guard B x (Icc a b) where
  samples := {a}
  δ := b - a
  measured t := B.signal (x t)
  noise := 0
  L := H.L
  growth := H.growth
  cover _ ht := ⟨a, rfl, ⟨le_rfl, ht.1.trans ht.2⟩, ht.1, sub_le_sub_right ht.2 a⟩
  sensor := by simp
  change s hs _ t ht _ _ := by
    rw [mem_singleton_iff] at hs
    subst s
    exact H.change t ht
  buffer s hs _ i := by
    rw [mem_singleton_iff] at hs
    subst s
    simp only [Pi.zero_apply, add_zero]
    by_cases he : i = .accel
    · subst i
      exact (add_le_add_left (H.accel_le hj) _).trans H.buffer
    · exact H.budget i he

end HoldBudget

namespace Decision

variable {Q : Decision} {old radius a b : ℝ} {z : ℝ × ℝ} {x : ℝ → Reading}

/-- The same feasible pair gives derivative restart and safety on the
segment. Optimization is needed only to select a particular pair. -/
theorem limited_safe_hold
    (hf : (Q.limited old radius).Feasible z)
    (H : HoldBudget Q.B x a b old radius z.1)
    (run : Follows Q.A z.1 x (Icc a b))
    (hg : 0 ≤ (x a).gap) (hp : 0 ≤ Q.A.rate (x a) + (x a).gap) :
    GapReset.Inside ((x a).r, (x a).d) Q.B.ν Q.B.μ ∧
    ∀ t ∈ Icc a b, 0 ≤ (x t).gap ∧ 0 ≤ Q.A.rate (x t) + (x t).gap := by
  obtain ⟨hz, hj⟩ := (Q.limited_feasible_iff _ _ _).mp hf
  exact ⟨H.inside hj, safe_hold (H.guard hj) run hz.1 hg hp⟩

end Decision

/-- The old force at each subsequent reset is the force actually
applied on the preceding segment. No hold at the last point is needed. -/
structure LimitedExecution (τ : Schedule) (Q : ℕ → Decision) (old radius : ℕ → ℝ)
    (x : ℕ → ℝ → Reading) (z : ℕ → ℝ × ℝ) (gap q : ℝ → ℝ) (N : ℕ) : Prop where
  reserve : ∀ i ≤ N, ∃ C,
    (Q i).WindowReserve (old i) (radius i) (gap (τ.tick i)) (q (τ.tick i)) C
  solve : ∀ i < N, ((Q i).limited (old i) (radius i)).IsFeasible →
    ((Q i).limited (old i) (radius i)).IsOptimal (z i)
  hold : ∀ i < N, ((Q i).limited (old i) (radius i)).IsOptimal (z i) →
    Follows (Q i).A (z i).1 (x i) (Icc (τ.tick i) (τ.tick (i + 1))) ∧
    Nonempty (HoldBudget (Q i).B (x i) (τ.tick i) (τ.tick (i + 1)) (old i) (radius i) (z i).1)
  physical : ∀ i < N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    (x i t).gap = gap t ∧ (Q i).A.rate (x i t) = q t
  previous : ∀ i < N, old (i + 1) = (z i).1

namespace LimitedExecution

variable {τ : Schedule} {Q : ℕ → Decision} {old radius : ℕ → ℝ}
  {x : ℕ → ℝ → Reading} {z : ℕ → ℝ × ℝ} {gap q : ℝ → ℝ} {N : ℕ}
  (E : LimitedExecution τ Q old radius x z gap q N)

include E

/-- Feasibility is deduced at all N+1 points by transporting both
physical gap layers, with the new braking budget at the next point. -/
theorem recursive (hg : 0 ≤ gap (τ.tick 0)) (hp : 0 ≤ q (τ.tick 0) + gap (τ.tick 0)) :
    (∀ i ≤ N, ((Q i).limited (old i) (radius i)).IsFeasible ∧
      ((Q i).limited (old i) (radius i)).HasUniqueOptimum) ∧
    (∀ i < N, ((Q i).limited (old i) (radius i)).IsOptimal (z i)) ∧
    ∀ t ∈ Icc (τ.tick 0) (τ.tick N), 0 ≤ gap t ∧ 0 ≤ q t + gap t := by
  let S := fun t ↦ 0 ≤ gap t ∧ 0 ≤ q t + gap t
  have hf (i) (hi : i ≤ N) (h : S (τ.tick i)) :
      ((Q i).limited (old i) (radius i)).IsFeasible := by
    obtain ⟨_, hr⟩ := E.reserve i hi
    exact hr.feasible h.2
  have step (i) (hi : i < N) (h : S (τ.tick i)) :
      ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S t := by
    have ho := E.solve i hi (hf i hi.le h)
    obtain ⟨hr, ⟨H⟩⟩ := E.hold i hi ho
    have hl := E.physical i hi (τ.tick i) (left_mem_Icc.mpr (τ.strict i.lt_succ_self).le)
    intro t ht
    have hs := (Decision.limited_safe_hold ho.1 H hr (by rw [hl.1]; exact h.1)
      (by rw [hl.1, hl.2]; exact h.2)).2 t ht
    rw [(E.physical i hi t ht).1, (E.physical i hi t ht).2] at hs
    exact hs
  have hall : ∀ t ∈ Icc (τ.tick 0) (τ.tick N), S t := by
    cases N with
    | zero => simpa using (show S (τ.tick 0) from ⟨hg, hp⟩)
    | succ n =>
      exact through_prefix (τ := τ) (N := n) (S := fun _ ↦ S) ⟨hg, hp⟩
        (fun i hi ↦ step i (Nat.lt_succ_of_le hi)) (fun _ _ h ↦ h) (fun _ _ _ _ h ↦ h)
  have feas (i) (hi : i ≤ N) := hf i hi (hall (τ.tick i)
    ⟨τ.strict.monotone (Nat.zero_le i), τ.strict.monotone hi⟩)
  exact ⟨fun i hi ↦ ⟨feas i hi, ((Q i).limited_unique_iff _ _).mpr (feas i hi)⟩,
    fun i hi ↦ E.solve i hi (feas i hi.le), hall⟩

/-- Track the actual force on both sides of a switch and certify the
post-switch derivative monitors for every executed hold. -/
theorem restarts (hg : 0 ≤ gap (τ.tick 0)) (hp : 0 ≤ q (τ.tick 0) + gap (τ.tick 0))
    (i : ℕ) (hi : i < N) :
    |(z i).1 - (if i = 0 then old 0 else (z (i - 1)).1)| ≤ radius i ∧
    GapReset.Inside ((x i (τ.tick i)).r, (x i (τ.tick i)).d) (Q i).B.ν (Q i).B.μ := by
  have ho := (E.recursive hg hp).2.1 i hi
  have hj := (((Q i).limited_feasible_iff _ _ _).mp ho.1).2
  obtain ⟨_, ⟨H⟩⟩ := E.hold i hi ho
  refine ⟨?_, H.inside hj⟩
  cases i with
  | zero => exact hj
  | succ k => simpa [E.previous k (by omega)] using hj

end LimitedExecution

end SafeAutonomyCBF.EventDriven.Gap
