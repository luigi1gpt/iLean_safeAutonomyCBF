module

public import ILeanSafeAutonomyCBF.EventDriven.GapProgram
public import ILeanSafeAutonomyCBF.EventDriven.Coverage
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Sampled guards for the five quantities in §7.3

A covered point may use the preceding sample. Its age includes reaction
delay. The variation bounds must hold for the executed trace, in particular
for the error acceleration. No derivative bound follows from a noise range.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.EventDriven.Gap

inductive Channel
  | speed | distance | error | rate | accel

def Box.signal (B : Box) (p : Reading) : Channel → ℝ
  | .speed => p.v - B.v
  | .distance => p.z - B.z
  | .error => p.e
  | .rate => p.r
  | .accel => p.d

def Box.radius (B : Box) : Channel → ℝ
  | .speed => B.sv
  | .distance => B.sz
  | .error => B.w
  | .rate => B.ν
  | .accel => B.μ

/-- Readings use the post-update model at the start of the hold. The set
of samples can be a proper subset of the physical time interval. -/
structure Guard (B : Box) (x : ℝ → Reading) (T : Set ℝ) where
  samples : Set ℝ
  δ : ℝ
  measured : ℝ → Channel → ℝ
  noise : Channel → ℝ
  L : Channel → ℝ
  growth : ∀ i, 0 ≤ L i
  cover : ∀ t ∈ T, ∃ s ∈ samples, s ∈ T ∧ s ≤ t ∧ t - s ≤ δ
  sensor : ∀ s ∈ samples, s ∈ T → ∀ i, |B.signal (x s) i - measured s i| ≤ noise i
  change : ∀ s ∈ samples, s ∈ T → ∀ t ∈ T, s ≤ t → t - s ≤ δ →
    ∀ i, |B.signal (x t) i - B.signal (x s) i| ≤ L i * (t - s)
  buffer : ∀ s ∈ samples, s ∈ T → ∀ i, |measured s i| + noise i + L i * δ ≤ B.radius i

variable {B : Box} {x : ℝ → Reading} {T : Set ℝ} {t a b u : ℝ}

theorem Guard.contains (g : Guard B x T) (ht : t ∈ T) : B.Contains (x t) := by
  obtain ⟨s, hs, hs', hst, hδ⟩ := g.cover t ht
  have h (i : Channel) : |B.signal (x t) i| ≤ B.radius i := by
    have hc := g.change s hs hs' t ht hst hδ i
    have hm := g.sensor s hs hs' i
    have hb := g.buffer s hs hs' i
    calc
      _ ≤ |B.signal (x t) i - B.signal (x s) i| + |B.signal (x s) i| := by
        simpa using abs_add_le (B.signal (x t) i - B.signal (x s) i) (B.signal (x s) i)
      _ ≤ B.radius i := by
        have he : |B.signal (x s) i| ≤ |B.signal (x s) i - g.measured s i| +
            |g.measured s i| := by
          simpa using abs_add_le (B.signal (x s) i - g.measured s i) (g.measured s i)
        linarith only [hc, hm, hb, he, mul_le_mul_of_nonneg_left hδ (g.growth i)]
  exact ⟨h .speed, h .distance, h .error, h .rate, h .accel⟩

namespace Decision

variable {Q : Decision}

/-- A sampled sufficient condition. The QP input need only be feasible
and the variation estimate must concern that same force. -/
theorem safe_hold (g : Guard Q.B x (Icc a b))
    (run : Follows Q.A u x (Icc a b)) (hu : u ∈ Q.qp.hard)
    (hg : 0 ≤ (x a).gap) (hp : 0 ≤ Q.A.rate (x a) + (x a).gap) :
    ∀ t ∈ Icc a b, 0 ≤ (x t).gap ∧ 0 ≤ Q.A.rate (x t) + (x t).gap :=
  run.safe hg hp (fun _ ht ↦ ((Q.hard_iff).mp hu).2 _ (g.contains ht))

/-- A sufficient reserve, not a feasibility assumption. At a synchronized
event with rate q, the budget covers approach speed C, the model box,
the three error radii and a possible initial rate mismatch. -/
structure Reserve (Q : Decision) (gap q C : ℝ) : Prop where
  centered : Q.B.z = gap
  approach : -C ≤ q
  mismatch : q - Q.B.ν ≤ Q.A.h₂ + Q.A.lead - Q.B.v
  brake : C + Q.B.sz + Q.B.w + 2 * Q.B.sv + 4 * Q.B.ν + Q.B.μ ≤
    -Q.A.h₁ + Q.A.drag Q.vertex / Q.A.mass - Q.lo / Q.A.mass

/-- ψ₁ ≥ 0 absorbs one copy of the approach speed. The second copy
is paid for by the braking budget. -/
theorem Reserve.feasible {gap q C : ℝ} (h : Reserve Q gap q C) (hψ : 0 ≤ q + gap) :
    Q.qp.IsFeasible := by
  rw [Q.feasible_iff]
  simp only [Model.row, Model.second, Model.rate, Reading.gap, Box.corner]
  linarith only [h.centered, h.approach, h.mismatch, h.brake, Q.minimum.1.2, hψ]

end Decision

/-- Closed pieces with a common physical gap and range rate. Require a
decision and an executable certificate only when the current QP is feasible.
This separates the conditional solver/hold contract from recursive feasibility.
-/
structure Execution (τ : Schedule) (Q : ℕ → Decision) (x : ℕ → ℝ → Reading)
    (z : ℕ → ℝ × ℝ) (gap q : ℝ → ℝ) (N : ℕ) : Prop where
  reserve : ∀ i ≤ N, ∃ C, (Q i).Reserve (gap (τ.tick i)) (q (τ.tick i)) C
  solve : ∀ i < N, (Q i).qp.IsFeasible → (Q i).qp.IsOptimal (z i)
  hold : ∀ i < N, (Q i).qp.IsOptimal (z i) →
    Follows (Q i).A (z i).1 (x i) (Icc (τ.tick i) (τ.tick (i + 1))) ∧
    Nonempty (Guard (Q i).B (x i) (Icc (τ.tick i) (τ.tick (i + 1))))
  physical : ∀ i < N, ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)),
    (x i t).gap = gap t ∧ (Q i).A.rate (x i t) = q t

variable {τ : Schedule} {Q : ℕ → Decision} {y : ℕ → ℝ → Reading} {z : ℕ → ℝ × ℝ}
  {gap q : ℝ → ℝ} {N : ℕ}

/-- The last decision has an optimum even though no post-horizon
trajectory or decision is supplied. Both physical layers are safe between
readings. In particular a 600-step certificate covers all 30 seconds at 20 Hz. -/
theorem Execution.recursive (E : Execution τ Q y z gap q N)
    (hg : 0 ≤ gap (τ.tick 0)) (hp : 0 ≤ q (τ.tick 0) + gap (τ.tick 0)) :
    (∀ i ≤ N, (Q i).qp.IsFeasible ∧ (Q i).qp.HasUniqueOptimum) ∧
    (∀ i < N, (Q i).qp.IsOptimal (z i)) ∧
    ∀ t ∈ Icc (τ.tick 0) (τ.tick N), 0 ≤ gap t ∧ 0 ≤ q t + gap t := by
  let S := fun t ↦ 0 ≤ gap t ∧ 0 ≤ q t + gap t
  have hf (i) (hi : i ≤ N) (h : S (τ.tick i)) : (Q i).qp.IsFeasible := by
    obtain ⟨C, hr⟩ := E.reserve i hi
    exact hr.feasible h.2
  have step (i) (hi : i < N) (h : S (τ.tick i)) :
      ∀ t ∈ Icc (τ.tick i) (τ.tick (i + 1)), S t := by
    have ho := E.solve i hi (hf i hi.le h)
    obtain ⟨hr, ⟨g⟩⟩ := E.hold i hi ho
    have hl := E.physical i hi (τ.tick i) (left_mem_Icc.mpr (τ.strict i.lt_succ_self).le)
    intro t ht
    have hs := Decision.safe_hold g hr ho.1.1 (by rw [hl.1]; exact h.1)
      (by rw [hl.1, hl.2]; exact h.2) t ht
    rw [(E.physical i hi t ht).1, (E.physical i hi t ht).2] at hs
    exact hs
  have hall (n) (hn : n ≤ N) : ∀ t ∈ Icc (τ.tick 0) (τ.tick n), S t := by
    induction n with
    | zero => simpa [S] using And.intro hg hp
    | succ n ih =>
      have h := ih (by omega)
      intro t ht
      rcases le_total t (τ.tick n) with he | he
      · exact h _ ⟨ht.1, he⟩
      exact step n hn (h _ (right_mem_Icc.mpr (τ.strict.monotone (Nat.zero_le _))))
        _ ⟨he, ht.2⟩
  have feas (i) (hi : i ≤ N) := hf i hi
    (hall i hi _ (right_mem_Icc.mpr (τ.strict.monotone (Nat.zero_le _))))
  exact ⟨fun i hi ↦ ⟨feas i hi, (Q i).unique_iff.mpr (feas i hi)⟩,
    fun i hi ↦ E.solve i hi (feas i hi.le), hall N le_rfl⟩

end SafeAutonomyCBF.EventDriven.Gap
