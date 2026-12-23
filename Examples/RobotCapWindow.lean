module

public import Examples.RobotCapInvariant
public import Examples.RobotCapStitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Complete optimal windows and continuous safety for the two disks

The learned inequality is imposed at sample times. Its score and both
physical high-order regions are checked on every closed hold separately.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace Examples.RobotDisks.CapRun

@[expose] public noncomputable section

abbrev Plays (k : ℝ) (r : Trial State Input) := O.Window () (some (cap k)) good r 60

variable {k : ℝ} {i : ℕ} {r : Trial State Input}

theorem optimal_step (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (hi : i < 60) :
    ∀ z, (O.augmented () (cap k) (O.τ.tick i, axis (X k i) (V k i))).IsOptimal z ↔
      z = decision (V k i) (B k i) := by
  have hn : (i : ℝ) ≤ 60 := by exact_mod_cast hi.le
  have hv := invariant hk i
  exact optimal_iff _ _ _ _ _ (by linarith [x_bound hk i])
    ⟨hv.2.2.1.le, hv.2.2.2⟩ ⟨hv.2.1, by linarith [brake_le hk i, hk.2]⟩ rfl

theorem complete (hk : k ∈ Icc (0 : ℝ) (1 / 3)) :
    (∃ r, Plays k r) ∧ ∀ r, Plays k r →
      (∀ i ≤ 60, r.x (O.τ.tick i) = axis (X k i) (V k i)) ∧
      (∀ i < 60, r.z i = decision (V k i) (B k i) ∧
        ∀ t ∈ Icc (O.τ.tick i) (O.τ.tick (i + 1)),
          r.x t = axisHold i (X k i) (V k i) (-(B k i)) t) :=
  stitch k (X k) (V k) (B k) 60 (X_zero k) (V_zero k) (X_succ k) (V_succ k)
    (fun _ hi ↦ optimal_step hk hi)

/-- For nonnegative slopes, first-step feasibility already characterizes
the existence of the full optimal window for this particular family. -/
theorem window_iff (hk : 0 ≤ k) : (∃ r, Plays k r) ↔ k ≤ 1 / 3 := by
  refine ⟨?_, fun h ↦ (complete ⟨hk, h⟩).1⟩
  rintro ⟨r, hr⟩
  have h := hr.optimal 0 (by decide)
  rw [hr.start] at h
  exact (augmented_threshold _ _ hk).mp ⟨_, h.1⟩

theorem label (hk : k ∈ Icc (0 : ℝ) (1 / 3)) :
    O.feedbackLabel () 60 (some (cap k)) good 1 60 := by
  obtain ⟨r, hr⟩ := (complete hk).1
  exact hr.label (by decide)

/-- Exact interpolation of the learned score, in elapsed time. -/
theorem score_hold (k : ℝ) (i : ℕ) (t : ℝ) :
    score k (axisHold i (X k i) (V k i) (-(B k i)) t) =
      (1 - (t - O.τ.tick i)) * H k i +
        k * (t - O.τ.tick i) ^ 2 * B k i / 2 := by
  simp only [H, score, axisHold, axis, B_eq]
  ring

def Protected (k t : ℝ) (z : State) : Prop :=
  Safe z ∧ 0 ≤ score k z ∧ ∀ j, z ∈ S.hocbfRegion (O.b j) (O.gain () j) 2 t

theorem hold_safe (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (hi : i < 60) {t : ℝ}
    (ht : t ∈ Icc (O.τ.tick i) (O.τ.tick (i + 1))) :
    Protected k t (axisHold i (X k i) (V k i) (-(B k i)) t) := by
  have hn : (i : ℝ) ≤ 59 := by exact_mod_cast (show i ≤ 59 by omega)
  have ds : t - O.τ.tick i ∈ Icc (0 : ℝ) 0.1 := by
    refine ⟨sub_nonneg.mpr ht.1, ?_⟩
    have h := ht.2
    rw [tick, Nat.cast_succ] at h
    rw [tick]
    linarith
  obtain ⟨hh, hb, hp, hu⟩ := invariant hk i
  have hs := mul_nonneg hb ds.1
  have hv : V k i + -(B k i) * (t - O.τ.tick i) ∈ Icc (0 : ℝ) 2 := by
    have hv' := (invariant hk (i+1)).2.2.1
    rw [V_succ] at hv'
    rw [neg_mul]
    constructor <;> linarith [mul_le_mul_of_nonneg_left ds.2 hb]
  have hx : X k i + V k i * (t - O.τ.tick i) +
      -(B k i) * (t - O.τ.tick i) ^ 2 / 2 ≤ 10 := by
    rw [neg_mul]
    linarith only [hn, x_bound hk i, mul_le_mul hu ds.2 ds.1 (by norm_num : (0 : ℝ) ≤ 1.5),
      mul_nonneg hb (sq_nonneg (t - O.τ.tick i))]
  refine ⟨safe_axis _ _ (by linarith only [hx]) hv, ?_, ?_⟩
  · rw [score_hold]
    exact add_nonneg (mul_nonneg (by linarith [ds.2]) hh)
      (div_nonneg (mul_nonneg (mul_nonneg hk.1 (sq_nonneg _)) hb) (by norm_num))
  · exact axis_levels _ _ _ (by linarith only [hx]) hv (by linarith only [hx, hv.2])

private theorem cover {t : ℝ} {n : ℕ} (ht : t ∈ Icc (O.τ.tick 0) (O.τ.tick (n + 1))) :
    ∃ i < n + 1, t ∈ Icc (O.τ.tick i) (O.τ.tick (i + 1)) := by
  induction n with
  | zero => exact ⟨0, by decide, ht⟩
  | succ n ih =>
    rcases le_total t (O.τ.tick (n + 1)) with h | h
    · obtain ⟨j, hj, he⟩ := ih ⟨ht.1, h⟩
      exact ⟨j, by omega, he⟩
    · exact ⟨n+1, by omega, h, ht.2⟩

theorem continuous_safety (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (hr : Plays k r) :
    ∀ t ∈ Icc (0 : ℝ) 6, Protected k t (r.x t) := by
  intro t ht
  obtain ⟨i, hi, hs⟩ := cover (n := 59) (t := t) (by
    norm_num [tick]
    exact ht)
  rw [((complete hk).2 r hr |>.2 i hi).2 t hs]
  exact hold_safe hk hi hs

theorem terminal (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (hr : Plays k r) :
    r.x 6 = axis (X k 60) (V k 60) := by
  have h := ((complete hk).2 r hr).1 60 le_rfl
  rw [show O.τ.tick 60 = 6 by norm_num [tick]] at h
  exact h

def accelerationEnergy (r : Trial State Input) : ℝ :=
  ∑ i ∈ Finset.range 60, (1 / 10 : ℝ) * ((r.z i).1 1) ^ 2

theorem energy_recorded (hk : k ∈ Icc (0 : ℝ) (1 / 3)) (hr : Plays k r) :
    accelerationEnergy r = E k 60 := by
  rw [effort]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(((complete hk).2 r hr).2 i (Finset.mem_range.mp hi)).1]
  change 1 / 10 * (-B k i) ^ 2 = _
  rw [neg_sq]

end
end Examples.RobotDisks.CapRun
