module

public import Examples.SingleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact sampling threshold for the scalar integrator

For x' = u with unrestricted real inputs, sample x at n h and hold its negative
until the next update. On the closed segment the solution is affine.
`safe_iff` concerns one execution. `safe_period_iff` quantifies over all
nonnegative initial values, for a fixed positive period and unit feedback gain.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData
open SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

namespace Examples.SampledIntegrator

@[expose] public noncomputable section

def feedback (p : ℝ × ℝ) := -p.2

def sample (h z : ℝ) (n : ℕ) := (1 - h) ^ n * z

def input (h z : ℝ) (n : ℕ) := -sample h z n

def affineSegment (a v t : ℝ) := (1 - (t - a)) * v

def piece (h z : ℝ) (n : ℕ) := affineSegment (n * h) (sample h z n)

variable {h z : ℝ} {x : ℕ → ℝ → ℝ} {u : ℕ → ℝ}

abbrev grid (h : ℝ) (hp : 0 < h) := Schedule.periodic 0 h hp

theorem tick (hp : 0 < h) (n : ℕ) : (grid h hp).tick n = n * h :=
  zero_add _

private theorem tick_succ (hp : 0 < h) (n : ℕ) :
    (grid h hp).tick (n + 1) = n * h + h := by
  rw [tick, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem piece_start (hp : 0 < h) (z : ℝ) (n : ℕ) :
    piece h z n ((grid h hp).tick n) = sample h z n := by
  simp only [tick, piece, affineSegment, sub_self, sub_zero, one_mul]

theorem piece_end (hp : 0 < h) (z : ℝ) (n : ℕ) :
    piece h z n ((grid h hp).tick (n + 1)) = sample h z (n + 1) := by
  rw [tick_succ]
  simp only [piece, affineSegment, add_sub_cancel_left, sample, pow_succ]
  ring

theorem initial (h z : ℝ) : piece h z 0 0 = z := by
  simp [piece, affineSegment, sample]

private theorem segment_deriv (a v t : ℝ) : HasDerivAt (affineSegment a v) (-v) t := by
  unfold affineSegment
  simpa only [neg_one_mul] using
    (((hasDerivAt_id' t).sub_const a).const_sub 1).mul_const v

theorem held (hp : 0 < h) (z : ℝ) :
    IsHeldExecution (grid h hp) integrator (input h z) (piece h z) := by
  refine ⟨fun _ ↦ mem_univ _, ⟨?_, ?_⟩⟩
  · intro n t _
    simpa only [closedLoop, integrator, ContinuousLinearMap.id_apply, zero_add, input, piece]
      using (segment_deriv (n * h) (sample h z n) t).hasDerivWithinAt
        (s := Icc ((grid h hp).tick n) ((grid h hp).tick (n + 1)))
  · intro n
    rw [piece_end, piece_start]

theorem sampled (hp : 0 < h) (z : ℝ) :
    IsSampledFeedback (grid h hp) feedback (piece h z) (input h z) := by
  intro n
  change -sample h z n = -piece h z n ((grid h hp).tick n)
  rw [piece_start]

/-- Subtract the candidate affine trajectory. The difference has zero derivative,
so the mean value inequality forces it to vanish on the whole segment. -/
private theorem segment_unique {a b v : ℝ} {y : ℝ → ℝ} (hi : y a = v)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt y (-v) (Icc a b) t) {t : ℝ}
    (ht : t ∈ Icc a b) : y t = affineSegment a v t := by
  have hz (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (y - affineSegment a v) 0 (Icc a b) s := by
    simpa only [sub_self] using
      (hd s hs).sub (segment_deriv a v s).hasDerivWithinAt
  have ha : (y - affineSegment a v) a = 0 := by simp [affineSegment, hi]
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ ↦ 0) hz (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [ha, sub_zero, zero_mul, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero] at he
  exact he

/-- With a specified initial value, the held dynamics and the feedback equation
determine the trajectory on every closed sampling interval. -/
theorem formula {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : x 0 0 = z) (n : ℕ) :
    EqOn (x n) (piece h z n) (Icc ((grid h hp).tick n) ((grid h hp).tick (n + 1))) := by
  have step (m : ℕ) (hi : x m ((grid h hp).tick m) = sample h z m) :
      EqOn (x m) (piece h z m) (Icc ((grid h hp).tick m) ((grid h hp).tick (m + 1))) := by
    have hc : u m = -sample h z m := by
      rw [hu m]
      change -x m _ = _
      rw [hi]
    intro t ht
    change x m t = affineSegment ((m : ℝ) * h) (sample h z m) t
    rw [← tick hp m]
    refine segment_unique hi (fun s hs ↦ ?_) ht
    simpa only [integrator, closedLoop, ContinuousLinearMap.id_apply, zero_add, hc] using
      hx.execution.solution m s hs
  induction n with
  | zero => exact step 0 (by simp [tick, hz, sample])
  | succ n ih =>
    apply step
    rw [← hx.execution.join n, ih (right_mem_Icc.mpr
      (le_of_lt ((grid h hp).strict (Nat.lt_succ_self n)))), piece_end]

/-- The state at the first update, with the switch interpreted by stitching. -/
theorem first_update {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) :
    (grid h hp).stitch x h = (1 - h) * x 0 0 := by
  have hm : (grid h hp).tick 1 ∈ Icc ((grid h hp).tick 0) ((grid h hp).tick (0 + 1)) :=
    right_mem_Icc.mpr ((grid h hp).strict (Nat.lt_succ_self 0)).le
  have he := (hx.execution.stitch_eq hm).trans (formula hx hu rfl 0 hm)
  rw [piece_end] at he
  simpa [tick, sample] using he

/-- The trajectory from zero is identically zero for any positive period. -/
theorem zero_stays_zero {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : x 0 0 = 0) :
    ∀ t ≥ 0, (grid h hp).stitch x t = 0 := by
  intro t ht
  obtain ⟨n, hn⟩ := (grid h hp).covers_of_tendsto (Schedule.periodic_tendsto 0 h hp) t
    (by simpa [tick] using ht)
  rw [hx.execution.stitch_eq hn, formula hx hu hz n hn]
  simp [piece, affineSegment, sample]

/-- If the initial value is positive, crossing occurs within just one long hold.
Zero is the fixed point for every positive period. -/
private theorem pieces_safe_iff {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : 0 ≤ x 0 0) :
    (∀ n, ∀ t ∈ Icc ((grid h hp).tick n) ((grid h hp).tick (n + 1)), 0 ≤ x n t) ↔
      x 0 0 = 0 ∨ h ≤ 1 := by
  constructor
  · intro hs
    have hm := right_mem_Icc.mpr ((grid h hp).strict (Nat.lt_succ_self 0)).le
    have he := hs 0 _ hm
    rw [formula hx hu rfl 0 hm, piece_end] at he
    simp only [sample, Nat.zero_add, pow_one] at he
    rcases hz.eq_or_lt with heq | hpos
    · exact Or.inl heq.symm
    · exact Or.inr (sub_nonneg.mp (nonneg_of_mul_nonneg_left he hpos))
  · intro hc n t ht
    rw [formula hx hu rfl n ht, piece, affineSegment, sample]
    rcases hc with heq | hle
    · simp [heq]
    · have hub := ht.2
      rw [tick_succ] at hub
      exact mul_nonneg (sub_nonneg.mpr (by linarith))
        (mul_nonneg (pow_nonneg (sub_nonneg.mpr hle) n) hz)

/-- Every sampled execution from a nonnegative initial state stays nonnegative.
The witnesses `held`, `sampled` and `initial` cover every real initial value. -/
def SafePeriod (h : ℝ) (hp : 0 < h) : Prop :=
  ∀ (u : ℕ → ℝ) (x : ℕ → ℝ → ℝ), IsHeldExecution (grid h hp) integrator u x →
    IsSampledFeedback (grid h hp) feedback x u → 0 ≤ x 0 0 →
      ∀ t ≥ 0, 0 ≤ (grid h hp).stitch x t

/-- Safety of one execution. The zero initial state allows every positive period. -/
theorem safe_iff {hp : 0 < h} (hx : IsHeldExecution (grid h hp) integrator u x)
    (hu : IsSampledFeedback (grid h hp) feedback x u) (hz : 0 ≤ x 0 0) :
    (∀ t ≥ 0, 0 ≤ (grid h hp).stitch x t) ↔ x 0 0 = 0 ∨ h ≤ 1 := by
  have hs := hx.execution.safe_iff_of_tendsto (Ici 0) (Schedule.periodic_tendsto 0 h hp)
  rw [show (grid h hp).tick 0 = 0 by simp [tick]] at hs
  exact hs.trans (pieces_safe_iff hx hu hz)

/-- With unrestricted inputs and unit feedback gain, the sharp uniform bound
for a positive constant sampling period is one. -/
theorem safe_period_iff (hp : 0 < h) : SafePeriod h hp ↔ h ≤ 1 := by
  constructor
  · intro hs
    have hi : 0 ≤ piece h 1 0 0 := by rw [initial]; exact zero_le_one
    have hr := (safe_iff (held hp 1) (sampled hp 1) hi).mp
      (hs _ _ (held hp 1) (sampled hp 1) hi)
    exact hr.resolve_left (by rw [initial]; exact one_ne_zero)
  · exact fun hle _ _ hx hu hz ↦ (safe_iff hx hu hz).mpr (Or.inr hle)

end

end Examples.SampledIntegrator
