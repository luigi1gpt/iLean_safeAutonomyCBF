module

public import Examples.ACCQP
import Examples.ACCHoldBounds
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Section 4.3: desired speed and gain selection, equation (4.37)

Passing the speed cap is a state condition. With a slower leader it is
impossible for a safe infinite execution to converge to the target, even if
a finite-time hit is possible. Switching controls need only solve the ODE
on each piece. No derivative of the stitched velocity at a switch is used.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.SampledData
open Examples.ACC (rel gap)

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model) {p q vd : ℝ}

/-- The gain condition in (4.37), without denominators. -/
theorem desired_iff (hp : 0 < p) (hq : 0 < q) :
    vd ≤ A.speedLimit p q ↔ (vd - A.vp) * p * q ≤ A.cd * A.gravity * (p + q) := by
  rw [speedLimit, ← sub_le_iff_le_add', le_div_iff₀ (mul_pos hp hq), mul_assoc (vd - A.vp)]

/-- At fixed q either every positive first gain works or p has a sharp upper limit. -/
theorem first_gain_iff (hp : 0 < p) (hq : 0 < q) :
    vd ≤ A.speedLimit p q ↔ (vd - A.vp) * q ≤ A.cd * A.gravity ∨
      p ≤ A.cd * A.gravity * q / ((vd - A.vp) * q - A.cd * A.gravity) := by
  rw [A.desired_iff hp hq]
  by_cases h : (vd - A.vp) * q ≤ A.cd * A.gravity
  · refine iff_of_true ?_ (Or.inl h)
    linarith only [mul_le_mul_of_nonneg_right h hp.le, mul_pos (mul_pos A.cd_pos A.gravity_pos) hq]
  rw [or_iff_right h, le_div_iff₀ (sub_pos.mpr (lt_of_not_ge h))]
  constructor <;> intro he <;> linarith only [he]

/-- Compatibility is necessary for hitting the speed while respecting the cap. -/
theorem desired_of_hit (hp : 0 < p) (hq : 0 < q) {x : ℝ × ℝ}
    (hs : 0 ≤ A.candidate p q x) (he : x.1 = vd) : vd ≤ A.speedLimit p q :=
  he ▸ (A.speed_iff p q hp hq).mp hs

private theorem candidate_eq (hp : 0 < p) (hq : 0 < q) (x : ℝ × ℝ) :
    A.candidate p q x = ratio p q * (A.speedLimit p q - x.1) := by
  have h₁ := (add_pos hp hq).ne'
  have h₂ := hp.ne'
  have h₃ := hq.ne'
  unfold candidate ratio rel speedLimit
  field_simp
  ring

/-- Equality in (4.37) does not suffice to reach the target from below in
finite time if the speed row of (4.36) holds throughout the interval. -/
theorem speed_strict (hp : 0 < p) (hq : 0 < q) {a b : ℝ} (hab : a ≤ b)
    {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsSolutionOn (A.system.closedLoop k) x (Icc a b))
    (hi : (x a).1 < A.speedLimit p q)
    (hu : ∀ t ∈ Icc a b, 0 ≤ A.system.cbfValue (A.candidate p q) id (x t) (k (t, x t))) :
    (x b).1 < A.speedLimit p q := by
  let φ := A.candidate p q
  let d := fun t ↦ A.system.lieF φ (x t) + A.system.lieG φ (x t) (k (t, x t))
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (φ ∘ x) (d t) (Icc a b) t :=
    hasDerivWithinAt_output hx ht ((A.candidate_smooth p q).differentiable_one _)
  have h := relaxed_bound_of_deriv (v := fun t ↦ -φ (x t)) (v' := fun t ↦ -d t)
    (D := 0) zero_lt_one (fun t ht ↦ (hd t ht).neg)
    (fun t ht ↦ by rw [one_mul, ← neg_add]; exact neg_nonpos.mpr (hu t ht)) hab
  simp only [zero_div, zero_mul, add_zero, mul_neg, neg_le_neg_iff] at h
  have h₀ : 0 < φ (x a) := by
    rw [show φ = A.candidate p q from rfl, A.candidate_eq hp hq]
    exact mul_pos (ratio_pos hp hq) (sub_pos.mpr hi)
  have h₁ : 0 < φ (x b) := lt_of_lt_of_le (mul_pos (Real.exp_pos _) h₀) h
  rw [show φ = A.candidate p q from rfl, A.candidate_eq hp hq,
      mul_pos_iff_of_pos_left (ratio_pos hp hq), sub_pos] at h₁
  exact h₁

/-- A unit-slope speed row at the sample limits the initial acceleration
to the speed headroom. At speeds above the initial one, the same force
can only produce a smaller acceleration. Thus a hold shorter than one
second cannot close all the headroom, even between samples. -/
theorem hold_speed_strict (hp : 0 < p) (hq : 0 < q) {a b u : ℝ} (hΔ : b - a < 1)
    {x : ℝ → ℝ × ℝ} (hx : IsSolutionOn (A.system.closedLoop fun _ ↦ u) x (Icc a b))
    (hv : 0 < (x a).1) (hi : (x a).1 < A.speedLimit p q)
    (hu : 0 ≤ A.system.cbfValue (A.candidate p q) id (x a) u) :
    ∀ t ∈ Icc a b, (x t).1 < A.speedLimit p q := by
  let c := A.speedLimit p q - (x a).1
  let L := fun t ↦ (x a).1 + c * (t - a)
  let f := fun s ↦ (A.system.closedLoop (fun _ ↦ u) (s, x s)).1
  have hc : 0 < c := sub_pos.mpr hi
  have h₀ : A.acceleration (x a).1 u ≤ c := by
    have h := (A.candidate_row p q hv u).mp hu
    rw [A.candidate_eq hp hq] at h
    rw [acceleration, sub_div, sub_le_iff_le_add', ← mul_le_mul_iff_right₀ (ratio_pos hp hq),
      mul_add]
    exact h
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun t ↦ L t - (x t).1) (c - f s) (Icc a b) s := by
    have hL : HasDerivAt L c s := by
      simpa only [mul_one] using (((hasDerivAt_id' s).sub_const a).const_mul c).const_add (x a).1
    exact hL.hasDerivWithinAt.sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivWithinAt s (hx s hs))
  have hsign (s : ℝ) (hs : s ∈ Icc a b) (h : L s - (x s).1 < 0) : 0 ≤ c - f s := by
    have hs₀ : (x a).1 ≤ (x s).1 :=
      (le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr hs.1))).trans (sub_neg.mp h).le
    apply sub_nonneg.mpr
    unfold f
    rw [closedLoop, A.dynamics (x := x s) (hv.trans_le hs₀)]
    exact le_trans (div_le_div_of_nonneg_right
      (sub_le_sub_left (A.resistance_mono hv hs₀) u) A.mass_pos.le) h₀
  intro t ht
  have h := nonneg_of_deriv_nonneg_of_neg_on (by simp [L]) hd hsign t ht
  apply lt_of_le_of_lt (sub_nonneg.mp h)
  have hc' := mul_lt_mul_of_pos_left ((sub_le_sub ht.2 (le_refl a)).trans_lt hΔ) hc
  unfold L c at *
  linarith only [hc']

/-- Strict separation from the cap propagates to the entire stitched
execution. No continuous enforcement of the speed row is assumed here. -/
theorem held_speed_strict (hp : 0 < p) (hq : 0 < q) {τ : Schedule}
    {u : ℕ → ℝ} {x : ℕ → ℝ → ℝ × ℝ} (hx : IsHeldExecution τ A.system u x)
    (hτ : Tendsto τ.tick atTop atTop) (hΔ : ∀ n, τ.tick (n + 1) - τ.tick n < 1)
    (hi : (x 0 (τ.tick 0)).1 < A.speedLimit p q) (hv : ∀ n, 0 < (x n (τ.tick n)).1)
    (hu : ∀ n, A.Hard p q (x n (τ.tick n)) (u n)) :
    ∀ t ≥ τ.tick 0, (τ.stitch x t).1 < A.speedLimit p q := by
  exact hx.execution.safe_of_step (C := {y | y.1 < A.speedLimit p q})
    (τ.covers_of_tendsto hτ) hi fun i hi' ↦
      A.hold_speed_strict hp hq (hΔ i) (hx.execution.solution i) (hv i) hi'
        ((A.candidate_row _ _ (hv i) _).mpr (hu i).2.2)

/-- Resistance changes the acceleration, but not the equation for the gap. -/
theorem limiting_speed {a : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsSolutionFrom (A.system.closedLoop k) x a)
    (hs : ∀ t ≥ a, A.l₀ ≤ (x t).2)
    (hv : Tendsto (fun t ↦ (x t).1) atTop (𝓝 vd)) : vd ≤ A.vp := by
  let acc := fun z ↦ (A.system.closedLoop k z).1
  apply Examples.ACC.speed_limit_le_lead (lo := 0) (hi := 0) (k := acc) _ hs hv
  intro t ht
  have he : (Examples.ACC.sys A.vp 0 0).closedLoop acc (t, x t) =
      A.system.closedLoop k (t, x t) := by
    simp [Examples.ACC.sys, closedLoop, acc, system, rel]
  rw [he]
  exact hx t ht

private theorem gap_loss {a b m : ℝ} {k : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsSolutionOn (A.system.closedLoop k) x (Icc a b)) (hab : a ≤ b)
    (hm : ∀ t ∈ Icc a b, m ≤ (x t).1) :
    gap A.l₀ (x b) + (m - A.vp) * b ≤ gap A.l₀ (x a) + (m - A.vp) * a := by
  let w := fun t ↦ gap A.l₀ (x t) + (m - A.vp) * t
  let w' := fun t ↦ rel A.vp (x t) + (m - A.vp)
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt w (w' t) (Icc a b) t := by
    have hg := hasDerivWithinAt_output (b := gap A.l₀) hx ht
      (differentiableAt_snd.sub_const A.l₀)
    rw [A.lieF_gap, A.lieG_gap, zero_apply, add_zero] at hg
    have he := (hasDerivAt_id' t).const_mul (m - A.vp)
    rw [mul_one] at he
    exact hg.add he.hasDerivWithinAt
  have hmono : AntitoneOn w (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Icc a b)
      (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    dsimp only [w', rel]
    rw [add_comm, sub_add_sub_cancel, sub_nonpos]
    exact hm t (interior_subset ht)
  exact hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- The speed limit of a continuously observed held execution cannot exceed
the leader's speed. A lower distance bound is needed only at sample times.
Divergence of the clock precludes finite accumulation. -/
theorem held_limiting_speed {τ : Schedule} {u : ℕ → ℝ} {x : ℕ → ℝ → ℝ × ℝ}
    (hx : IsHeldExecution τ A.system u x) (hτ : Tendsto τ.tick atTop atTop)
    (hs : ∀ n, A.l₀ ≤ (τ.stitch x (τ.tick n)).2)
    (hv : Tendsto (fun t ↦ (τ.stitch x t).1) atTop (𝓝 vd)) : vd ≤ A.vp := by
  by_contra! h
  obtain ⟨m, hm, hmd⟩ := exists_between h
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hv.eventually_const_le hmd)
  obtain ⟨N, hN⟩ := (hτ.eventually (eventually_ge_atTop r)).exists
  let w := fun n ↦ gap A.l₀ (τ.stitch x (τ.tick n)) + (m - A.vp) * τ.tick n
  have hw (n : ℕ) (hn : N ≤ n) : w n ≤ w N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      apply le_trans _ ih
      exact A.gap_loss (hx.execution.solution_stitch n) (τ.strict n.lt_succ_self).le
        (fun t ht ↦ hr t ((hN.trans (τ.strict.monotone hn)).trans ht.1))
  obtain ⟨n, hn, ht⟩ := ((eventually_ge_atTop N).and
    (hτ.eventually (eventually_gt_atTop (w N / (m - A.vp))))).exists
  have hg : 0 ≤ gap A.l₀ (τ.stitch x (τ.tick n)) := sub_nonneg.mpr (hs n)
  exact ((le_add_of_nonneg_left hg).trans (hw n hn)).not_gt
    ((div_lt_iff₀' (sub_pos.mpr hm)).mp ht)

end

end Examples.ACCResistance.Model
