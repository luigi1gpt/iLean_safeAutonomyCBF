module

public import Examples.Unicycle
public import ILeanSafeAutonomyCBF.Learning.Online
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.1.5. Robot and learned powers

The turning input is an angular velocity. The state has four coordinates.
Only the obstacle geometry is borrowed from the five-state unicycle.
The printed gains are treated as exact decimals. No simulation data are assumed.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning
open Examples.Unicycle (Along)
open scoped Topology

namespace Examples.RobotLearning

@[expose] public noncomputable section

abbrev State := ℝ × ℝ × ℝ × ℝ
abbrev Input := ℝ × ℝ

def speed (z : State) := z.2.2.2
def heading (z : State) := z.2.2.1
def initial : State := (5, 25, 0, 2)
def goal (ε : ℝ) : ℝ × ℝ := (45, 25 + ε)

/-- Equations (5.13) and (5.18). The speed bound is a state constraint. -/
def robot : ControlAffineSystem State Input where
  f := fun z ↦ (speed z * Real.cos (heading z), speed z * Real.sin (heading z), 0, 0)
  g := fun _ ↦ ContinuousLinearMap.prod 0 <| ContinuousLinearMap.prod 0 <|
    ContinuousLinearMap.id ℝ Input
  inputs := Icc (-0.2) 0.2 ×ˢ Icc (-0.5) 0.5
  closed_inputs := isClosed_Icc.prod isClosed_Icc
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    unfold speed heading
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def flow (z : State) (u : Input) : State :=
  (speed z * Real.cos (heading z), speed z * Real.sin (heading z), u)

theorem dynamics (z : State) (u : Input) : robot.f z + robot.g z u = flow z u := by
  simp [robot, flow]

/-- Equation (5.14), with the specified weight one and squared terminal distance. -/
def cost (ε T : ℝ) (x : ℝ → State) (u : ℝ → Input) : ℝ :=
  (∫ t in (0 : ℝ)..T, (u t).1 ^ 2 + (u t).2 ^ 2) +
    (((x T).1 - (goal ε).1) ^ 2 + ((x T).2.1 - (goal ε).2) ^ 2)

/-- Exact matching of the two references in (5.15), on the chart to the left of the goal. -/
def tracks (ε v₀ : ℝ) (z : State) : Prop :=
  z.1 < (goal ε).1 ∧ heading z = Real.arctan (((goal ε).2 - z.2.1) / ((goal ε).1 - z.1)) ∧
  0 < v₀ ∧ speed z = v₀

/-- Freeze the yaw input to reuse the distance derivatives from Chapter 3. -/
def geo (w : ℝ) (z : State) : Unicycle.State :=
  (z.1 - 32, z.2.1 - 25, speed z, heading z, w)

/-- Signed clearance in (5.16) for the training obstacle and safety radius 7. -/
def clearance (z : State) : ℝ := Unicycle.margin 7 (geo 0 z)

def inBounds (z : State) : Prop := 0 ≤ clearance z ∧ speed z ∈ Icc 0 2

theorem clearance_iff (z : State) :
    0 ≤ clearance z ↔ 7 ≤ Real.sqrt ((z.1 - 32) ^ 2 + (z.2.1 - 25) ^ 2) := by
  simp only [clearance, Unicycle.margin, sub_nonneg, Unicycle.radius, Unicycle.X,
    Unicycle.Y, geo, sq]

/-- A one-second calibration on the symmetry axis, with ε = 0 and zero effort. -/
def straight (t : ℝ) : State := (5 + 2 * t, 25, 0, 2)

theorem zero_input : (0 : Input) ∈ robot.inputs := by
  constructor <;> norm_num

theorem straight_calibration :
    straight 0 = initial ∧ (0 : Input) ∈ robot.inputs ∧
    IsSolutionOn (robot.closedLoop (fun _ ↦ 0)) straight (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, inBounds (straight t) ∧ tracks 0 2 (straight t)) ∧
    cost 0 1 straight (fun _ ↦ 0) = 38 ^ 2 := by
  refine ⟨by simp [straight, initial], zero_input, ?_, ?_, ?_⟩
  · intro t _
    have hd := (((hasDerivAt_id' t).const_mul 2).const_add 5).prodMk
      (hasDerivAt_const t ((25, 0, 2) : ℝ × ℝ × ℝ))
    rw [closedLoop, dynamics]
    simpa [flow, speed, heading, straight] using!
      hd.hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    refine ⟨⟨(clearance_iff _).mpr ?_, by norm_num [speed, straight]⟩, ?_⟩
    · simp only [straight, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero,
        Real.sqrt_sq_eq_abs]
      exact le_trans (by linarith [ht.2]) (neg_le_abs _)
    · norm_num [tracks, goal, heading, straight, speed]
      linarith [ht.2]
  · norm_num [cost, straight, goal]

private theorem pullback {z : State} {u : Input} {f : Unicycle.State → ℝ} {d : ℝ}
    (h : Along f (geo u.1 z) (Unicycle.flow (geo u.1 z) u.2 0) d) :
    Along (fun y ↦ f (geo u.1 y)) z (flow z u) d := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hg := (h₁.sub_const 32).prodMk (((h₂.fst).sub_const 25).prodMk
    (h₂.snd.snd.prodMk (h₂.snd.fst.prodMk (hasFDerivAt_const u.1 z))))
  have hc := h.diff.hasFDerivAt.comp z hg
  refine ⟨hc.differentiableAt, ?_⟩
  erw [hc.fderiv]
  exact h.eq

def rate (z : State) := Unicycle.rate (geo 0 z)

private theorem clearance_along {z : State} (hr : Unicycle.radius (geo 0 z) ≠ 0) (u : Input) :
    Along clearance z (flow z u) (rate z) :=
  pullback (u := u) (z := z) (Unicycle.margin_along 7
    (z := geo u.1 z) hr u.2 0)

private theorem rate_along {z : State} (hr : Unicycle.radius (geo 0 z) ≠ 0) (u : Input) :
    Along rate z (flow z u) (Unicycle.driftTwo (geo u.1 z) + u.2 * Unicycle.N (geo 0 z)) :=
  pullback (u := u) (z := z) (Unicycle.rate_along (z := geo u.1 z) hr u.2 0)

/-! ### The four learned parameters on p. 63 -/

abbrev Params := ℝ × ℝ × ℝ × ℝ

def trained : Params := (0.7426, 1.9745, 1.9148, 0.7024)

def sampled (y : Params) : Prop :=
  y.1 ∈ Ioc 0 3 ∧ y.2.1 ∈ Ioc 0 3 ∧ y.2.2.1 ∈ Ioc 0 2 ∧ y.2.2.2 ∈ Ioc 0 2

theorem sample_domain : sampled trained ∧ 1 ≤ trained.2.2.1 ∧ trained.2.2.2 < 1 := by
  norm_num [sampled, trained]

/-- The degree-seven kernel in (5.19), with the four coordinates ordered p₁,p₂,q₁,q₂. -/
def kernel (y z : Params) : ℝ :=
  (0.8 + 0.5 * (y.1 * z.1 + y.2.1 * z.2.1 + y.2.2.1 * z.2.2.1 + y.2.2.2 * z.2.2.2)) ^ 7

theorem kernel_smooth (z : Params) : ContDiff ℝ 1 (fun y ↦ kernel y z) := by
  unfold kernel
  fun_prop

def gains (i : ℕ) : ℝ → ℝ :=
  powerGain (if i = 0 then trained.1 else trained.2.1)
    (if i = 0 then trained.2.2.1 else trained.2.2.2)

/-- A fractional power has unbounded right secants at zero. -/
theorem sublinear_not_lipschitz {p q d : ℝ} (hp : 0 < p) (hq : q ∈ Ioo 0 1)
    (hd : 0 < d) (L : NNReal) : ¬ LipschitzOnWith L (powerGain p q) (Ico 0 d) := by
  intro h
  have hpow := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hq.2)
  have hright : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hleft : ∀ᶠ x : ℝ in 𝓝[>] 0, x < d :=
    nhdsWithin_le_nhds (gt_mem_nhds hd)
  obtain ⟨x, hbig, hx, hxd⟩ := ((hpow.eventually (eventually_gt_atTop ((L : ℝ) / p))).and
    (hright.and hleft)).exists
  change (L : ℝ) / p < x ^ (q - 1) at hbig
  change 0 < x at hx
  have hs := h.dist_le_mul x ⟨hx.le, hxd⟩ 0 ⟨le_rfl, hd⟩
  rw [powerGain_of_nonneg hx.le, powerGain_of_nonneg le_rfl, Real.zero_rpow hq.1.ne',
    mul_zero, Real.dist_eq, sub_zero, abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hx q)),
    Real.dist_eq, sub_zero, abs_of_pos hx] at hs
  have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hp).mp hbig) hx
  rw [mul_right_comm (x ^ (q - 1)), ← Real.rpow_add_one hx.ne', sub_add_cancel,
    mul_comm _ p] at hlt
  exact hs.not_gt hlt

/-- A positive lower bound on the actual power argument removes the singularity. -/
theorem away_from_zero {p q δ M : ℝ} (hδ : 0 < δ) :
    ∃ L, LipschitzOnWith L (powerGain p q) (Icc δ M) := by
  have hc : ContDiffOn ℝ 1 (fun x : ℝ ↦ p * x ^ q) (Icc δ M) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne
      (fun _ hx ↦ (hδ.trans_le hx.1).ne'))
  obtain ⟨L, hL⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [powerGain_of_nonneg (hδ.le.trans hx.1), powerGain_of_nonneg (hδ.le.trans hy.1)]
  exact hL.dist_le_mul x hx y hy

theorem learned_regularity (d : ℝ) (hd : 0 < d) :
    IsClassK (gains 0) d ∧ ¬ IsClassK (gains 1) d := by
  refine ⟨powerGain_isClassK (by norm_num [trained]) sample_domain.2.1 hd, ?_⟩
  intro h
  obtain ⟨L, hl⟩ := h.2.lipschitz
  exact sublinear_not_lipschitz (p := trained.2.1) (q := trained.2.2.2)
    (by norm_num [trained]) (by norm_num [trained]) hd L hl

/-! ### A direct evaluation of the recursive obstacle constraint -/

def barrier (p : ℝ × State) : ℝ := clearance p.2

theorem first_level {z : State} (hr : Unicycle.radius (geo 0 z) ≠ 0) (t : ℝ) :
    robot.hocbfPsi barrier gains 1 (t, z) = rate z + gains 0 (clearance z) := by
  have h := (clearance_along hr 0).snd t (1 : ℝ)
  exact congrArg (· + gains 0 (clearance z)) h.eq

private theorem first_along {z : State} (hc : 0 < clearance z) (t : ℝ) (u : Input) :
    Along (robot.hocbfPsi barrier gains 1) (t, z) (1, flow z u)
      (Unicycle.driftTwo (geo u.1 z) + u.2 * Unicycle.N (geo 0 z) +
        trained.1 * (trained.2.2.1 * clearance z ^ (trained.2.2.1 - 1) * rate z)) := by
  have pos {y : State} (h : 0 < clearance y) : Unicycle.radius (geo 0 y) ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 7) (sub_pos.mp h))
  have hb := clearance_along (pos hc) u
  have hp := hb.diff.hasFDerivAt.rpow_const (p := trained.2.2.1) (.inl hc.ne')
  have hw : Along (fun y ↦ clearance y ^ trained.2.2.1) z (flow z u)
      (trained.2.2.1 * clearance z ^ (trained.2.2.1 - 1) * rate z) :=
    ⟨hp.differentiableAt, by rw [hp.fderiv]; simp [hb.eq]⟩
  have h := ((rate_along (pos hc) u).add ((Along.const _ _ trained.1).mul hw)).snd t (1 : ℝ)
  have cont : Continuous (fun p : ℝ × State ↦ clearance p.2) := by
    unfold clearance Unicycle.margin
    apply Continuous.sub _ continuous_const
    exact Unicycle.radius_continuous.comp (by unfold geo speed heading; fun_prop)
  have he : robot.hocbfPsi barrier gains 1 =ᶠ[𝓝 (t, z)]
      fun p ↦ rate p.2 + trained.1 * clearance p.2 ^ trained.2.2.1 := by
    filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hc)] with p hpos
    exact (first_level (pos hpos) _).trans (congrArg (rate p.2 + ·)
      (powerGain_of_nonneg (le_of_lt hpos)))
  refine ⟨he.differentiableAt_iff.mpr h.diff, ?_⟩
  rw [he.fderiv_eq, h.eq, zero_mul, zero_add]

theorem full_row {z : State} (hc : 0 < clearance z) (t : ℝ) (u : Input) :
    robot.hocbfValue barrier gains 2 (t, z) u =
      Unicycle.driftTwo (geo u.1 z) + u.2 * Unicycle.N (geo 0 z) +
        trained.1 * (trained.2.2.1 * clearance z ^ (trained.2.2.1 - 1) * rate z) +
        gains 1 (robot.hocbfPsi barrier gains 1 (t, z)) := by
  have h := first_along hc t u
  have he := totalDerivative_closedLoop (S := robot) (fun _ ↦ u) h.diff
  rw [totalDerivative, closedLoop, dynamics] at he
  let b := robot.hocbfPsi barrier gains 1
  change totalDerivative robot.timeDrift b (t, z) + gains 1 (b (t, z)) +
    robot.timeLieG b (t, z) u = _
  rw [add_right_comm, ← he, h.eq]

/-! ### Counterexample 86 and the stationary comparison -/

/-- A one-obstacle SP1 with a free CLF slack. We leave the effort and CLF
arbitrary, as they cannot repair an infeasible hard row. The slack weight
one is a choice for this test, independent of the terminal weight. -/
def online (z : State) (V : State → ℝ) (C : ℝ → ℝ) : Online Params State Input Unit where
  S := robot
  τ := SampledData.Schedule.periodic 0 0.1 (by norm_num)
  steps := 1
  initial := z
  b := fun _ ↦ barrier
  Family := Unit
  kind := id
  order := fun _ ↦ 2
  scale := fun y _ i ↦ if i = 0 then y.1 else y.2.1
  exponent := fun y _ i ↦ if i = 0 then y.2.2.1 else y.2.2.2
  V := V
  rate := 10
  C := C
  weight := 1
  weight_nonneg := zero_le_one

theorem trained_outside_formula (z : State) (V : State → ℝ) (C : ℝ → ℝ) :
    ¬ (online z V C).Valid trained := fun h ↦
  sample_domain.2.2.not_ge (h () 1 (by change 1 < 2; decide)).2

/-- A chosen state on the left of the training obstacle, independent of the
published initial position. The robot is one metre outside the safety circle. -/
def approach (v : ℝ) : State := (24, 25, 0, v)

theorem approach_geometry (v w : ℝ) :
    Unicycle.radius (geo w (approach v)) = 8 ∧ Unicycle.N (geo w (approach v)) = -1 ∧
    Unicycle.driftTwo (geo w (approach v)) = 0 ∧ clearance (approach v) = 1 ∧
    rate (approach v) = -v := by
  have hr : Unicycle.radius (geo w (approach v)) = 8 := by
    norm_num [geo, approach, Unicycle.radius, Unicycle.X, Unicycle.Y, Real.sqrt_eq_iff_eq_sq]
  have hn : Unicycle.N (geo w (approach v)) = -1 := by
    rw [Unicycle.N, hr]
    norm_num [geo, approach, Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle, heading]
  have hk : Unicycle.K (geo w (approach v)) = 0 := by
    rw [Unicycle.K, hr]
    norm_num [geo, approach, Unicycle.Q, Unicycle.X, Unicycle.Y, Unicycle.angle, heading]
  refine ⟨hr, hn, ?_, ?_, ?_⟩
  · norm_num [Unicycle.driftTwo, Unicycle.driftN, Unicycle.H, hn, hk]
  · change Unicycle.radius (geo w (approach v)) - 7 = 1
    norm_num [hr]
  · change v * Unicycle.N (geo w (approach v)) = -v
    rw [hn, mul_neg_one]

theorem approach_first (v t : ℝ) :
    robot.hocbfPsi barrier gains 1 (t, approach v) = -v + trained.1 := by
  obtain ⟨hr, _, _, hc, hd⟩ := approach_geometry v 0
  rw [first_level (by norm_num [hr]), hc, hd]
  change -v + powerGain trained.1 trained.2.2.1 1 = _
  rw [powerGain_of_nonneg zero_le_one, Real.one_rpow, mul_one]

theorem approach_row (v t : ℝ) (u : Input) :
    robot.hocbfValue barrier gains 2 (t, approach v) u =
      -u.2 - trained.1 * trained.2.2.1 * v + gains 1 (-v + trained.1) := by
  obtain ⟨_, _, hd, hc, hv⟩ := approach_geometry v u.1
  have hn := (approach_geometry v 0).2.1
  rw [full_row (by norm_num [hc]), hd, hn, hc, hv, Real.one_rpow, approach_first]
  ring

theorem boundary_row (t : ℝ) (u : Input) :
    robot.hocbfValue barrier gains 2 (t, approach trained.1) u =
      -u.2 - trained.2.2.1 * trained.1 ^ 2 := by
  have hg : gains 1 0 = 0 := by
    change powerGain trained.2.1 trained.2.2.2 0 = 0
    rw [powerGain_of_nonneg le_rfl, Real.zero_rpow (by norm_num [trained]), mul_zero]
  rw [approach_row, neg_add_cancel, hg]
  ring

/-- A positive distance and even all initial levels do not ensure SP1 feasibility. -/
theorem learned_boundary (V : State → ℝ) (C : ℝ → ℝ) (t : ℝ) :
    inBounds (approach trained.1) ∧ clearance (approach trained.1) = 1 ∧
    robot.hocbfPsi barrier gains 1 (t, approach trained.1) = 0 ∧
    (online (approach trained.1) V C).InitialOK trained ∧
    ¬ ((online (approach trained.1) V C).problem trained (t, approach trained.1)).IsFeasible := by
  have hc := (approach_geometry trained.1 0).2.2.2.1
  refine ⟨⟨by norm_num [hc], by norm_num [speed, approach, trained]⟩, hc,
    by rw [approach_first, neg_add_cancel], ?_, ?_⟩
  · intro j
    refine ⟨by change 0 < 2; decide, ?_⟩
    apply mem_hocbfRegion_iff.mpr
    intro i hi
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change 0 ≤ clearance (approach trained.1)
      norm_num [hc]
    · change 0 ≤ robot.hocbfPsi barrier gains 1 (_, approach trained.1)
      rw [approach_first, neg_add_cancel]
  · rw [Online.isFeasible_iff]
    rintro ⟨u, hu, h⟩
    have hrow : 0 ≤ robot.hocbfValue barrier gains 2 (t, approach trained.1) u := h ()
    have hlo : -0.5 ≤ u.2 := hu.2.1
    rw [boundary_row, trained] at hrow
    norm_num at hrow
    linarith

/-- The same parameter vector passes the hard row at the same location at rest. -/
theorem stationary_feasible (V : State → ℝ) (C : ℝ → ℝ) (t : ℝ) :
    ((online (approach 0) V C).problem trained (t, approach 0)).IsFeasible := by
  refine Online.isFeasible_iff.mpr ⟨0, zero_input, fun _ ↦ ?_⟩
  change 0 ≤ robot.hocbfValue barrier gains 2 (t, approach 0) 0
  rw [approach_row, neg_zero, zero_add, mul_zero, sub_zero]
  change 0 ≤ -(0 : ℝ) + powerGain trained.2.1 trained.2.2.2 trained.1
  rw [neg_zero, zero_add, powerGain_of_nonneg (by norm_num [trained])]
  exact mul_nonneg (by norm_num [trained]) (Real.rpow_nonneg (by norm_num [trained]) _)

/-- The very first sampled problem rules out a replay from this chosen state. -/
theorem no_replay (V : State → ℝ) (C : ℝ → ℝ) :
    ¬ (online (approach trained.1) V C).Feasible trained := by
  let O := online (approach trained.1) V C
  rintro ⟨r, hr⟩
  have hf := hr.optimal 0 (by change 0 < 1; decide)
  rw [hr.start] at hf
  exact (learned_boundary V C (O.τ.tick 0)).2.2.2.2 ⟨_, hf.1⟩

/-! ### A separate check at the book's training initial state -/

private theorem rpow_lower {x b q : ℝ} {n m : ℕ} (hx : 1 ≤ x) (hb : 0 ≤ b) (hn : n ≠ 0)
    (hc : b ^ n ≤ x ^ m) (hq : (m : ℝ) ≤ q * n) : b ≤ x ^ q := by
  have hx' := zero_le_one.trans hx
  apply (pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hx' _) hn).mp
  rw [← Real.rpow_mul_natCast hx']
  exact hc.trans (by rw [← Real.rpow_natCast x m]; exact Real.rpow_le_rpow_of_exponent_le hx hq)

/-- The bounds are rational, certified by integer powers. No decimal
approximation of a real power is used. -/
theorem training_row (t : ℝ) :
    clearance initial = 20 ∧ 145 ≤ robot.hocbfPsi barrier gains 1 (t, initial) ∧
    0 < robot.hocbfValue barrier gains 2 (t, initial) 0 := by
  have hr : Unicycle.radius (geo 0 initial) = 27 := by
    norm_num [geo, initial, Unicycle.radius, Unicycle.X, Unicycle.Y, Real.sqrt_eq_iff_eq_sq]
  have hn : Unicycle.N (geo 0 initial) = -1 := by
    rw [Unicycle.N, hr]
    norm_num [geo, initial, Unicycle.P, Unicycle.X, Unicycle.Y, Unicycle.angle, heading]
  have hd : Unicycle.driftTwo (geo 0 initial) = 0 := by
    have hy : Unicycle.yaw (geo 0 initial) = 0 := rfl
    norm_num [Unicycle.driftTwo, Unicycle.driftN, Unicycle.H, hn, hy]
  have hc : clearance initial = 20 := by norm_num [clearance, Unicycle.margin, hr]
  have hv : rate initial = -2 := by
    change 2 * Unicycle.N (geo 0 initial) = -2
    rw [hn, mul_neg_one]
  have h₁ : 200 ≤ (20 : ℝ) ^ trained.2.2.1 :=
    rpow_lower (n := 5) (m := 9) (by norm_num) (by norm_num) (by decide)
      (by norm_num) (by norm_num [trained])
  have hψ : 145 ≤ robot.hocbfPsi barrier gains 1 (t, initial) := by
    rw [first_level (by norm_num [hr]), hv, hc]
    change 145 ≤ -2 + powerGain trained.1 trained.2.2.1 20
    rw [powerGain_of_nonneg (by norm_num)]
    change 145 ≤ -2 + 0.7426 * (20 : ℝ) ^ trained.2.2.1
    linarith
  have h₂ : 30 ≤ (robot.hocbfPsi barrier gains 1 (t, initial)) ^ trained.2.2.2 :=
    le_trans (rpow_lower (x := 145) (n := 10) (m := 7) (q := trained.2.2.2)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num [trained]))
      (Real.rpow_le_rpow (by norm_num) hψ (by norm_num [trained]))
  have h₃ : (20 : ℝ) ^ (trained.2.2.1 - 1) ≤ 20 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [trained] :
      trained.2.2.1 - 1 ≤ 1)) (Real.rpow_one _).le
  refine ⟨hc, hψ, ?_⟩
  rw [full_row (by norm_num [hc]), hc, hv, hn]
  change 0 < Unicycle.driftTwo (geo 0 initial) + (0 : ℝ) * (-1) +
    0.7426 * (1.9148 * (20 : ℝ) ^ (trained.2.2.1 - 1) * (-2)) +
    powerGain trained.2.1 trained.2.2.2 (robot.hocbfPsi barrier gains 1 (t, initial))
  rw [hd, powerGain_of_nonneg (by linarith : 0 ≤ robot.hocbfPsi barrier gains 1 (t, initial)),
    show trained.2.1 = 1.9745 by rfl]
  linarith

/-- The training state's first solve admits a witness for every soft tracking
row. This conclusion concerns one sample only. -/
theorem training_feasible (V : State → ℝ) (C : ℝ → ℝ) (t : ℝ) :
    ((online initial V C).problem trained (t, initial)).IsFeasible :=
  Online.isFeasible_iff.mpr ⟨0, zero_input, fun _ ↦ (training_row t).2.2.le⟩

end
end Examples.RobotLearning
