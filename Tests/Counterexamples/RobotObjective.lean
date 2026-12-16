module

import Examples.RobotCost
import Examples.RobotHold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counterexample 45. Three stage costs and the terminal penalty

All pointwise comparisons use the same robot inequalities. A neutral soft
row isolates the cost. A separate experiment compares two physically
admissible paths from rest, with zero initial force and a positive terminal
weight. Neither experiment assumes an unpublished feedback law.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle Examples.Robot

namespace RobotObjective

noncomputable section

def neutral : AffineConstraint Input := ⟨0, 0⟩

/-- A different initial force, one newton, for the stage-cost test only. -/
def trial (f : Input → ℝ) := integralQP 0 (initial, 1) neutral f

theorem trial_feasible (f : Input → ℝ) (ν : ℝ) (h : ν ∈ Icc (-2 : ℝ) 0) :
    (trial f).Feasible ((0, ν), 0) := by
  rw [trial, integral_iff 0 neutral f noncentral]
  simp only [printed, driftThree, driftTwo, driftN, omitted, rate, margin, initial_radius,
    initial_projection, show V initial = 0 by rfl, show yaw initial = 0 by rfl]
  norm_num [radiusBound, angularMax, speedMax, yawMax, forceMax, mass, neutral]
  repeat' first | constructor | linarith [h.1, h.2]

theorem frozen (ν : ℝ) (h : ν ∈ Icc (-2 : ℝ) 0) :
    (trial (rawEffort 1)).IsOptimal ((0, ν), 0) := by
  refine ⟨trial_feasible _ _ h, ?_⟩
  rintro ⟨⟨w, v⟩, d⟩ _
  change (0 : ℝ) ^ 2 + 1 ^ 2 + 1 * 0 ^ 2 ≤ w ^ 2 + 1 ^ 2 + 1 * d ^ 2
  linarith [sq_nonneg w, sq_nonneg d]

theorem rate_optimal : (trial rateEffort).IsOptimal ((0, 0), 0) := by
  refine ⟨trial_feasible _ _ (by norm_num), ?_⟩
  rintro ⟨⟨w, v⟩, d⟩ _
  change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 * 0 ^ 2 ≤ w ^ 2 + v ^ 2 + 1 * d ^ 2
  linarith [sq_nonneg w, sq_nonneg v, sq_nonneg d]

/-- The lower speed row forces ν ≥ −2. The exact segment cost is
minimized there, although the unconstrained force-rate minimizer is −15. -/
theorem integrated_optimal : (trial (holdEffort step 1)).IsOptimal ((0, -2), 0) := by
  refine ⟨trial_feasible _ _ (by norm_num), ?_⟩
  rintro ⟨⟨w, v⟩, d⟩ h
  rw [trial, integral_iff 0 neutral _ noncentral] at h
  have hv := h.2.2.2.2.1.1
  change 0 ≤ v / 1650 + (2 * (1 / 1650) + 0) at hv
  change holdEffort step 1 (0, -2) + 1 * 0 ^ 2 ≤ holdEffort step 1 (w, v) + 1 * d ^ 2
  unfold holdEffort step
  dsimp
  linarith [sq_nonneg w, sq_nonneg (v + 2), sq_nonneg d]

theorem different_minimizers :
    (trial (rawEffort 1)).IsOptimal ((0, 0), 0) ∧
    (trial (rawEffort 1)).IsOptimal ((0, -2), 0) ∧
    ¬ (trial rateEffort).IsOptimal ((0, -2), 0) ∧
    ¬ (trial (holdEffort step 1)).IsOptimal ((0, 0), 0) := by
  refine ⟨frozen _ (by norm_num), frozen _ (by norm_num), ?_, ?_⟩
  · intro h
    have hle := h.2 _ rate_optimal.1
    change rateEffort (0, -2) + 1 * 0 ^ 2 ≤ rateEffort (0, 0) + 1 * 0 ^ 2 at hle
    norm_num [rateEffort] at hle
  · intro h
    have hle := h.2 _ integrated_optimal.1
    change holdEffort step 1 (0, 0) + 1 * 0 ^ 2 ≤ holdEffort step 1 (0, -2) + 1 * 0 ^ 2 at hle
    norm_num [holdEffort, step] at hle

/-- Finite-horizon physical constraints including the running cost domain. -/
structure Admissible (x : ℝ → State) (u : ℝ → Input) : Prop where
  start : x 0 = initial
  solution : IsSolutionOn ((sys mass).closedLoop (fun p ↦ u p.1)) x (Icc 0 step)
  limits : ∀ t ∈ Icc 0 step, stateLimits (x t) ∧ inputLimits (u t) ∧ 0 ≤ margin radiusBound (x t)
  integrable : IntervalIntegrable (fun t ↦ (u t).1 ^ 2 + (u t).2 ^ 2) MeasureTheory.volume 0 step

def waitPath (_ : ℝ) := initial
def moving (t : ℝ) := (motion t).1

theorem waiting : Admissible waitPath (physical 0 (0, 0)) := by
  refine ⟨rfl, fun t _ ↦ ?_, fun t _ ↦ ?_, ?_⟩
  · rw [closedLoop, dynamics]
    simpa [physical, flow, V, yaw, waitPath, initial] using!
      (hasDerivAt_const t initial).hasDerivWithinAt (s := Icc 0 step)
  · refine ⟨initial_data.2.2.2.2.1, ?_, ?_⟩
    · norm_num [physical, inputLimits, angularMax, forceMax, mass]
    · rw [waitPath, margin, initial_radius]; norm_num [radiusBound]
  · unfold physical
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem advancing : Admissible moving (physical 0 heldInput) := by
  have eq : physical 0 heldInput = fun t ↦ (0, mass * t) := by
    funext t
    simp [physical, heldInput, mul_comm]
  refine ⟨congrArg Prod.fst motion_start, ?_, fun t ht ↦ ?_, ?_⟩
  · rw [eq]
    exact projected_solution
  · rw [eq]
    exact ⟨(motion_limits ht).1, (motion_limits ht).2.1,
      le_trans (by norm_num) (motion_clearance ht).2⟩
  · unfold physical
    exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem zero_optimal (t : ℝ) :
    (integralQP t initialAug neutral (holdEffort step 0)).IsOptimal ((0, 0), 0) := by
  constructor
  · rw [initialAug, integral_iff t neutral _ noncentral]
    simp only [printed, driftThree, driftTwo, driftN, omitted, rate, margin, initial_radius,
      initial_projection, show V initial = 0 by rfl, show yaw initial = 0 by rfl]
    norm_num [radiusBound, angularMax, speedMax, yawMax, forceMax, mass, neutral]
  · rintro ⟨⟨w, v⟩, d⟩ _
    change holdEffort step 0 (0, 0) + 1 * 0 ^ 2 ≤ holdEffort step 0 (w, v) + 1 * d ^ 2
    unfold holdEffort step
    dsimp
    linarith [sq_nonneg w, sq_nonneg v, sq_nonneg d]

/-- Even the exact running integral omits the terminal benefit of motion. -/
theorem terminal_reversal (p : ℝ) :
    bookCost p step moving (physical 0 heldInput) < bookCost p step waitPath (physical 0 (0, 0)) ↔
      2 * mass ^ 2 < p := by
  have ha : terminalDistance (moving step) = 60 - 1 / 6000 := by
    rw [terminalDistance, moving, motion_end.1]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [target]
  have hb : terminalDistance (waitPath step) = 60 := by
    rw [terminalDistance, waitPath, initial_data.1]
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num [target]
  rw [bookCost_hold, bookCost_hold, ha, hb]
  norm_num [heldInput, step, holdEffort, mass]
  constructor <;> intro h <;> linarith

theorem not_horizon_optimal {p : ℝ} (hp : 2 * mass ^ 2 < p) :
    ¬ ∀ x u, Admissible x u →
      bookCost p step waitPath (physical 0 (0, 0)) ≤ bookCost p step x u :=
  fun h ↦ (terminal_reversal p |>.mpr hp).not_ge (h _ _ advancing)

/-- A natural position-error candidate on the augmented state.
Its first derivative cannot initiate motion at rest. -/
def goal (y : Aug) : ℝ :=
  (X y.1 - 25) * (X y.1 - 25) + Y y.1 * Y y.1

theorem goal_eq (y : Aug) : goal y = terminalDistance y.1 ^ 2 := by
  rw [terminalDistance, Real.sq_sqrt (by positivity)]
  unfold goal position centre target
  dsimp
  ring

def request := (augmented mass).relaxedCLFRow goal 1 initialAug 0

theorem fixed_residual (u : Input) : request.linear u - request.bound = 3600 := by
  have did (x h : ℝ) : Along id x h h := ⟨differentiableAt_id, by simp⟩
  have dx : Along X initial (flow initial (initialAug.2 / mass) u.1)
      (V initial * Real.cos (angle initial)) := (did _ _).fst _ _
  have dy : Along Y initial (flow initial (initialAug.2 / mass) u.1)
      (V initial * Real.sin (angle initial)) := ((did _ _).fst _ _).snd _ _
  have dq := dx.sub (Along.const _ _ 25)
  have dg : Along goal initialAug (flow initial (initialAug.2 / mass) u.1, u.2) 0 :=
    (((dq.mul dq).add (dy.mul dy)).fst 0 u.2).changeRate (by simp [V, initial])
  rw [request, relaxedCLFRow_residual, clfValue, lieF, lieG,
    ContinuousLinearMap.comp_apply, ← map_add, augmented_dynamics,
    show initialAug.1 = initial by rfl, dg.eq]
  norm_num [goal, initialAug, initial, X, Y]

/-- Even a soft row built from the square of the actual terminal distance
leaves waiting optimal. We do not assume this candidate is a CLF. -/
theorem position_optimal (t : ℝ) :
    (integralQP t initialAug request (holdEffort step 0)).IsOptimal ((0, 0), 3600) := by
  constructor
  · have h := (zero_optimal t).1
    rw [initialAug, integral_iff t request _ noncentral, fixed_residual]
    rw [initialAug, integral_iff t neutral _ noncentral] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, le_rfl⟩
  · rintro ⟨⟨w, v⟩, d⟩ hd
    rw [initialAug, integral_iff t request _ noncentral, fixed_residual] at hd
    have hδ : 3600 ≤ d := hd.2.2.2.2.2
    change holdEffort step 0 (0, 0) + 1 * 3600 ^ 2 ≤ holdEffort step 0 (w, v) + 1 * d ^ 2
    unfold holdEffort step
    dsimp
    linarith [sq_nonneg w, sq_nonneg v, pow_le_pow_left₀ (by norm_num) hδ 2]

/-- One admissible rest trajectory, one admissible improvement and a
pointwise optimum using the position candidate at the resting trajectory. -/
theorem pointwise_vs_terminal {p : ℝ} (hp : 2 * mass ^ 2 < p) :
    Admissible waitPath (physical 0 (0, 0)) ∧ Admissible moving (physical 0 heldInput) ∧
    (∀ t ∈ Icc 0 step, (integralQP t (waitPath t, 0) request (holdEffort step 0)).IsOptimal
      ((0, 0), 3600)) ∧
    bookCost p step moving (physical 0 heldInput) < bookCost p step waitPath (physical 0 (0, 0)) :=
  ⟨waiting, advancing, fun t _ ↦ position_optimal t, (terminal_reversal p).mpr hp⟩

end

end RobotObjective
