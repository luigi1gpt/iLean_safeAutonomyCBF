module

public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry
public import ILeanSafeAutonomyCBF.Synthesis.HeldSafety
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.style.header false

/-!
# Online evaluation of learned HOCBF parameters (§5.1, SP1)

Each obstacle has its own output. Obstacles of the same type share the
parameters of (5.4). Every sample uses one common decision for all rows.
A finite trial records the actual solution between samples, including the
state at the final time, without requiring another decision there.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.SampledData

namespace SafeAutonomyCBF.Learning

/-- Equation (5.4) on nonnegative levels, with an explicit odd extension.
This avoids using the convention for real powers of negative numbers. -/
def powerGain (p q s : ℝ) : ℝ :=
  if 0 ≤ s then p * s ^ q else -(p * (-s) ^ q)

variable {p q s d : ℝ}

/-- On the domain used by the book no extension is needed. -/
theorem powerGain_of_nonneg (hs : 0 ≤ s) : powerGain p q s = p * s ^ q :=
  ite_eq_left hs

/-- Derivative on the closed half-line, including the right derivative at zero. -/
theorem powerGain_hasDerivWithinAt (hq : 1 ≤ q) (hs : 0 ≤ s) :
    HasDerivWithinAt (powerGain p q) (p * (q * s ^ (q - 1))) (Ici 0) s :=
  ((Real.hasDerivAt_rpow_const (x := s) (.inr hq)).const_mul p).hasDerivWithinAt.congr
    (fun _ hx ↦ powerGain_of_nonneg hx) (powerGain_of_nonneg hs)

/-- The assumptions of (5.4) give class K on every bounded positive interval.
The Lipschitz bound depends on its radius. -/
theorem powerGain_isClassK (hp : 0 < p) (hq : 1 ≤ q) (hd : 0 < d) :
    IsClassK (powerGain p q) d := by
  have hq' := zero_lt_one.trans_le hq
  refine ⟨hd, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨⟨p * (q * d ^ (q - 1)), mul_nonneg hp.le
      (mul_nonneg hq'.le (Real.rpow_nonneg hd.le _))⟩, ?_⟩
    apply (convex_Ico (0 : ℝ) d).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x ↦ p * (q * x ^ (q - 1)))
    · exact fun _ hx ↦ (powerGain_hasDerivWithinAt hq hx.1).mono Ico_subset_Ici_self
    · intro x hx
      change ‖p * (q * x ^ (q - 1))‖ ≤ p * (q * d ^ (q - 1))
      rw [Real.norm_of_nonneg (mul_nonneg hp.le (mul_nonneg hq'.le (Real.rpow_nonneg hx.1 _)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.1 hx.2.le (sub_nonneg.mpr hq)) hq'.le) hp.le
  · intro x hx y hy hxy
    rw [powerGain_of_nonneg hx.1, powerGain_of_nonneg hy.1]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1 hxy hq') hp
  · rw [powerGain_of_nonneg le_rfl, Real.zero_rpow hq'.ne', mul_zero]

/-- A candidate trace. Only decisions with index below the horizon and
states on the closed horizon are read. -/
structure Trial (E U : Type*) where
  x : ℝ → E
  z : ℕ → U × ℝ

/-- SP1 data. The clock of §5.1.2 is `Schedule.periodic 0 Δ hΔ`. A family
identifier specifies the shared order and powers. Indices start at zero.
Use `b := fun j y ↦ bⱼ y.2` for the autonomous outputs of (5.1). -/
structure Online (P E U J : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  S : ControlAffineSystem E U
  τ : Schedule
  steps : ℕ
  initial : E
  b : J → ℝ × E → ℝ
  Family : Type
  kind : J → Family
  order : Family → ℕ
  scale : P → Family → ℕ → ℝ
  exponent : P → Family → ℕ → ℝ
  V : E → ℝ
  rate : ℝ
  C : ℝ → ℝ
  weight : ℝ
  weight_nonneg : 0 ≤ weight

namespace Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- The domain in (5.4), kept separate because §5.1.5 also tests smaller exponents. -/
def Valid (θ : P) : Prop :=
  ∀ k i, i < O.order k → 0 < O.scale θ k i ∧ 1 ≤ O.exponent θ k i

/-- Reuse one parameter pair per type and level. -/
def gain (θ : P) (j : J) (i : ℕ) : ℝ → ℝ :=
  powerGain (O.scale θ (O.kind j) i) (O.exponent θ (O.kind j) i)

/-- The last HOCBF residual, with sign as in (5.3). -/
def value (θ : P) (j : J) (y : ℝ × E) (u : U) : ℝ :=
  O.S.hocbfValue (O.b j) (O.gain θ j) (O.order (O.kind j)) y u

/-- One point problem (5.3). The CLF has free scalar slack. -/
def problem (θ : P) (y : ℝ × E) : PointProblem U :=
  BarrierQP.problem O.S.inputs
    (fun j ↦ O.S.hocbfRow (O.b j) (O.gain θ j) (O.order (O.kind j)) y)
    (O.S.relaxedCLFRow O.V O.rate y.2 0) (fun u ↦ O.C ‖u‖) O.weight O.weight_nonneg

/-- Algorithm 1, step 2. All levels strictly below the final row must start nonnegative. -/
def InitialOK (θ : P) : Prop :=
  ∀ j, 0 < O.order (O.kind j) ∧
    O.initial ∈ O.S.hocbfRegion (O.b j) (O.gain θ j) (O.order (O.kind j)) (O.τ.tick 0)

/-- The physical input on the executed half-open horizon. -/
def hold (r : Trial E U) : ℝ → U :=
  O.τ.hold fun n ↦ (r.z n).1

/-- One replay of SP1. A single state function enforces the matching of all endpoints.
At an update the old and new derivatives are taken on their respective sides. -/
structure Solves (θ : P) (r : Trial E U) : Prop where
  screened : O.InitialOK θ
  start : r.x (O.τ.tick 0) = O.initial
  optimal : ∀ n < O.steps, (O.problem θ (O.τ.tick n, r.x (O.τ.tick n))).IsOptimal (r.z n)
  ode : ∀ n < O.steps, IsSolutionOn (O.S.closedLoop (fun _ ↦ (r.z n).1)) r.x
    (Icc (O.τ.tick n) (O.τ.tick (n + 1)))

/-- Existence of a complete optimal replay, allowing for different minimizer choices. -/
def Feasible (θ : P) : Prop := ∃ r, O.Solves θ r

/-- Continuous state constraints (5.1), including the final state. -/
def Safe (r : Trial E U) : Prop :=
  ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps), ∀ j, 0 ≤ O.b j (t, r.x t)

/-- A separate endpoint test, e.g. arrival in a tolerance region at the stopping time. -/
def Reaches (r : Trial E U) (target : Set E) : Prop :=
  r.x (O.τ.tick O.steps) ∈ target

variable {O} {θ : P} {r : Trial E U} {j : J} {y : ℝ × E} {z : U × ℝ}

/-- The recursion (5.4) along the drift whenever the base of the power is nonnegative. -/
theorem psi_step {i : ℕ} (hi : 0 ≤ O.S.hocbfPsi (O.b j) (O.gain θ j) i y) :
    O.S.hocbfPsi (O.b j) (O.gain θ j) (i + 1) y =
      totalDerivative O.S.timeDrift (O.S.hocbfPsi (O.b j) (O.gain θ j) i) y +
      O.scale θ (O.kind j) i *
        (O.S.hocbfPsi (O.b j) (O.gain θ j) i y) ^ O.exponent θ (O.kind j) i :=
  congrArg (_ + ·) (powerGain_of_nonneg hi)

/-- Equation (5.3) is a QP for a quadratic effort and a finite box description. -/
theorem isQP_box {ι : Type*} [FiniteDimensional ℝ U] [Finite J] [Finite ι]
    (box : InputBox U ι) (hd : O.S.inputs = box.inputs)
    (hc : IsQuadraticObjective (fun u : U ↦ O.C ‖u‖)) :
    (O.problem θ y).IsQuadraticProgram ((ι × Bool) ⊕ Option J) :=
  BarrierQP.isQP_box box hd hc

/-- All constraints use one common pair. -/
theorem feasible_iff :
    (O.problem θ y).Feasible z ↔ z.1 ∈ O.S.inputs ∧
      (∀ j, 0 ≤ O.value θ j y z.1) ∧ O.S.clfValue O.V O.rate y.2 z.1 ≤ z.2 := by
  simp only [problem, BarrierQP.feasible_iff, ControlAffineSystem.mem_hocbfRow_iff,
    ControlAffineSystem.relaxedCLFRow_residual, value]

/-- A feasible sample is equivalent to a single admissible control satisfying every HOCBF. -/
theorem isFeasible_iff :
    (O.problem θ y).IsFeasible ↔ ∃ u ∈ O.S.inputs, ∀ j, 0 ≤ O.value θ j y u := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hu, hv, _⟩ := feasible_iff.mp hz
    exact ⟨z.1, hu, hv⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨(u, O.S.clfValue O.V O.rate y.2 u), feasible_iff.mpr ⟨hu, hv, le_rfl⟩⟩

/-- On a compact input set with continuous effort, feasibility also gives attainment. -/
theorem hasOptimum_iff (hd : IsCompact O.S.inputs) (hc : Continuous O.C) :
    (O.problem θ y).HasOptimum ↔ ∃ u ∈ O.S.inputs, ∀ j, 0 ≤ O.value θ j y u := by
  rw [← isFeasible_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.1⟩, fun hf ↦
    BarrierQP.hasOptimum hd hf (hc.comp continuous_norm)⟩

/-- A threshold on a classifier or a low score is unnecessary to extract these
witnesses once a replay has actually passed. -/
theorem Solves.sample (hr : O.Solves θ r) {n : ℕ} (hn : n < O.steps) :
    (r.z n).1 ∈ O.S.inputs ∧
    (∀ j, 0 ≤ O.value θ j (O.τ.tick n, r.x (O.τ.tick n)) (r.z n).1) ∧
    O.S.clfValue O.V O.rate (r.x (O.τ.tick n)) (r.z n).1 ≤ (r.z n).2 :=
  feasible_iff.mp (hr.optimal n hn).1

/-- Require regularity and the absence of lower input terms only along the
actual finite replay. The scale test allows separate study of exponents below one. -/
structure Regular (O : Online P E U J) (θ : P) (r : Trial E U) : Prop where
  scale : ∀ j i, i < O.order (O.kind j) → 0 ≤ O.scale θ (O.kind j) i
  diff : ∀ j i, i < O.order (O.kind j) → ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
    DifferentiableAt ℝ (O.S.hocbfPsi (O.b j) (O.gain θ j) i) (t, r.x t)
  lower : ∀ j i, i + 1 < O.order (O.kind j) → ∀ t ∈ Icc (O.τ.tick 0) (O.τ.tick O.steps),
    O.S.timeLieG (O.S.hocbfPsi (O.b j) (O.gain θ j) i) (t, r.x t) = 0

/-- The rows evaluated with the *held* inputs suffice throughout the horizon.
No condition on a subsequent time step or derivative through a switch is needed. -/
theorem Solves.safe_of_rows (hr : O.Solves θ r) (hreg : O.Regular θ r)
    (hrows : ∀ n < O.steps, ∀ j, ∀ t ∈ Icc (O.τ.tick n) (O.τ.tick (n + 1)),
      0 ≤ O.value θ j (t, r.x t) (r.z n).1) :
    O.Safe r := by
  intro t ht j
  let C := O.S.hocbfRegion (O.b j) (O.gain θ j) (O.order (O.kind j))
  have h0 : r.x (O.τ.tick 0) ∈ C (O.τ.tick 0) := hr.start.symm ▸ (hr.screened j).2
  have hs (n : ℕ) (hn : n ≤ O.steps) :
      ∀ s ∈ Icc (O.τ.tick 0) (O.τ.tick n), r.x s ∈ C s := by
    induction n with
    | zero =>
      intro s h
      rw [Icc_self, mem_singleton_iff] at h
      exact h.symm ▸ h0
    | succ n ih =>
      have hsub := Icc_subset_Icc (O.τ.strict.monotone (Nat.zero_le n))
        (O.τ.strict.monotone hn)
      have hprev := ih (Nat.le_of_succ_le hn)
      intro s h
      rcases le_total s (O.τ.tick n) with hle | hle
      · exact hprev s ⟨h.1, hle⟩
      refine ControlAffineSystem.hocbf_mem_on_of_sign (hr.ode n hn)
        (hprev _ ⟨O.τ.strict.monotone (Nat.zero_le n), le_rfl⟩)
        (fun i hi v hv ↦ hreg.diff j i hi v (hsub hv))
        (fun i hi v hv ↦ hreg.lower j i hi v (hsub hv)) ?_
        (fun v hv ↦ ⟨(hr.sample hn).1, hrows n hn j v hv⟩) s ⟨hle, h.2⟩
      intro i hi a ha
      rw [gain, powerGain, ite_eq_right ha.not_ge]
      exact neg_nonpos.mpr (mul_nonneg (hreg.scale j i hi)
        (Real.rpow_nonneg (neg_nonneg.mpr ha.le) _))
  exact hs O.steps le_rfl t ht 0 (hr.screened j).1

/-- A sufficient bridge from optimal SP1 replays to (5.1), requiring a
separate loss budget for each obstacle on each hold. -/
theorem Solves.safe_of_margin (hr : O.Solves θ r) (hreg : O.Regular θ r)
    (hm : ∀ n < O.steps, ∀ j, HasHoldMargin (O.τ.tick n) (O.τ.tick (n + 1))
      (fun t ↦ O.value θ j (t, r.x t) (r.z n).1)) :
    O.Safe r :=
  hr.safe_of_rows hreg fun n hn j _ ht ↦ (hm n hn j).nonneg ht

end Online

end SafeAutonomyCBF.Learning
