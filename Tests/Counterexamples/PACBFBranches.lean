module

import ILeanSafeAutonomyCBF.Synthesis.AdaptiveExecution
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import all Tests.Counterexamples.PACBFContact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 140. A disturbance removed before verification

The nominal first-order PACBF for the integrator has a unique optimum at
the initial state. Both constant disturbances admit trajectories, and
both endpoints admit another decision. Filtering on safety hides one
execution, even though its physical command is exactly the same.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.PACBF SafeAutonomyCBF.AdaptiveComparison
open Counterexamples.PACBFContact (S A D Z row admissible certificate)

namespace Counterexamples.PACBFBranches

noncomputable section

abbrev State := ℝ × Z
abbrev Cmd := Choice (ℝ × Z) 0
abbrev Path := ℝ → ℝ

def start : State := (1, 0)
def chosen : Cmd := ((0, 0), 1, 0)

/-- A singleton physical box and a quadratic target for the terminal gain.
The offset uses the nominal dynamics, with no disturbance tightening. -/
def Q (k : ℕ) (y : State) : Program (ℝ × Z) 0 :=
  atPoint S A D (k : ℝ) y {0} 0 (fun z ↦ z.1.1 ^ 2 + (z.2.1 - 1) ^ 2)

theorem feasible_iff (k : ℕ) (y : State) (z : Cmd) :
    (Q k y).Feasible z ↔ z.1.1 = 0 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.1 * y.1 := by
  unfold Q
  erw [atPoint_feasible_iff]
  constructor
  · intro h
    have hu : z.1.1 = 0 := h.2.1
    have hr := h.1.2
    rw [row, hu, zero_add] at hr
    exact ⟨hu, h.2.2.1, hr⟩
  · rintro ⟨hu, hp, hr⟩
    refine ⟨⟨admissible _ _ ?_, ?_⟩, hu, hp, fun i ↦ Fin.elim0 i⟩
    · rw [hu]
      norm_num
    · rw [row, hu, zero_add]
      exact hr

/-- A zero terminal gain remains possible even at a negative state. -/
theorem terminal (k : ℕ) (y : State) : (Q k y).IsFeasible :=
  ⟨((0, 0), 0, 0), (feasible_iff k y _).mpr ⟨rfl, le_rfl, by simp⟩⟩

theorem initial : (Q 0 start).IsOptimal chosen := by
  refine ⟨(feasible_iff _ _ _).mpr ?_, fun z _ ↦ ?_⟩
  · norm_num [chosen, start]
  · change (0 : ℝ) ^ 2 + (1 - 1) ^ 2 ≤ z.1.1 ^ 2 + (z.2.1 - 1) ^ 2
    linarith [sq_nonneg z.1.1, sq_nonneg (z.2.1 - 1)]

theorem unique (z : Cmd) (hz : (Q 0 start).IsOptimal z) : z = chosen := by
  have hu := ((feasible_iff 0 start z).mp hz.1).1
  have h := hz.2 chosen initial.1
  change z.1.1 ^ 2 + (z.2.1 - 1) ^ 2 ≤ (0 : ℝ) ^ 2 + (1 - 1) ^ 2 at h
  have hr : (z.2.1 - 1) ^ 2 = 0 := by
    linarith [sq_nonneg z.1.1, sq_nonneg (z.2.1 - 1)]
  exact Prod.ext (Prod.ext hu (Subsingleton.elim _ _))
    (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hr)) (Subsingleton.elim _ _))

def noise (ω : Bool) : ℝ := if ω then -2 else 0

/-- All solutions of the disturbed equation, without a safety premise. -/
def flow (_ : ℕ) (y : State) (z : Cmd) (ω : Bool) (f : Path) : Prop :=
  f 0 = y.1 ∧ IsSolutionOn (S.closedLoop fun _ ↦ z.1.1 + noise ω) f (Icc 0 1)

def valid (_ : ℕ) (_ : State) (_ : Cmd) (_ : Bool) (f : Path) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t

def finish (_ : ℕ) (f : Path) : State := (f 1, 0)

def path (y : State) (z : Cmd) (ω : Bool) : Path :=
  fun t ↦ y.1 + (z.1.1 + noise ω) * t

theorem solution (k : ℕ) (y : State) (z : Cmd) (ω : Bool) :
    flow k y z ω (path y z ω) := by
  refine ⟨by simp [path], fun t _ ↦ ?_⟩
  have h := ((hasDerivAt_id' t).const_mul (z.1.1 + noise ω)).const_add y.1
  simpa only [mul_one, ControlAffineSystem.closedLoop, S,
    ContinuousLinearMap.id_apply, zero_add] using!
    (h.hasDerivWithinAt (s := Icc 0 1))

theorem formula {k : ℕ} {y : State} {z : Cmd} {ω : Bool} {f : Path}
    (h : flow k y z ω f) : EqOn f (path y z ω) (Icc 0 1) := by
  have g := solution k y z ω
  exact ControlAffineSystem.constantInput_unique h.2 g.2 (h.1.trans g.1.symm)

theorem still {f : Path} (h : flow 0 start chosen false f) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 1 := by
  intro t ht
  rw [formula h ht]
  simp [path, start, chosen, noise]

theorem falling {f : Path} (h : flow 0 start chosen true f) :
    (∀ t ∈ Icc (0 : ℝ) 1, f t = 1 - 2 * t) ∧
      ∀ t ∈ Ioc (1 / 2 : ℝ) 1, f t < 0 := by
  have he : ∀ t ∈ Icc (0 : ℝ) 1, f t = 1 - 2 * t := by
    intro t ht
    rw [formula h ht]
    simp [path, start, chosen, noise, sub_eq_add_neg]
  refine ⟨he, fun t ht ↦ ?_⟩
  rw [he t ⟨by linarith [ht.1], ht.2⟩]
  linarith [ht.1]

theorem safe_iff {ω : Bool} {f : Path} (h : flow 0 start chosen ω f) :
    valid 0 start chosen ω f ↔ ω = false := by
  cases ω
  · exact iff_of_true (fun t ht ↦ by rw [still h t ht]; exact zero_le_one) rfl
  · have hn := (falling h).2 1 (by norm_num)
    exact iff_of_false (fun hv ↦ hn.not_ge (hv 1 (by norm_num))) (by decide)

/-- An endpoint relation that forgets how the endpoint was reached. -/
abbrev endpoints := Sampled.endpoints flow finish

/-- The faulty adapter only keeps endpoints of already valid paths. -/
def masked (k : ℕ) (y : State) (z : Cmd) (ω : Bool) (f : Path) : Prop :=
  flow k y z ω f ∧ valid k y z ω f

abbrev kept := Sampled.endpoints masked finish

theorem keep_start : kept 0 start chosen start := by
  have h := solution 0 start chosen false
  exact ⟨false, _, ⟨h, (safe_iff h).mpr rfl⟩,
    Prod.ext (still h 1 (by norm_num)) (Subsingleton.elim _ _)⟩

theorem kept_iff (y : State) : kept 0 start chosen y ↔ y = start := by
  refine ⟨?_, fun h ↦ h.symm ▸ keep_start⟩
  rintro ⟨ω, f, ⟨hf, hv⟩, rfl⟩
  obtain rfl := (safe_iff hf).mp hv
  exact Prod.ext (still hf 1 (by norm_num)) (Subsingleton.elim _ _)

theorem omitted : endpoints 0 start chosen (-1, 0) ∧ ¬ kept 0 start chosen (-1, 0) := by
  constructor
  · have h := solution 0 start chosen true
    refine ⟨true, _, h, Prod.ext ?_ (Subsingleton.elim _ _)⟩
    change path start chosen true 1 = -1
    rw [(falling h).1 1 (by norm_num)]
    norm_num
  · rw [kept_iff]
    norm_num [start]

/-- Endpoint-only recursion can succeed for either relation. -/
theorem endpoint_pass (step : ℕ → State → Cmd → State → Prop)
    (h : step 0 start chosen start) : (Sampled.penalty Q step).AllRuns 1 0 start := by
  apply (Sampled.penalty_iff Q step).mpr
  refine ⟨⟨chosen, initial⟩, ?_⟩
  intro z hz
  obtain rfl := unique z hz
  exact ⟨⟨_, h⟩, fun y _ ↦ terminal 1 y⟩

def actual := Sampled.penaltyRuns Q flow valid finish

theorem some_run : actual.SomeRun 1 0 start := by
  have h := solution 0 start chosen false
  exact ⟨chosen, (false, path start chosen false), initial, h, (safe_iff h).mpr rfl,
    terminal 1 _⟩

/-- Disturbances are realized. The two failures are in coverage by the
filtered step and in the independent validity check. -/
theorem branch_obligations :
    Sampled.Realizable Q flow finish 1 0 start ∧
    ¬ Sampled.Covers Q flow finish kept 1 0 start ∧
    ¬ Sampled.AllValid Q flow valid finish 1 0 start := by
  refine ⟨fun z _ ↦ ⟨fun ω ↦ ⟨_, solution 0 start z ω⟩, fun _ _ _ ↦ True.intro⟩, ?_, ?_⟩
  · intro hc
    obtain ⟨ω, f, hf, he⟩ := omitted.1
    exact omitted.2 (he ▸ (hc chosen initial).1 ω f hf)
  · intro hv
    have hf := solution 0 start chosen true
    exact (by decide : true ≠ false) ((safe_iff hf).mp ((hv chosen initial).1 true _ hf))

theorem not_all : ¬ actual.AllRuns 1 0 start :=
  fun h ↦ branch_obligations.2.2 (Sampled.penaltyRuns_iff.mp h).2

theorem not_robust : ¬ Sampled.RobustOptimal Q flow valid finish 1 0 start :=
  fun h ↦ not_all h.allRuns

/-- The prefiltered trajectory model passes every remaining check but
has no solution left for the negative disturbance. -/
theorem masked_pass :
    (Sampled.penaltyRuns Q masked valid finish).AllRuns 1 0 start ∧
    ¬ Sampled.Realizable Q masked finish 1 0 start ∧
    ¬ Sampled.RobustOptimal Q masked valid finish 1 0 start := by
  have hn : ¬ Sampled.Realizable Q masked finish 1 0 start := by
    intro h
    obtain ⟨f, hf, hv⟩ := (h chosen initial).1 true
    exact (by decide : true ≠ false) ((safe_iff hf).mp hv)
  refine ⟨Sampled.penaltyRuns_iff.mpr ?_, hn, fun h ↦ hn (Sampled.robustOptimal_iff.mp h).2⟩
  exact ⟨(Sampled.penalty_iff Q kept).mp (endpoint_pass kept keep_start),
    fun _ _ ↦ ⟨fun _ _ h ↦ h.2, fun _ _ _ ↦ True.intro⟩⟩

theorem counterexample140 :
    IsPACBFWith S A D (value S A D) 0 ∧
    (∃! z, (Q 0 start).IsOptimal z) ∧
    (∀ ω, ∃ f, flow 0 start chosen ω f) ∧
    (∀ f, flow 0 start chosen true f → ∀ t ∈ Ioc (1 / 2 : ℝ) 1, f t < 0) ∧
    (∀ y, kept 0 start chosen y ↔ y = start) ∧
    (endpoints 0 start chosen (-1, 0) ∧ ¬ kept 0 start chosen (-1, 0)) ∧
    (Sampled.penalty Q kept).AllRuns 1 0 start ∧
    (Sampled.penalty Q endpoints).AllRuns 1 0 start ∧
    actual.SomeRun 1 0 start ∧ ¬ actual.AllRuns 1 0 start ∧
    ¬ Sampled.RobustOptimal Q flow valid finish 1 0 start := by
  obtain ⟨ω, f, ⟨hf, _⟩, he⟩ := keep_start
  exact ⟨certificate, ⟨chosen, initial, unique⟩, fun ω ↦ ⟨_, solution 0 start chosen ω⟩,
    fun _ h ↦ (falling h).2, kept_iff, omitted, endpoint_pass kept keep_start,
    endpoint_pass endpoints ⟨ω, f, hf, he⟩, some_run, not_all, not_robust⟩

end

end Counterexamples.PACBFBranches
