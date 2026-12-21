module

public import ILeanSafeAutonomyCBF.Learning.Online
public import ILeanSafeAutonomyCBF.Learning.ParameterSearch

set_option linter.style.header false

/-!
# Connecting SP1 to SP2

Use only the observed prefix for the metric. At a sample use the new
decision. At the final endpoint use the last held input when including
the endpoint. No extra QP is solved there. A solver failure must never
be replaced by a fictitious successful continuation.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- First-activation data over exactly the chosen decision times. -/
def sampled (j : J) (p : P) (r : Trial E U) (n : ℕ) : Observation where
  window := O.τ.tick '' Iio n
  residual t := O.value p j (t, r.x t) (O.hold r t)
  margin t := O.b j (t, r.x t)

/-- Continuous observation of n holds. A trial of length zero has no applied command. -/
def physical (j : J) (p : P) (r : Trial E U) (n : ℕ) : Observation where
  window := {t ∈ Icc (O.τ.tick 0) (O.τ.tick n) | 0 < n}
  residual t := O.value p j (t, r.x t)
    (if t = O.τ.tick n then (r.z (n - 1)).1 else O.hold r t)
  margin t := O.b j (t, r.x t)

/-- One fixed trial per parameter, with a recorded number of completed holds.
The optional terminal test is disabled by taking the target to be univ.
Only an entire SP1 replay can pass. -/
def offline (j : J) (trial : P → Trial E U) (length : P → ℕ)
    (target : Set E) (continuousTime : Bool) : Offline P where
  domain := {p | O.Valid p ∧ O.InitialOK p}
  success p := length p = O.steps ∧ O.Solves p (trial p) ∧ O.Reaches (trial p) target
  observe p :=
    let n := min (length p) O.steps
    if continuousTime then O.physical j p (trial p) n else O.sampled j p (trial p) n

variable {O} {j : J} {p : P} {r : Trial E U} {n : ℕ}

/-- Checking for a score on a grid reduces to equality at some decision. -/
theorem sampled_score_iff :
    (∃ d, (O.sampled j p r n).Score d) ↔
      ∃ k < n, O.value p j (O.τ.tick k, r.x (O.τ.tick k)) (r.z k).1 = 0 := by
  rw [Observation.score_exists_iff_finite ((finite_Iio n).image O.τ.tick)]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, ht⟩
    exact ⟨k, hk, by simpa only [sampled, hold, SampledData.Schedule.hold_tick] using ht⟩
  · rintro ⟨k, hk, ht⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by
      simpa only [sampled, hold, SampledData.Schedule.hold_tick] using ht⟩

/-- A continuous first contact at an actual decision gives the same sampled
score. A first contact strictly between samples need not appear on the grid. -/
theorem physical_first_at_tick {k : ℕ} (hk : k < n)
    (h : (O.physical j p r n).First (O.τ.tick k)) :
    (O.sampled j p r n).First (O.τ.tick k) := by
  have same (i : ℕ) (hi : i < n) :
      (O.physical j p r n).residual (O.τ.tick i) = (O.sampled j p r n).residual (O.τ.tick i) := by
    simp only [physical, sampled, ite_eq_right (O.τ.strict hi).ne]
  refine ⟨⟨⟨k, hk, rfl⟩, (same k hk).symm.trans h.1.2⟩, ?_⟩
  rintro _ ⟨⟨i, hi, rfl⟩, hi'⟩
  exact h.2 ⟨⟨⟨O.τ.strict.monotone (Nat.zero_le i), (O.τ.strict hi).le⟩,
    Nat.zero_lt_of_lt hk⟩, (same i hi).trans hi'⟩

variable {trial : P → Trial E U} {length : P → ℕ} {target : Set E} {mode : Bool}

/-- Every output of the checked algorithm passes the original screening and
executes SP1 with the stated terminal test on the same trial. -/
theorem run_solves [NormedAddCommGroup P] [NormedSpace ℝ P] {L : Search P} {x z : P × ℝ}
    (hr : L.Run (O.offline j trial length target mode) n x z)
    (hx : (O.offline j trial length target mode).Verified x) :
    O.Valid z.1 ∧ O.Solves z.1 (trial z.1) ∧ O.Reaches (trial z.1) target ∧
      z.2 ≤ x.2 := by
  obtain ⟨hz, hle⟩ := hr.verified hx
  exact ⟨hz.1.1, hz.2.1.2.1, hz.2.1.2.2, hle⟩

/-- A checked return plus per-hold loss budgets gives the physical safety
claim (5.1) for the particular experiment used in the search. -/
theorem run_safe [NormedAddCommGroup P] [NormedSpace ℝ P] {L : Search P} {x z : P × ℝ}
    (hr : L.Run (O.offline j trial length target mode) n x z)
    (hx : (O.offline j trial length target mode).Verified x)
    (hreg : O.Regular z.1 (trial z.1))
    (hm : ∀ k < O.steps, ∀ i, SampledData.HasHoldMargin (O.τ.tick k) (O.τ.tick (k + 1))
      (fun t ↦ O.value z.1 i (t, (trial z.1).x t) ((trial z.1).z k).1)) :
    O.Safe (trial z.1) :=
  (run_solves hr hx).2.1.safe_of_margin hreg hm

end SafeAutonomyCBF.Learning.Online
