module

public import ILeanSafeAutonomyCBF.Learning.Replay

set_option linter.style.header false

/-! # Diagnosing an SP1 record for Algorithm 1

A diagnosis refers to the specified trial and its recorded number of completed
holds. A genuine infeasibility witness checks the next required QP after a
legal prefix. A feasible next QP by itself does not certify another hold.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- A record of exactly n optimal decisions and their actual closed holds. -/
structure LegalPrefix (p : P) (r : Trial E U) (n : ℕ) : Prop where
  bound : n ≤ O.steps
  screened : O.InitialOK p
  start : r.x (O.τ.tick 0) = O.initial
  optimal : ∀ i < n, (O.problem p (O.τ.tick i, r.x (O.τ.tick i))).IsOptimal (r.z i)
  ode : ∀ i < n, IsSolutionOn (O.S.closedLoop (fun _ ↦ (r.z i).1)) r.x
    (Icc (O.τ.tick i) (O.τ.tick (i + 1)))

/-- Mathematical infeasibility at a required decision reached by the recorded prefix. -/
structure QPFailure (p : P) (r : Trial E U) (n : ℕ) : Prop where
  valid : O.Valid p
  executed : O.LegalPrefix p r n
  required : n < O.steps
  infeasible : ¬ (O.problem p (O.τ.tick n, r.x (O.τ.tick n))).IsFeasible

/-- Domain screening precedes evaluation of the trace. A score is read only
after the complete replay passes its terminal check. -/
inductive ReplayStatus
  | outside
  | wrongStart
  | overrun
  | invalidTrace
  | qpInfeasible
  | truncated
  | missedTarget
  | noScore
  | scored (d : ℝ)

/-- Screened failures of the offline success test. An unscored success is separate. -/
def ReplayStatus.Failed : ReplayStatus → Prop
  | .outside | .noScore | .scored _ => False
  | _ => True

/-- Evidence for each outcome of one recorded experiment. Short valid records
distinguish an infeasible next QP from a merely incomplete replay. -/
inductive Diagnosis (j : J) (trial : P → Trial E U) (length : P → ℕ)
    (target : Set E) (mode : Bool) (p : P) : ReplayStatus → Prop
  | outside (out : p ∉ (O.offline j trial length target mode).domain) :
      Diagnosis j trial length target mode p .outside
  | wrongStart (dom : p ∈ (O.offline j trial length target mode).domain)
      (wrong : (trial p).x (O.τ.tick 0) ≠ O.initial) :
      Diagnosis j trial length target mode p .wrongStart
  | overrun (dom : p ∈ (O.offline j trial length target mode).domain)
      (start : (trial p).x (O.τ.tick 0) = O.initial) (long : O.steps < length p) :
      Diagnosis j trial length target mode p .overrun
  | invalidTrace (dom : p ∈ (O.offline j trial length target mode).domain)
      (start : (trial p).x (O.τ.tick 0) = O.initial) (bound : length p ≤ O.steps)
      (bad : ¬ O.LegalPrefix p (trial p) (length p)) :
      Diagnosis j trial length target mode p .invalidTrace
  | qpInfeasible (failure : O.QPFailure p (trial p) (length p)) :
      Diagnosis j trial length target mode p .qpInfeasible
  | truncated (valid : O.Valid p) (executed : O.LegalPrefix p (trial p) (length p))
      (short : length p < O.steps)
      (next : (O.problem p (O.τ.tick (length p), (trial p).x (O.τ.tick (length p)))).IsFeasible) :
      Diagnosis j trial length target mode p .truncated
  | missedTarget (valid : O.Valid p) (full : length p = O.steps) (ok : O.Solves p (trial p))
      (miss : ¬ O.Reaches (trial p) target) :
      Diagnosis j trial length target mode p .missedTarget
  | noScore (dom : p ∈ (O.offline j trial length target mode).domain)
      (ok : (O.offline j trial length target mode).success p)
      (none : ¬ ∃ d, ((O.offline j trial length target mode).observe p).Score d) :
      Diagnosis j trial length target mode p .noScore
  | scored {d : ℝ} (ok : (O.offline j trial length target mode).Verified (p, d)) :
      Diagnosis j trial length target mode p (.scored d)

variable {O} {j : J} {p : P} {r : Trial E U} {n : ℕ}
  {trial : P → Trial E U} {length : P → ℕ} {target : Set E} {mode : Bool}
  {s t : ReplayStatus} {d : ℝ}

/-- At full length, legal prefixes recover the original replay contract. -/
theorem legalPrefix_full_iff : O.LegalPrefix p r O.steps ↔ O.Solves p r :=
  ⟨fun h ↦ ⟨h.screened, h.start, h.optimal, h.ode⟩,
    fun h ↦ ⟨le_rfl, h.screened, h.start, h.optimal, h.ode⟩⟩

/-- Only the specified trial is ruled out. Other optimal prefixes may reach other states. -/
theorem QPFailure.not_solves (h : O.QPFailure p r n) : ¬ O.Solves p r :=
  fun ok ↦ h.infeasible ⟨_, (ok.optimal n h.required).1⟩

/-- The infeasibility witness excludes every admissible common input at that state. -/
theorem QPFailure.no_common_input (h : O.QPFailure p r n) :
    ¬ ∃ u ∈ O.S.inputs, ∀ j, 0 ≤ O.value p j (O.τ.tick n, r.x (O.τ.tick n)) u :=
  mt isFeasible_iff.mpr h.infeasible

/-- Every supplied record has a diagnosis, including empty and overlong records. -/
theorem diagnosis_exists :
    ∃ status, O.Diagnosis j trial length target mode p status := by
  classical
  let A := O.offline j trial length target mode
  by_cases hd : p ∈ A.domain
  case neg => exact ⟨_, .outside hd⟩
  by_cases hs : (trial p).x (O.τ.tick 0) = O.initial
  case neg => exact ⟨_, .wrongStart hd hs⟩
  by_cases hb : length p ≤ O.steps
  case neg => exact ⟨_, .overrun hd hs (lt_of_not_ge hb)⟩
  by_cases ht : O.LegalPrefix p (trial p) (length p)
  case neg => exact ⟨_, .invalidTrace hd hs hb ht⟩
  rcases lt_or_eq_of_le hb with hn | hn
  · by_cases hq : (O.problem p (O.τ.tick (length p), (trial p).x (O.τ.tick (length p)))).IsFeasible
    · exact ⟨_, .truncated hd.1 ht hn hq⟩
    · exact ⟨_, .qpInfeasible ⟨hd.1, ht, hn, hq⟩⟩
  rw [hn, legalPrefix_full_iff] at ht
  by_cases hr : O.Reaches (trial p) target
  case neg => exact ⟨_, .missedTarget hd.1 hn ht hr⟩
  have hok : A.success p := ⟨hn, ht, hr⟩
  by_cases hscore : ∃ d, (A.observe p).Score d
  · obtain ⟨d, h⟩ := hscore
    exact ⟨.scored d, .scored ⟨hd, hok, h⟩⟩
  · exact ⟨_, .noScore hd hok hscore⟩

/-- Compute one reference tag for the uniqueness proof. The only choice is
among scores, whose values coincide by first-hit uniqueness. -/
private def classify (O : Online P E U J) (j : J) (trial : P → Trial E U)
    (length : P → ℕ) (target : Set E) (mode : Bool) (p : P) : ReplayStatus := by
  classical
  exact
    if p ∉ (O.offline j trial length target mode).domain then .outside
    else if (trial p).x (O.τ.tick 0) ≠ O.initial then .wrongStart
    else if O.steps < length p then .overrun
    else if ¬ O.LegalPrefix p (trial p) (length p) then .invalidTrace
    else if length p < O.steps then
      if (O.problem p (O.τ.tick (length p), (trial p).x (O.τ.tick (length p)))).IsFeasible
      then .truncated else .qpInfeasible
    else if ¬ O.Reaches (trial p) target then .missedTarget
    else if h : ∃ d, ((O.offline j trial length target mode).observe p).Score d
    then .scored h.choose else .noScore

private theorem Diagnosis.classified (h : O.Diagnosis j trial length target mode p s) :
    classify O j trial length target mode p = s := by
  have hd (v : O.Valid p) (i : O.InitialOK p) :
      p ∈ (O.offline j trial length target mode).domain := ⟨v, i⟩
  cases h with
  | outside out => simp [classify, out]
  | wrongStart dom wrong => simp [classify, dom, wrong]
  | overrun dom start long => simp [classify, dom, start, long]
  | invalidTrace dom start bound bad => simp [classify, dom, start, bound.not_gt, bad]
  | qpInfeasible fail =>
    have ok := fail.executed
    simp [classify, hd fail.valid ok.screened, ok.start, ok.bound.not_gt, ok,
      fail.required, fail.infeasible]
  | truncated v ok short next =>
    simp [classify, hd v ok.screened, ok.start, ok.bound.not_gt, ok, short, next]
  | missedTarget v full ok miss =>
    simp [classify, hd v ok.screened, ok.start, full, legalPrefix_full_iff, ok, miss]
  | noScore dom ok none =>
    obtain ⟨full, solved, reached⟩ := ok
    simp [classify, dom, solved.start, full, legalPrefix_full_iff, solved, reached, none]
  | @scored d ok =>
    obtain ⟨dom, ⟨full, solved, reached⟩, score⟩ := ok
    have hex : ∃ d, ((O.offline j trial length target mode).observe p).Score d := ⟨d, score⟩
    simp [classify, dom, solved.start, full, legalPrefix_full_iff, solved, reached, hex,
      hex.choose_spec.unique score]

/-- One fixed record has one diagnosis, including the numeric value of any score. -/
theorem Diagnosis.unique (h : O.Diagnosis j trial length target mode p s)
    (g : O.Diagnosis j trial length target mode p t) : s = t :=
  h.classified.symm.trans g.classified

/-- The diagnostic tag for infeasibility requires the entire prefix witness. -/
theorem diagnosis_qp_iff :
    O.Diagnosis j trial length target mode p .qpInfeasible ↔
      O.QPFailure p (trial p) (length p) := by
  constructor
  · intro h
    cases h with | qpInfeasible hf => exact hf
  · exact .qpInfeasible

/-- Scoring requires both the original success condition and an observed event. -/
theorem diagnosis_scored_iff :
    O.Diagnosis j trial length target mode p (.scored d) ↔
      (O.offline j trial length target mode).Verified (p, d) := by
  constructor
  · intro h
    cases h with | scored ok => exact ok
  · exact .scored

/-- A replay may pass SP1 and the terminal test while lacking a score. -/
theorem diagnosis_noScore_iff :
    O.Diagnosis j trial length target mode p .noScore ↔
      p ∈ (O.offline j trial length target mode).domain ∧
      (O.offline j trial length target mode).success p ∧
      ¬ ∃ d, ((O.offline j trial length target mode).observe p).Score d := by
  constructor
  · intro h
    cases h with | noScore dom ok none => exact ⟨dom, ok, none⟩
  · rintro ⟨dom, ok, none⟩
    exact .noScore dom ok none

private theorem Diagnosis.failed (h : O.Diagnosis j trial length target mode p s) :
    s.Failed ↔ p ∈ (O.offline j trial length target mode).domain ∧
      ¬ (O.offline j trial length target mode).success p := by
  cases h with
  | outside out => exact ⟨False.elim, fun g ↦ out g.1⟩
  | wrongStart dom wrong =>
    exact ⟨fun _ ↦ ⟨dom, fun h ↦ wrong h.2.1.start⟩, fun _ ↦ trivial⟩
  | overrun dom _ long =>
    exact ⟨fun _ ↦ ⟨dom, fun h ↦ long.ne' h.1⟩, fun _ ↦ trivial⟩
  | invalidTrace dom _ _ bad =>
    refine ⟨fun _ ↦ ⟨dom, fun h ↦ bad ?_⟩, fun _ ↦ trivial⟩
    rw [h.1, legalPrefix_full_iff]
    exact h.2.1
  | qpInfeasible fail =>
    exact ⟨fun _ ↦ ⟨⟨fail.valid, fail.executed.screened⟩, fun h ↦ fail.not_solves h.2.1⟩,
      fun _ ↦ trivial⟩
  | truncated v ok short _ =>
    exact ⟨fun _ ↦ ⟨⟨v, ok.screened⟩, fun h ↦ short.ne h.1⟩, fun _ ↦ trivial⟩
  | missedTarget v _ ok miss =>
    exact ⟨fun _ ↦ ⟨⟨v, ok.screened⟩, fun h ↦ miss h.2.2⟩, fun _ ↦ trivial⟩
  | noScore _ ok _ => exact ⟨False.elim, fun g ↦ g.2 ok⟩
  | scored ok => exact ⟨False.elim, fun g ↦ g.2 ok.2.1⟩

/-- The six screened failure cases exhaust the negative success test. -/
theorem diagnosis_failed_iff :
    (p ∈ (O.offline j trial length target mode).domain ∧
      ¬ (O.offline j trial length target mode).success p) ↔
      ∃ status, O.Diagnosis j trial length target mode p status ∧ status.Failed := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := diagnosis_exists (O := O) (j := j) (trial := trial) (length := length)
      (target := target) (mode := mode) (p := p)
    exact ⟨s, hs, hs.failed.mpr h⟩
  · rintro ⟨s, hs, he⟩
    exact hs.failed.mp he

/-- A screened success splits according to availability of a genuine score. -/
theorem diagnosis_success_iff :
    (p ∈ (O.offline j trial length target mode).domain ∧
      (O.offline j trial length target mode).success p) ↔
      O.Diagnosis j trial length target mode p .noScore ∨
        ∃ d, O.Diagnosis j trial length target mode p (.scored d) := by
  constructor
  · rintro ⟨dom, ok⟩
    by_cases h : ∃ d, ((O.offline j trial length target mode).observe p).Score d
    · obtain ⟨d, hd⟩ := h
      exact .inr ⟨d, .scored ⟨dom, ok, hd⟩⟩
    · exact .inl (.noScore dom ok h)
  · rintro (h | ⟨d, h⟩)
    · obtain ⟨dom, ok, _⟩ := diagnosis_noScore_iff.mp h
      exact ⟨dom, ok⟩
    · obtain ⟨dom, ok, _⟩ := diagnosis_scored_iff.mp h
      exact ⟨dom, ok⟩

/-- The guided replay permits the box retry exactly on a screening failure
or one of the six failed records. An absent score alone cannot trigger it. -/
theorem retry_iff :
    ¬ (p ∈ (O.offline j trial length target mode).domain ∧
      (O.offline j trial length target mode).success p) ↔
    O.Diagnosis j trial length target mode p .outside ∨
      ∃ status, O.Diagnosis j trial length target mode p status ∧ status.Failed := by
  rw [← diagnosis_failed_iff]
  constructor
  · intro h
    by_cases dom : p ∈ (O.offline j trial length target mode).domain
    · exact .inr ⟨dom, fun ok ↦ h ⟨dom, ok⟩⟩
    · exact .inl (.outside dom)
  · rintro (out | ⟨_, fail⟩) ⟨dom, ok⟩
    · cases out with | outside bad => exact bad dom
    · exact fail ok

/-- Every effective perturbation has its own full, scored replay.
The incumbent's own verification is supplied separately by the search. -/
theorem secant_iff_scored [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x : P × ℝ} {v : P} {h slope : ℝ} :
    Secant (O.offline j trial length target mode) x v h slope ↔
    h ≠ 0 ∧ ∃ d, O.Diagnosis j trial length target mode (x.1 + h • v) (.scored d) ∧
      slope = (d - x.2) / h := by
  simp only [Secant, diagnosis_scored_iff]

end SafeAutonomyCBF.Learning.Online
