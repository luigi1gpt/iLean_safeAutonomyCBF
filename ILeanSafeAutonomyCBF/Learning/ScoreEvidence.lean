module

public import ILeanSafeAutonomyCBF.Learning.ReplayDiagnosis

set_option linter.style.header false

/-!
# What a sampled activation score certifies (§5.1)

A grid observation reads a supplied record. Optimality at a point, execution
on a hold and acceptance by the offline problem require separate evidence.
The comparison of two fixed penalty weights below keeps the state and the
candidate decision fixed unless two minimizers are explicitly supplied.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- The recorded input evaluated in one row at the left end of its hold. -/
def gridValue (j : J) (p : P) (r : Trial E U) (k : ℕ) : ℝ :=
  O.value p j (O.τ.tick k, r.x (O.τ.tick k)) (r.z k).1

/-- A witness for the score of the first tight decision, with the evidence
for that very decision and hold. No optimality or execution after it is inferred. -/
structure ScoredHold (j : J) (p : P) (r : Trial E U) (k : ℕ) (d : ℝ) : Prop where
  tight : O.gridValue j p r k = 0
  earlier : ∀ i < k, 0 < O.gridValue j p r i
  margin : O.b j (O.τ.tick k, r.x (O.τ.tick k)) = d
  optimal : (O.problem p (O.τ.tick k, r.x (O.τ.tick k))).IsOptimal (r.z k)
  held : ∀ t ∈ Ico (O.τ.tick k) (O.τ.tick (k + 1)), O.hold r t = (r.z k).1
  ode : IsSolutionOn (O.S.closedLoop (fun _ ↦ (r.z k).1)) r.x
    (Icc (O.τ.tick k) (O.τ.tick (k + 1)))

variable {O} {j : J} {p : P} {r : Trial E U} {n : ℕ} {d : ℝ}

/-- Identify a specified score, including its earliest grid index. The
earlier residuals on an unchecked trial can have either sign. -/
theorem sampled_score_iff_first_index :
    (O.sampled j p r n).Score d ↔ ∃ k < n, O.gridValue j p r k = 0 ∧
      (∀ i < k, O.gridValue j p r i ≠ 0) ∧ O.b j (O.τ.tick k, r.x (O.τ.tick k)) = d := by
  have tick (i : ℕ) :
      (O.sampled j p r n).residual (O.τ.tick i) = O.gridValue j p r i :=
    congrArg (O.value p j (O.τ.tick i, r.x (O.τ.tick i)))
      (O.τ.hold_tick (fun s ↦ (r.z s).1) i)
  constructor
  · rintro ⟨t, ht, hd⟩
    obtain ⟨k, hk, rfl⟩ := ht.1.1
    refine ⟨k, hk, (tick k).symm.trans ht.1.2, ?_, hd⟩
    intro i hi he
    exact (O.τ.strict hi).not_ge (ht.2 ⟨⟨i, hi.trans hk, rfl⟩, (tick i).trans he⟩)
  · rintro ⟨k, hk, he, hprev, hd⟩
    refine ⟨O.τ.tick k, ⟨⟨⟨k, hk, rfl⟩, (tick k).trans he⟩, ?_⟩, hd⟩
    rintro _ ⟨⟨i, _, rfl⟩, hi⟩
    exact O.τ.strict.monotone (le_of_not_gt fun h ↦ hprev i h ((tick i).symm.trans hi))

/-- Pointwise optimality of the recorded decisions allows the tight input
to be identified as an optimizer, without claiming any dynamics. -/
theorem sampled_score_iff_optimal
    (hopt : ∀ k < n, (O.problem p (O.τ.tick k, r.x (O.τ.tick k))).IsOptimal (r.z k)) :
    (∃ d, (O.sampled j p r n).Score d) ↔ ∃ k < n,
      (O.problem p (O.τ.tick k, r.x (O.τ.tick k))).IsOptimal (r.z k) ∧
      O.gridValue j p r k = 0 := by
  rw [sampled_score_iff]
  exact ⟨fun ⟨k, hk, he⟩ ↦ ⟨k, hk, hopt k hk, he⟩,
    fun ⟨k, hk, _, he⟩ ↦ ⟨k, hk, he⟩⟩

/-- On a legal prefix the first equality selects an executed optimal
decision. Feasibility makes every earlier nonzero residual strictly positive. -/
theorem LegalPrefix.sampled_score_iff (h : O.LegalPrefix p r n) :
    (O.sampled j p r n).Score d ↔ ∃ k < n, O.ScoredHold j p r k d := by
  rw [sampled_score_iff_first_index]
  constructor
  · rintro ⟨k, hk, he, hp, hd⟩
    refine ⟨k, hk, he, ?_, hd, h.optimal k hk, ?_, h.ode k hk⟩
    · intro i hi
      exact lt_of_le_of_ne ((feasible_iff.mp (h.optimal i (hi.trans hk)).1).2.1 j)
        (Ne.symm (hp i hi))
    · exact fun _ ht ↦ O.τ.hold_eq (fun s ↦ (r.z s).1) ht
  · rintro ⟨k, hk, hs⟩
    exact ⟨k, hk, hs.tight, fun i hi ↦ (hs.earlier i hi).ne', hs.margin⟩

/-- A complete replay certifies every recorded prefix, including the empty
one. A bound prevents an arbitrary post-horizon decision from scoring. -/
theorem Solves.sampled_score_iff (h : O.Solves p r) (hn : n ≤ O.steps) :
    (O.sampled j p r n).Score d ↔ ∃ k < n, O.ScoredHold j p r k d :=
  LegalPrefix.sampled_score_iff
    ⟨hn, h.screened, h.start, fun i hi ↦ h.optimal i (hi.trans_le hn),
      fun i hi ↦ h.ode i (hi.trans_le hn)⟩

/-- The accepted *sampled* score of SP2 must come from the same complete
SP1 replay that starts correctly and passes the terminal test. -/
theorem sampled_verified_iff {trial : P → Trial E U} {length : P → ℕ} {target : Set E} :
    (O.offline j trial length target false).Verified (p, d) ↔
      O.Valid p ∧ length p = O.steps ∧ O.Solves p (trial p) ∧ O.Reaches (trial p) target ∧
        ∃ k < O.steps, O.ScoredHold j p (trial p) k d := by
  change (O.Valid p ∧ O.InitialOK p) ∧
    (length p = O.steps ∧ O.Solves p (trial p) ∧ O.Reaches (trial p) target) ∧
    (O.sampled j p (trial p) (min (length p) O.steps)).Score d ↔ _
  constructor
  · rintro ⟨⟨hv, _⟩, ⟨hl, hs, ht⟩, hd⟩
    rw [hl, min_self] at hd
    exact ⟨hv, hl, hs, ht, (hs.sampled_score_iff le_rfl).mp hd⟩
  · rintro ⟨hv, hl, hs, ht, hd⟩
    refine ⟨⟨hv, hs.screened⟩, ⟨hl, hs, ht⟩, ?_⟩
    rw [hl, min_self]
    exact (hs.sampled_score_iff le_rfl).mpr hd

/-- Change the single nonnegative slack penalty for a whole SP1 instance. -/
def reweight (O : Online P E U J) (w : ℝ) (hw : 0 ≤ w) : Online P E U J :=
  { O with weight := w, weight_nonneg := hw }

variable {w : ℝ} (hw : 0 ≤ w) {y : ℝ × E} {z z' : U × ℝ}

/-- At the same state the whole feasible set, including slack, is unchanged. -/
theorem reweight_feasibleSet :
    ((O.reweight w hw).problem p y).feasibleSet = (O.problem p y).feasibleSet := rfl

/-- A fixed record has exactly the same observation under either weight. -/
theorem reweight_sampled :
    (O.reweight w hw).sampled j p r n = O.sampled j p r n := rfl

/-- Pointwise change in (5.3) at the same decision, including zero slack. -/
theorem reweight_cost_sub :
    ((O.reweight w hw).problem p y).cost z - (O.problem p y).cost z =
      (w - O.weight) * z.2 ^ 2 := by
  change O.C ‖z.1‖ + w * z.2 ^ 2 - (O.C ‖z.1‖ + O.weight * z.2 ^ 2) = _
  ring

/-- Comparing global minimizers at a common state, a strictly larger
penalty cannot increase squared slack. Neither uniqueness nor convexity is needed. -/
theorem reweight_optimal_slack_sq_le (hlt : O.weight < w)
    (h : (O.problem p y).IsOptimal z)
    (h' : ((O.reweight w hw).problem p y).IsOptimal z') :
    z'.2 ^ 2 ≤ z.2 ^ 2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  rw [← reweight_cost_sub (O := O) (p := p) (y := y) hw,
      ← reweight_cost_sub (O := O) (p := p) (y := y) hw]
  exact sub_le_sub (h'.2 z h.1) (h.2 z' h'.1)

end SafeAutonomyCBF.Learning.Online
