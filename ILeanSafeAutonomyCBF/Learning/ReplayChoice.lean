module

public import ILeanSafeAutonomyCBF.Learning.Horizon

set_option linter.style.header false

/-!
# Which optimal replay supplies a training label? (§§5.2.3–5.2.4)

The rule filters physical inputs **after** optimization. It never changes
the feasible set of a terminal QP. Use `anyInput` to recover the original
evidence, or `useInput pick` to evaluate a single tie-breaking policy.
Only the holds before the final call require optimizers and solutions.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning.Online

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (O : Online P E U J)

/-- Do not restrict optimizer choices. -/
def anyInput (_ : ℕ) (_ : E) (_ : U) : Prop := True

/-- The same state at the same tick must use the same physical input. -/
def useInput (pick : ℕ → E → U) (i : ℕ) (y : E) (u : U) : Prop := u = pick i y

/-- An actual optimal window respecting a given tie-breaking rule. -/
structure Follows (θ : P) (old : Option (StateClassifier E J)) (x : E)
    (rule : ℕ → E → U → Prop) (r : Trial E U) (k : ℕ) : Prop
    extends O.Window θ old x r k where
  chosen : ∀ i < k, rule i (r.x (O.τ.tick i)) (r.z i).1

/-- The last call checks feasibility only. An unexecutable choice never
counts as a negative verdict. -/
def ReplayLabel (θ : P) (n : ℕ) (old : Option (StateClassifier E J)) (x : E)
    (rule : ℕ → E → U → Prop) (ℓ : ℤ) (q : ℕ) : Prop :=
  ∃ k < n, q = k + 1 ∧ ∃ r, O.Follows θ old x rule r k ∧
    ((ℓ = 1 ∧ q = n ∧ (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible) ∨
      (ℓ = -1 ∧ ¬ (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible))

/-- Uniqueness is needed only at reachable preterminal decisions, and
only for the input applied to the plant. Slack values may differ. -/
def UniqueReplayInputs (θ : P) (n : ℕ) (old : Option (StateClassifier E J)) (x : E)
    (rule : ℕ → E → U → Prop) : Prop :=
  ∀ i, i + 1 < n → ∀ r, O.Follows θ old x rule r i →
    let y := r.x (O.τ.tick i)
    ∀ z w, (O.feedbackProblem θ old (O.τ.tick i, y)).IsOptimal z → rule i y z.1 →
      (O.feedbackProblem θ old (O.τ.tick i, y)).IsOptimal w → rule i y w.1 → z.1 = w.1

/-- At a feasible preterminal call there is a permitted optimizer and
a solution for that very input over the entire hold. -/
def CanAdvance (θ : P) (n : ℕ) (old : Option (StateClassifier E J)) (x : E)
    (rule : ℕ → E → U → Prop) : Prop :=
  ∀ i, i + 1 < n → ∀ r, O.Follows θ old x rule r i →
    let y := r.x (O.τ.tick i)
    let Q := O.feedbackProblem θ old (O.τ.tick i, y)
    Q.IsFeasible → ∃ z, Q.IsOptimal z ∧ rule i y z.1 ∧
      ∃ f, f (O.τ.tick i) = y ∧ IsSolutionOn (O.S.closedLoop fun _ ↦ z.1) f
        (Icc (O.τ.tick i) (O.τ.tick (i + 1)))

variable {O} {θ : P} {n k m q q' : ℕ} {old : Option (StateClassifier E J)}
  {x : E} {rule : ℕ → E → U → Prop} {ℓ ℓ' : ℤ} {r s : Trial E U}

/-- Forget the rule, retaining the actual sign and number of calls. -/
theorem ReplayLabel.feedbackLabel (h : O.ReplayLabel θ n old x rule ℓ q) :
    O.feedbackLabel θ n old x ℓ q := by
  obtain ⟨k, hk, he, r, hr, hv⟩ := h
  exact ⟨k, hk, he, r, hr.start, hr.optimal, hr.ode, hv⟩

/-- Without a tie-breaker the existing training predicate is recovered exactly. -/
theorem replayLabel_any_iff :
    O.ReplayLabel θ n old x anyInput ℓ q ↔ O.feedbackLabel θ n old x ℓ q := by
  refine ⟨ReplayLabel.feedbackLabel, ?_⟩
  rintro ⟨k, hk, he, r, hs, ho, hd, hv⟩
  exact ⟨k, hk, he, r, ⟨⟨hs, ho, hd⟩, fun _ _ ↦ trivial⟩, hv⟩

/-- A fixed policy resolves ties, without guaranteeing that it selects
an optimizer or that its trajectory exists. -/
theorem uniqueReplayInputs_useInput (pick : ℕ → E → U) :
    O.UniqueReplayInputs θ n old x (useInput pick) := by
  intro i _ r _ y z w _ hz _ hw
  exact Eq.trans hz (Eq.symm hw)

private theorem Follows.prefix (h : O.Follows θ old x rule r k) (hi : m ≤ k) :
    O.Follows θ old x rule r m :=
  ⟨⟨h.start, fun i h' ↦ h.optimal i (h'.trans_le hi),
    fun i h' ↦ h.ode i (h'.trans_le hi)⟩, fun i h' ↦ h.chosen i (h'.trans_le hi)⟩

/-- The common part of two such replays agrees even between samples. -/
theorem UniqueReplayInputs.eqOn (hu : O.UniqueReplayInputs θ n old x rule)
    (hr : O.Follows θ old x rule r k) (hs : O.Follows θ old x rule s m)
    {i : ℕ} (hi : i < n) (hk : i ≤ k) (hm : i ≤ m) :
    EqOn r.x s.x (Icc (O.τ.tick 0) (O.τ.tick i)) := by
  induction i with
  | zero =>
    rw [Icc_self]
    rintro _ rfl
    exact hr.start.trans hs.start.symm
  | succ i ih =>
    have prev := ih (by omega) (by omega) (by omega)
    have he := prev (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.zero_le i)))
    have so := hs.optimal i hm
    have sc := hs.chosen i hm
    rw [← he] at so sc
    have hz := hu i hi r (hr.prefix (by omega)) _ _ (hr.optimal i hk) (hr.chosen i hk) so sc
    have hd := hr.ode i hk
    rw [hz] at hd
    intro t ht
    rcases le_total t (O.τ.tick i) with h | h
    · exact prev ⟨ht.1, h⟩
    · exact ControlAffineSystem.constantInput_unique hd (hs.ode i hm) he ⟨h, ht.2⟩

private theorem ReplayLabel.not_earlier (hu : O.UniqueReplayInputs θ n old x rule)
    (hk : k < n) (hr : O.Follows θ old x rule r k) (hs : O.Follows θ old x rule s m)
    (hf : ¬ (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible) :
    m ≤ k := by
  by_contra! h
  have he := hu.eqOn hr hs hk le_rfl h.le
    (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.zero_le k)))
  rw [he] at hf
  exact hf ⟨_, (hs.optimal k h).1⟩

/-- Both the terminal sign and the first stopping call are independent
of the recorded trial under the same rule. No existence premise is needed. -/
theorem ReplayLabel.unique (a : O.ReplayLabel θ n old x rule ℓ q)
    (b : O.ReplayLabel θ n old x rule ℓ' q') (hu : O.UniqueReplayInputs θ n old x rule) :
    ℓ = ℓ' ∧ q = q' := by
  obtain ⟨k, hk, rfl, r, hr, h⟩ := a
  obtain ⟨m, hm, rfl, s, hs, g⟩ := b
  have le : m ≤ k := h.elim (fun hp ↦ by have := hp.2.1; omega)
    (fun hn ↦ not_earlier hu hk hr hs hn.2)
  have ge : k ≤ m := g.elim (fun hp ↦ by have := hp.2.1; omega)
    (fun hn ↦ not_earlier hu hm hs hr hn.2)
  obtain rfl := le.antisymm ge
  have he := hu.eqOn hr hs hk le_rfl le_rfl
    (right_mem_Icc.mpr (O.τ.strict.monotone (Nat.zero_le _)))
  rw [he] at h
  refine ⟨?_, rfl⟩
  rcases h with h | h <;> rcases g with g | g
  · exact h.1.trans g.1.symm
  · exact (g.2 h.2.2).elim
  · exact (h.2 g.2.2).elim
  · exact h.1.trans g.1.symm

/-- Original training labels are unambiguous if all admitted optimal
decisions at reachable preterminal points agree on the physical input. -/
theorem feedbackLabel_unique (hu : O.UniqueReplayInputs θ n old x anyInput)
    (a : O.feedbackLabel θ n old x ℓ q) (b : O.feedbackLabel θ n old x ℓ' q') :
    ℓ = ℓ' ∧ q = q' :=
  (replayLabel_any_iff.mpr a).unique (replayLabel_any_iff.mpr b) hu

/-- A negative trial excludes *every* successful baseline trial under
physical-input uniqueness, extending the single-trial exclusion. -/
theorem QPLabel.not_hasQPPath (h : O.QPLabel θ n x r (-1))
    (hu : O.UniqueReplayInputs θ n none x anyInput) : ¬ O.HasQPPath θ n x := by
  intro hp
  obtain ⟨_, ha⟩ := feedbackLabel_none_iff.mpr ⟨r, h⟩
  obtain ⟨_, hb⟩ := feedbackLabel_none_iff.mpr hp
  exact (by decide : (-1 : ℤ) ≠ 1) (feedbackLabel_unique hu ha hb).1

/-- Applying the same protocol to repeated observations of one state
gives the same sign and number of calls, even with distinct draw IDs. -/
theorem recorded_agree {I : Type*} {b : Feedback.Batch I E}
    {p : Feedback.Protocol I E (StateClassifier E J)} {i j : I}
    (hr : p.Recorded old b)
    (hl : ∀ y a k, p.label old y a k → O.ReplayLabel θ n old y rule a k)
    (hi : i ∈ b.rows) (hj : j ∈ b.rows) (he : b.state i = b.state j)
    (hu : O.UniqueReplayInputs θ n old (b.state i) rule) :
    b.sign i = b.sign j ∧ b.queries i = b.queries j := by
  have a := hl _ _ _ (hr.valid i hi).2.2.2.2
  have d := hl _ _ _ (hr.valid j hj).2.2.2.2
  rw [← he] at d
  exact ReplayLabel.unique a d hu

private theorem solution_congr {F : ℝ × E → E} {f g : ℝ → E} {T : Set ℝ}
    (h : IsSolutionOn F f T) (eq : EqOn g f T) : IsSolutionOn F g T := by
  intro t ht
  rw [eq ht]
  exact (h t ht).congr (fun _ hs ↦ eq hs) (eq ht)

/-- Join the old and new closed segments at their common state.
Each segment retains its own one-sided derivative at the switch. -/
private theorem Follows.extend (h : O.Follows θ old x rule r k) {z : U × ℝ} {f : ℝ → E}
    (ho : (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsOptimal z)
    (hc : rule k (r.x (O.τ.tick k)) z.1) (he : f (O.τ.tick k) = r.x (O.τ.tick k))
    (hd : IsSolutionOn (O.S.closedLoop fun _ ↦ z.1) f (Icc (O.τ.tick k) (O.τ.tick (k + 1)))) :
    ∃ s, O.Follows θ old x rule s (k + 1) := by
  let s : Trial E U :=
    ⟨fun t ↦ if t ≤ O.τ.tick k then r.x t else f t,
      fun i ↦ if i < k then r.z i else z⟩
  have left (t) (ht : t ≤ O.τ.tick k) : s.x t = r.x t := ite_eq_left ht
  have right (t) (ht : O.τ.tick k ≤ t) : s.x t = f t := by
    rcases ht.eq_or_lt with rfl | hlt
    · exact (left _ le_rfl).trans he.symm
    · exact ite_eq_right hlt.not_ge
  have last : s.z k = z := ite_eq_right (lt_irrefl k)
  have prior (i) (hi : i < k) : s.z i = r.z i := ite_eq_left hi
  have step (i) (hi : i < k + 1) :
      (O.feedbackProblem θ old (O.τ.tick i, s.x (O.τ.tick i))).IsOptimal (s.z i) ∧
        rule i (s.x (O.τ.tick i)) (s.z i).1 := by
    rw [left _ (O.τ.strict.monotone (Nat.le_of_lt_succ hi))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · rw [last]
      exact ⟨ho, hc⟩
    · rw [prior _ lt]
      exact ⟨h.optimal i lt, h.chosen i lt⟩
  refine ⟨s, ⟨⟨(left _ (O.τ.strict.monotone (Nat.zero_le _))).trans h.start,
    fun i hi ↦ (step i hi).1, ?_⟩, fun i hi ↦ (step i hi).2⟩⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
  · rw [last]
    exact solution_congr hd fun t ht ↦ right t ht.1
  · rw [prior _ lt]
    exact solution_congr (h.ode i lt) fun t ht ↦ left _ (ht.2.trans (O.τ.strict.monotone lt))

/-- With compact inputs and continuous cost, the unrestricted rule
only needs an existence proof for holds of actual preterminal optimizers. -/
theorem canAdvance_of_compact (hd : IsCompact O.S.inputs) (hc : Continuous O.C)
    (hold : ∀ i, i + 1 < n → ∀ r, O.Window θ old x r i →
      ∀ z, (O.feedbackProblem θ old (O.τ.tick i, r.x (O.τ.tick i))).IsOptimal z →
        ∃ f, f (O.τ.tick i) = r.x (O.τ.tick i) ∧ IsSolutionOn (O.S.closedLoop fun _ ↦ z.1) f
          (Icc (O.τ.tick i) (O.τ.tick (i + 1)))) :
    O.CanAdvance θ n old x anyInput := by
  intro i hi r hr y Q hq
  have opt : Q.HasOptimum := by
    dsimp [Q, feedbackProblem] at hq ⊢
    cases old with
    | none => exact (hasOptimum_iff hd hc).mpr (isFeasible_iff.mp hq)
    | some C => exact (augmented_hasOptimum_iff hd hc).mpr (augmented_isFeasible_iff.mp hq)
  obtain ⟨z, hz⟩ := opt
  exact ⟨z, hz, trivial, hold i hi r hr.toWindow z hz⟩

/-- Construct a verdict at every positive depth by advancing only as
far as necessary. The final call needs neither a minimizer nor a hold. -/
theorem CanAdvance.exists_label (ha : O.CanAdvance θ n old x rule) (hn : 0 < n) :
    ∃ ℓ q, O.ReplayLabel θ n old x rule ℓ q := by
  have reach (k : ℕ) (hk : k < n) : (∃ q, O.ReplayLabel θ n old x rule (-1) q) ∨
      ∃ r, O.Follows θ old x rule r k := by
    induction k with
    | zero =>
      exact .inr ⟨⟨fun _ ↦ x, fun _ ↦ 0⟩, ⟨⟨rfl, by simp, by simp⟩, by simp⟩⟩
    | succ k ih =>
      rcases ih (by omega) with stop | ⟨r, hr⟩
      · exact .inl stop
      by_cases hf : (O.feedbackProblem θ old (O.τ.tick k, r.x (O.τ.tick k))).IsFeasible
      · obtain ⟨_, ho, hc, _, he, hd⟩ := ha k hk r hr hf
        exact .inr (hr.extend ho hc he hd)
      · exact .inl ⟨_, k, by omega, rfl, r, hr, .inr ⟨rfl, hf⟩⟩
  rcases reach (n - 1) (by omega) with stop | ⟨r, hr⟩
  · exact ⟨_, stop⟩
  by_cases hf : (O.feedbackProblem θ old (O.τ.tick (n - 1), r.x (O.τ.tick (n - 1)))).IsFeasible
  · exact ⟨1, n, n - 1, by omega, by omega, r, hr, .inl ⟨rfl, rfl, hf⟩⟩
  · exact ⟨-1, n, n - 1, by omega, by omega, r, hr, .inr ⟨rfl, hf⟩⟩

/-- A total, single-valued recorded outcome. This says nothing about
the uniqueness of slack values or the unconstrained tail of a trial. -/
theorem CanAdvance.existsUnique (ha : O.CanAdvance θ n old x rule)
    (hu : O.UniqueReplayInputs θ n old x rule) (hn : 0 < n) :
    ∃! out : ℤ × ℕ, O.ReplayLabel θ n old x rule out.1 out.2 := by
  obtain ⟨a, b, h⟩ := ha.exists_label hn
  refine ⟨(a, b), h, fun _ he ↦ ?_⟩
  exact Prod.ext (he.unique h hu).1 (he.unique h hu).2

/-- Coverage and physical-input uniqueness suffice to identify the
absence of a successful path with an actual negative trial. -/
theorem negative_iff_not_hasQPPath (ha : O.CanAdvance θ n none x anyInput)
    (hu : O.UniqueReplayInputs θ n none x anyInput) (hn : 0 < n) :
    (∃ r, O.QPLabel θ n x r (-1)) ↔ ¬ O.HasQPPath θ n x := by
  refine ⟨fun ⟨_, h⟩ ↦ h.not_hasQPPath hu, fun h ↦ ?_⟩
  obtain ⟨ℓ, q, hq⟩ := ha.exists_label hn
  have hv := hq.feedbackLabel
  have sign : ℓ = 1 ∨ ℓ = -1 := by
    obtain ⟨_, _, _, _, _, _, _, g⟩ := hv
    exact g.imp And.left And.left
  rcases sign with rfl | rfl
  · exact (h (feedbackLabel_none_iff.mp ⟨q, hv⟩)).elim
  · exact feedbackLabel_none_iff.mp ⟨q, hv⟩

/-- A raw record can always be explained by *some* policy, which may
depend on that record. This does not exhibit one policy for a whole batch. -/
theorem feedbackLabel_iff_exists_pick :
    O.feedbackLabel θ n old x ℓ q ↔
      ∃ pick, O.ReplayLabel θ n old x (useInput pick) ℓ q := by
  constructor
  · rintro ⟨k, hk, hq, r, h0, ho, hd, hv⟩
    exact ⟨fun i _ ↦ (r.z i).1, k, hk, hq, r, ⟨⟨h0, ho, hd⟩, fun _ _ ↦ rfl⟩, hv⟩
  · rintro ⟨_, h⟩
    exact h.feedbackLabel

/-- Agreement between existential success and all *recorded* outcomes
being positive. Keep a witness so that an empty set of records cannot pass. -/
theorem hasQPPath_iff_all_positive (hu : O.UniqueReplayInputs θ n none x anyInput) :
    O.HasQPPath θ n x ↔ (∃ a k, O.feedbackLabel θ n none x a k) ∧
      ∀ a k, O.feedbackLabel θ n none x a k → a = 1 := by
  constructor
  · intro hp
    obtain ⟨k, h⟩ := feedbackLabel_none_iff.mpr hp
    exact ⟨⟨1, k, h⟩, fun _ _ hv ↦ (feedbackLabel_unique hu hv h).1⟩
  · rintro ⟨⟨a, k, h⟩, hall⟩
    obtain rfl := hall a k h
    exact feedbackLabel_none_iff.mp ⟨k, h⟩

end SafeAutonomyCBF.Learning.Online
