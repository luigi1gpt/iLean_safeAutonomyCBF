module

public import ILeanSafeAutonomyCBF.Learning.ParameterSearch

set_option linter.style.header false

/-! # Algorithm 1: priority, measured estimates and checked fallback

The recorded perturbation depends on the remaining budget and the incumbent.
An absent estimate consumes a round. A measured zero stops before either LP.
The LP minimizer need not be unique. A failed guided screening or replay permits
one box-only retry with the same objective and step, subject to fresh validation.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.Learning.Search

variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {L : Search P} {A : Offline P} {axis : ι → P} {h : ι → ℝ}
  {n : ℕ} {x y z : P × ℝ} {p q : P} {g : P →L[ℝ] ℝ}

/-- Absence is exactly failure of all recorded coordinate measurements. -/
theorem UsesSecants.none_iff (m : L.UsesSecants A axis h n x) :
    L.estimate n x.1 = none ↔ ¬ ∃ i s, Secant A x (axis i) (h i) s := by
  unfold UsesSecants at m
  cases he : L.estimate n x.1 with
  | none => simp only [he] at m; exact iff_of_true rfl m
  | some g => simp only [he] at m; exact iff_of_false (by simp) (not_not.mpr m.1)

/-- At least one coordinate is measured. Missing entries are filled with zero. -/
theorem UsesSecants.components (m : L.UsesSecants A axis h n x)
    (live : L.estimate n x.1 = some g) :
    (∃ i, Secant A x (axis i) (h i) (g (axis i))) ∧
    ∀ i, Secant A x (axis i) (h i) (g (axis i)) ∨
      (¬ ∃ s, Secant A x (axis i) (h i) s) ∧ g (axis i) = 0 := by
  unfold UsesSecants at m
  simp only [live] at m
  obtain ⟨⟨i, hi⟩, hall⟩ := m
  exact ⟨⟨i, (hall i).resolve_right (fun he ↦ he.1 hi)⟩, hall⟩

/-- For separating axes it suffices that all available differences vanish.
The hypothesis of a present estimate excludes the vacuous all-missing case. -/
theorem UsesSecants.flat_iff (m : L.UsesSecants A axis h n x)
    (live : L.estimate n x.1 = some g)
    (total : ∀ f : P →L[ℝ] ℝ, (∀ i, f (axis i) = 0) → f = 0) :
    g = 0 ↔ ∀ i s, Secant A x (axis i) (h i) s → s = 0 := by
  have hc := (m.components live).2
  constructor
  · rintro rfl i s ⟨hh, d, hd, hs⟩
    obtain ⟨_, e, he, hz⟩ := (hc i).resolve_right
      (fun hmiss ↦ hmiss.1 ⟨s, hh, d, hd, hs⟩)
    rw [show d = e from hd.2.2.unique he.2.2] at hs
    exact hs.trans hz.symm
  · intro hz
    exact total _ fun i ↦ (hc i).elim (hz i _) And.right

/-- Why the final proposed parameter cannot replace the incumbent. -/
inductive Rejection (A : Offline P) (x : P × ℝ) (p : P) : Prop
  | outside (out : p ∉ A.domain)
  | failed (dom : p ∈ A.domain) (fail : ¬ A.success p)
  | unscored (dom : p ∈ A.domain) (ok : A.success p)
      (absent : ¬ ∃ d, (A.observe p).Score d)
  | worse {d : ℝ} (verified : A.Verified (p, d)) (increase : x.2 < d)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The four reasons are exhaustive. Score uniqueness rules out a second,
better score at a point with an increased score. -/
theorem rejection_iff :
    Rejection A x p ↔ ¬ ∃ d, Improves A x (p, d) := by
  constructor
  · rintro h ⟨d, hd, hle⟩
    cases h with
    | outside out => exact out hd.1
    | failed _ fail => exact fail hd.2.1
    | unscored _ _ absent => exact absent ⟨d, hd.2.2⟩
    | @worse e hv inc =>
      rw [show e = d from hv.2.2.unique hd.2.2] at inc
      exact inc.not_ge hle
  · intro h
    by_cases dom : p ∈ A.domain
    · by_cases ok : A.success p
      · by_cases score : ∃ d, (A.observe p).Score d
        · obtain ⟨d, hd⟩ := score
          have hv : A.Verified (p, d) := ⟨dom, ok, hd⟩
          exact .worse hv (lt_of_not_ge fun le ↦ h ⟨d, hv, le⟩)
        · exact .unscored dom ok score
      · exact .failed dom ok
    · exact .outside dom

/-- Branches of the LP step. The box-only optimizer drops the classifier row
but keeps the estimated functional, the original box and the step length.
A successful replay with a missing or worse score does not enable a retry. -/
inductive CheckedProposal (L : Search P) (A : Offline P) (k : ℕ) (p q : P) : Prop
  | guided {g v} (live : L.estimate k p = some g)
      (opt : MinimizesSlope (guidedDirections L.H L.β L.box p) g v)
      (dom : p + L.step • v ∈ A.domain) (ok : A.success (p + L.step • v))
      (eq : q = p + L.step • v)
  | retry {g v w} (live : L.estimate k p = some g)
      (opt : MinimizesSlope (guidedDirections L.H L.β L.box p) g v)
      (fail : ¬ (p + L.step • v ∈ A.domain ∧ A.success (p + L.step • v)))
      (boxMin : MinimizesSlope L.box g w) (eq : q = p + L.step • w)

/-- Naming the two branches leaves the old set of proposals unchanged. -/
theorem checkedProposal_iff : L.CheckedProposal A n p q ↔ L.Proposes A n p q := by
  constructor
  · intro h
    cases h with
    | guided live opt dom ok eq => exact ⟨_, _, live, opt, .inl ⟨dom, ok, eq⟩⟩
    | retry live opt fail hm eq => exact ⟨_, _, live, opt, .inr ⟨fail, _, hm, eq⟩⟩
  · rintro ⟨g, v, live, opt, rest⟩
    rcases rest with ⟨dom, ok, eq⟩ | ⟨fail, w, hm, eq⟩
    · exact .guided live opt dom ok eq
    · exact .retry live opt fail hm eq

variable (L A) (axis : ι → P) (perturb : ℕ → P → ι → ℝ)

/-- Each visited round carries its own measurement contract. The blocked
case consumes one round only if neither branch yields any proposal. -/
inductive StrictRun : ℕ → P × ℝ → P × ℝ → Prop
  | done (x : P × ℝ) : StrictRun 0 x x
  | missing {n : ℕ} {x z : P × ℝ}
      (m : L.UsesSecants A axis (perturb (n + 1) x.1) (n + 1) x)
      (empty : L.estimate (n + 1) x.1 = none) (tail : StrictRun n x z) :
      StrictRun (n + 1) x z
  | stationary {n : ℕ} {x : P × ℝ}
      (m : L.UsesSecants A axis (perturb (n + 1) x.1) (n + 1) x)
      (flat : L.estimate (n + 1) x.1 = some 0) : StrictRun (n + 1) x x
  | blocked {n : ℕ} {x z : P × ℝ} {g : P →L[ℝ] ℝ}
      (m : L.UsesSecants A axis (perturb (n + 1) x.1) (n + 1) x)
      (live : L.estimate (n + 1) x.1 = some g) (nz : g ≠ 0)
      (noProposal : ¬ ∃ p, L.Proposes A (n + 1) x.1 p) (tail : StrictRun n x z) :
      StrictRun (n + 1) x z
  | stop {n : ℕ} {x : P × ℝ} {p : P} {g : P →L[ℝ] ℝ}
      (m : L.UsesSecants A axis (perturb (n + 1) x.1) (n + 1) x)
      (live : L.estimate (n + 1) x.1 = some g) (nz : g ≠ 0)
      (proposal : L.CheckedProposal A (n + 1) x.1 p) (reject : Rejection A x p) :
      StrictRun (n + 1) x x
  | update {n : ℕ} {x y z : P × ℝ} {g : P →L[ℝ] ℝ}
      (m : L.UsesSecants A axis (perturb (n + 1) x.1) (n + 1) x)
      (live : L.estimate (n + 1) x.1 = some g) (nz : g ≠ 0)
      (proposal : L.CheckedProposal A (n + 1) x.1 y.1)
      (check : Improves A x y) (tail : StrictRun n y z) : StrictRun (n + 1) x z

variable {L A axis perturb}

/-- Forget the extra evidence, preserving budget and both endpoints. -/
theorem StrictRun.toRun (hr : L.StrictRun A axis perturb n x z) : L.Run A n x z := by
  induction hr with
  | done => exact .done _
  | missing _ empty _ ih =>
    refine .skip ?_ ih
    rintro ⟨_, _, _, live, _⟩
    simp [empty] at live
  | stationary _ flat => exact .stationary flat
  | blocked _ _ _ noProposal _ ih => exact .skip noProposal ih
  | stop _ _ _ prop reject => exact .stop (checkedProposal_iff.mp prop) (rejection_iff.mp reject)
  | update _ _ _ prop check _ ih => exact .update (checkedProposal_iff.mp prop) check ih

/-- A present zero estimate has priority even if an improving LP solution exists. -/
theorem StrictRun.zero_result (hr : L.StrictRun A axis perturb (n + 1) x z)
    (flat : L.estimate (n + 1) x.1 = some 0) : z = x := by
  cases hr with
  | missing _ empty => simp [empty] at flat
  | stationary | stop => rfl
  | blocked _ live nz | update _ live nz => exact (nz (Option.some.inj (live.symm.trans flat))).elim

/-- Missing measurements consume exactly one round, keeping the same incumbent. -/
theorem missing_iff (m : L.UsesSecants A axis (perturb (n + 1) x.1) (n + 1) x)
    (empty : L.estimate (n + 1) x.1 = none) :
    L.StrictRun A axis perturb (n + 1) x z ↔ L.StrictRun A axis perturb n x z := by
  refine ⟨fun hr ↦ ?_, .missing m empty⟩
  cases hr with
  | missing _ _ tail => exact tail
  | stationary _ live | blocked _ live | stop _ live | update _ live => simp [empty] at live

/-- Both the guided point and a fallback must pass the same fresh check. -/
theorem StrictRun.verified (hr : L.StrictRun A axis perturb n x z) (hx : A.Verified x) :
    A.Verified z ∧ z.2 ≤ x.2 :=
  hr.toRun.verified hx

/-- A verified global optimum is retained in value, with ties allowed. -/
theorem StrictRun.preserve_best (hr : L.StrictRun A axis perturb n x z)
    (hx : Offline.Best A.Verified x) : Offline.Best A.Verified z ∧ z.2 = x.2 :=
  hr.toRun.preserve_best hx

/-- Sufficient data for a run at every finite budget: the estimator is consistent
at verified incumbents, including any that might be reached after an update. -/
theorem exists_strictRun (consistent : ∀ k y, A.Verified y →
    L.UsesSecants A axis (perturb (k + 1) y.1) (k + 1) y)
    (n : ℕ) (hx : A.Verified x) : ∃ z, L.StrictRun A axis perturb n x z := by
  induction n generalizing x with
  | zero => exact ⟨_, .done _⟩
  | succ n ih =>
    have m := consistent n x hx
    cases live : L.estimate (n + 1) x.1 with
    | none =>
      obtain ⟨z, hz⟩ := ih hx
      exact ⟨_, .missing m live hz⟩
    | some g =>
      by_cases flat : g = 0
      · exact ⟨_, .stationary m (by rw [live, flat])⟩
      by_cases available : ∃ p, L.Proposes A (n + 1) x.1 p
      · obtain ⟨p, hp⟩ := available
        have prop := checkedProposal_iff.mpr hp
        by_cases ok : ∃ d, Improves A x (p, d)
        · obtain ⟨d, hd⟩ := ok
          obtain ⟨z, hz⟩ := ih hd.1
          exact ⟨_, .update (y := (p, d)) m live flat prop hd hz⟩
        · exact ⟨_, .stop m live flat prop (rejection_iff.mpr ok)⟩
      · obtain ⟨z, hz⟩ := ih hx
        exact ⟨_, .blocked m live flat available hz⟩

/-- Evidence for the two labelled data sets, the verified seed and the loop.
No claim of fitting, generalization or random sampling follows from balance. -/
structure AlgorithmOne (L : Search P) (A : Offline P) (axis : ι → P)
    (perturb : ℕ → P → ι → ℝ) {a b : ℕ}
    (trainPos trainNeg : Fin a → P) (testPos testNeg : Fin b → P)
    (n : ℕ) (x z : P × ℝ) : Prop where
  training : Balanced A a trainPos trainNeg
  testing : Balanced A b testPos testNeg
  initial : A.Verified x
  run : L.StrictRun A axis perturb n x z

/-- The full evidence package discharges the necessary seed assumption. -/
theorem AlgorithmOne.verified {a b : ℕ} {tp tn : Fin a → P} {vp vn : Fin b → P}
    (h : L.AlgorithmOne A axis perturb tp tn vp vn n x z) :
    A.Verified z ∧ z.2 ≤ x.2 :=
  h.run.verified h.initial

end SafeAutonomyCBF.Learning.Search
