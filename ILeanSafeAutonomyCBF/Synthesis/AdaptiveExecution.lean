module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveSimulation
public import ILeanSafeAutonomyCBF.Synthesis.DisturbedHold

set_option linter.style.header false

/-! # Execution witnesses for sampled penalty programs

A physical input does not determine either the disturbance or the realized
trajectory. Keep both witnesses. Take the endpoint image only after stating
which executions are possible. Checks never participate in reachability.
-/

@[expose] public section

namespace SafeAutonomyCBF.AdaptiveComparison.Sampled

open PACBF

variable {E Z U V Ω H : Type*} {m : ℕ}
  (Q : ℕ → E × Z → Program (U × V) m)
  (flow check : ℕ → E × Z → Choice (U × V) m → Ω → H → Prop)
  (finish : ℕ → H → E × Z)
  (step : ℕ → E × Z → Choice (U × V) m → E × Z → Prop)

/-- Keep the disturbance and the execution even when distinct paths share
a terminal state. Supply the actual solution relation as `flow`. -/
def penaltyRuns : Sampled E U Z (Choice (U × V) m) (Ω × H) where
  feasible i x := (Q i x).IsFeasible
  optimal i x := (Q i x).IsOptimal
  command z := z.1.1
  run i x z w := flow i x z w.1 w.2
  valid i x z w := check i x z w.1 w.2
  next i w := finish i w.2

/-- The endpoint image forgets the paths, but never filters by validity. -/
def endpoints (i : ℕ) (x : E × Z) (z : Choice (U × V) m) (y : E × Z) : Prop :=
  ∃ ω h, flow i x z ω h ∧ finish i h = y

/-- Check a local obligation at every optimal decision reached through
a prefix of actual executions, including those that failed a safety test.
No obligation at a terminal node, no existence claims. -/
def Along (p : ℕ → E × Z → Choice (U × V) m → Prop) : ℕ → ℕ → E × Z → Prop
  | 0, _, _ => True
  | n + 1, i, x => ∀ z, (Q i x).IsOptimal z → p i x z ∧
      ∀ ω h, flow i x z ω h → Along p n (i + 1) (finish i h)

/-- The recorded successor relation may overapproximate the physical endpoints. -/
def Covers : ℕ → ℕ → E × Z → Prop :=
  Along Q flow finish fun i x z ↦ ∀ ω h, flow i x z ω h → step i x z (finish i h)

/-- Even two trajectories that merge at the next sample must pass separately. -/
def AllValid : ℕ → ℕ → E × Z → Prop :=
  Along Q flow finish fun i x z ↦ ∀ ω h, flow i x z ω h → check i x z ω h

/-- A different realized path may be needed for each disturbance. -/
def Realizable : ℕ → ℕ → E × Z → Prop :=
  Along Q flow finish fun i x z ↦ ∀ ω, ∃ h, flow i x z ω h

/-- Every optimizer must admit a solution for every disturbance, and
each such solution must pass its own checks and permit continuation.
Use a nonempty disturbance type, e.g. Unit for deterministic dynamics. -/
def RobustOptimal : ℕ → ℕ → E × Z → Prop
  | 0, k, x => (Q k x).IsFeasible
  | n + 1, k, x => (∃ z, (Q k x).IsOptimal z) ∧
      ∀ z, (Q k x).IsOptimal z → ∀ ω, (∃ h, flow k x z ω h) ∧
        ∀ h, flow k x z ω h → check k x z ω h ∧ RobustOptimal n (k + 1) (finish k h)

variable {Q flow check finish step} {n k : ℕ} {x : E × Z}

/-- A state tube gives a local way to discharge any of the three
branch obligations without enumerating the disturbance words. -/
theorem along_of_invariant {p : ℕ → E × Z → Choice (U × V) m → Prop}
    (K : ℕ → Set (E × Z)) {T : ℕ}
    (localCheck : ∀ i < T, ∀ a ∈ K i, ∀ z, (Q i a).IsOptimal z → p i a z)
    (closed : ∀ i < T, ∀ a ∈ K i, ∀ z, (Q i a).IsOptimal z →
      ∀ ω h, flow i a z ω h → finish i h ∈ K (i + 1))
    (ht : k + n ≤ T) (hx : x ∈ K k) : Along Q flow finish p n k x := by
  induction n generalizing k x with
  | zero => exact True.intro
  | succ n ih =>
    have hi : k < T := by omega
    exact fun z hz ↦ ⟨localCheck k hi x hx z hz, fun ω h hh ↦
      ih (by omega : k + 1 + n ≤ T) (closed k hi x hx z hz ω h hh)⟩

/-- The endpoint recursion remembers feasibility, while the independent
branch predicate remembers validity throughout each execution. -/
theorem penaltyRuns_iff :
    (penaltyRuns Q flow check finish).AllRuns n k x ↔
      Program.Recursive Q (endpoints flow finish) n k x ∧ AllValid Q flow check finish n k x := by
  induction n generalizing k x with
  | zero => exact ⟨fun h ↦ ⟨h, True.intro⟩, fun h ↦ h.1⟩
  | succ n ih =>
    constructor
    · intro ha
      refine ⟨⟨ha.1, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
      · obtain ⟨⟨ω, h⟩, hh⟩ := (ha.2 z hz).1
        refine ⟨⟨finish k h, ω, h, hh, rfl⟩, ?_⟩
        rintro _ ⟨w, f, hf, rfl⟩
        exact (ih.mp (((ha.2 z hz).2 (w, f) hf).2)).1
      · exact ⟨fun ω h hh ↦ ((ha.2 z hz).2 (ω, h) hh).1,
          fun ω h hh ↦ (ih.mp (((ha.2 z hz).2 (ω, h) hh).2)).2⟩
    · rintro ⟨hr, hv⟩
      refine ⟨hr.1, fun z hz ↦ ?_⟩
      obtain ⟨_, ω, h, hh, _⟩ := (hr.2 z hz).1
      refine ⟨⟨(ω, h), hh⟩, ?_⟩
      rintro ⟨w, f⟩ hf
      exact ⟨(hv z hz).1 w f hf,
        ih.mpr ⟨(hr.2 z hz).2 _ ⟨w, f, hf, rfl⟩, (hv z hz).2 w f hf⟩⟩

/-- Quantification over all existing pairs does not by itself give
a solution for a prescribed disturbance. -/
theorem robustOptimal_iff [Nonempty Ω] :
    RobustOptimal Q flow check finish n k x ↔
      (penaltyRuns Q flow check finish).AllRuns n k x ∧ Realizable Q flow finish n k x := by
  induction n generalizing k x with
  | zero => exact ⟨fun h ↦ ⟨h, True.intro⟩, fun h ↦ h.1⟩
  | succ n ih =>
    constructor
    · intro hr
      refine ⟨⟨hr.1, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
      · obtain ⟨ω⟩ := ‹Nonempty Ω›
        obtain ⟨h, hh⟩ := (hr.2 z hz ω).1
        refine ⟨⟨(ω, h), hh⟩, ?_⟩
        rintro ⟨w, f⟩ hf
        obtain ⟨hv, hn⟩ := (hr.2 z hz w).2 f hf
        exact ⟨hv, (ih.mp hn).1⟩
      · exact ⟨fun ω ↦ (hr.2 z hz ω).1, fun ω h hh ↦
          (ih.mp (((hr.2 z hz ω).2 h hh).2)).2⟩
    · rintro ⟨ha, he⟩
      refine ⟨ha.1, fun z hz ω ↦ ⟨(he z hz).1 ω, fun h hh ↦ ?_⟩⟩
      obtain ⟨hv, hn⟩ := (ha.2 z hz).2 (ω, h) hh
      exact ⟨hv, ih.mpr ⟨hn, (he z hz).2 ω h hh⟩⟩

/-- In particular all optimal branches pass, without changing the decision. -/
theorem RobustOptimal.allRuns [Nonempty Ω] (h : RobustOptimal Q flow check finish n k x) :
    (penaltyRuns Q flow check finish).AllRuns n k x :=
  (robustOptimal_iff.mp h).1

/-- An endpoint proof over an overapproximation suffices if every real
branch is covered, checked and realizable for each disturbance. -/
theorem robustOptimal_of_coverage [Nonempty Ω]
    (hr : Program.Recursive Q step n k x)
    (hc : Covers Q flow finish step n k x)
    (hv : AllValid Q flow check finish n k x)
    (he : Realizable Q flow finish n k x) :
    RobustOptimal Q flow check finish n k x := by
  apply robustOptimal_iff.mpr
  refine ⟨penaltyRuns_iff.mpr ⟨?_, hv⟩, he⟩
  clear hv
  induction n generalizing k x with
  | zero => exact hr
  | succ n ih =>
    refine ⟨hr.1, fun z hz ↦ ?_⟩
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    obtain ⟨h, hh⟩ := (he z hz).1 ω
    refine ⟨⟨finish k h, ω, h, hh, rfl⟩, ?_⟩
    rintro _ ⟨w, f, hf, rfl⟩
    exact ih ((hr.2 z hz).2 _ ((hc z hz).1 w f hf)) ((hc z hz).2 w f hf)
      ((he z hz).2 w f hf)

/-- Specialize all optimal commands to a policy selected before each
disturbance. Its optimality is needed only on reachable nonterminal
nodes. At the terminal sample mere feasibility still suffices. -/
theorem RobustOptimal.robustRun
    {trajectory : ℕ → E × Z → Choice (U × V) m → Ω → (ℝ → E × Z) → Prop}
    {good : ℕ → Choice (U × V) m → ℝ → E × Z → Prop} {Δ : ℝ}
    {policy : ℕ → E × Z → Choice (U × V) m}
    (h : RobustOptimal Q trajectory
      (fun i a z _ f ↦ f 0 = a ∧ ∀ t ∈ Set.Icc 0 Δ, good i z t (f t))
      (fun _ f ↦ f Δ) n k x)
    (select : Along Q trajectory (fun _ f ↦ f Δ)
      (fun i a _ ↦ (Q i a).IsOptimal (policy i a)) n k x) :
    Program.RobustRun Q policy trajectory good Δ n k x := by
  induction n generalizing k x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨z, hz⟩ := h.1
    have hp := (select z hz).1
    refine ⟨hp.1, fun ω ↦ ⟨(h.2 _ hp ω).1, fun f hf ↦ ?_⟩⟩
    obtain ⟨⟨h₀, hg⟩, hn⟩ := (h.2 _ hp ω).2 f hf
    exact ⟨h₀, hg, ih hn ((select _ hp).2 ω f hf)⟩

end SafeAutonomyCBF.AdaptiveComparison.Sampled
