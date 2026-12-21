module

public import ILeanSafeAutonomyCBF.Learning.Activation
public import ILeanSafeAutonomyCBF.Learning.GuidedStep

set_option linter.style.header false

/-!
# Feasibility-guided parameter search (§5.1.4, Algorithm 1)

The solver and random perturbations may supply different estimates on
different iterations. A guided failure allows a box-only retry. Both
branches check the actual SP1 run and require an attained activation
before replacing the incumbent. Missing directions never invent a score.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A successful one-sided perturbation. Missing components may be filled
with zero by the estimator. It is not assumed to be the true derivative. -/
def Secant (A : Offline P) (x : P × ℝ) (v : P) (h slope : ℝ) : Prop :=
  h ≠ 0 ∧ ∃ d, A.Verified (x.1 + h • v, d) ∧ slope = (d - x.2) / h

/-- Search-time data. The first argument of estimate is the remaining
iteration budget. A missing estimate skips this iteration. -/
structure Search (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  H : P → ℝ
  β : ℝ → ℝ
  box : Set P
  step : ℝ
  positive : 0 < step
  estimate : ℕ → P → Option (P →L[ℝ] ℝ)

namespace Search

variable (L : Search P) (A : Offline P)

/-- Equal-sized, labelled positive and negative samples. Use two instances
for training and testing. This makes no assumption on unseen parameters. -/
def Balanced (m : ℕ) (pos neg : Fin m → P) : Prop :=
  0 < m ∧ ∀ i, A.label (pos i) = some 1 ∧ A.label (neg i) = some (-1)

/-- A coordinate perturbation contract for the estimate at a verified incumbent.
Use the coordinate basis as axes. If every trial fails there is no estimate,
and unavailable coordinates are zeroed in a partially successful estimate. -/
def UsesSecants {ι : Type*} (axis : ι → P) (h : ι → ℝ) (k : ℕ) (x : P × ℝ) : Prop :=
  let ok := fun i ↦ ∃ s, Secant A x (axis i) (h i) s
  match L.estimate k x.1 with
  | none => ¬ ∃ i, ok i
  | some g => (∃ i, ok i) ∧ ∀ i,
      Secant A x (axis i) (h i) (g (axis i)) ∨ (¬ ok i ∧ g (axis i) = 0)

/-- A guided point must be screened and pass online validation. If it
fails, the *proposal* from the box LP may itself still be infeasible. -/
def Proposes (k : ℕ) (p q : P) : Prop :=
  ∃ g v, L.estimate k p = some g ∧
    MinimizesSlope (guidedDirections L.H L.β L.box p) g v ∧
    let r := p + L.step • v
    (r ∈ A.domain ∧ A.success r ∧ q = r) ∨
    (¬ (r ∈ A.domain ∧ A.success r)) ∧
      ∃ w, MinimizesSlope L.box g w ∧ q = p + L.step • w

/-- Common acceptance test for *both* branches, allowing ties. -/
def Improves (A : Offline P) (x y : P × ℝ) : Prop :=
  A.Verified y ∧ y.2 ≤ x.2

/-- A finite run of the checked variant. Stop if a proposed point fails
validation, has no score or is worse. No usable proposal consumes a round.
Multiple optimal directions are allowed. -/
inductive Run : ℕ → P × ℝ → P × ℝ → Prop
  | done (x) : Run 0 x x
  | stationary {n x} (flat : L.estimate (n + 1) x.1 = some 0) : Run (n + 1) x x
  | skip {n x z} (missing : ¬ ∃ p, L.Proposes A (n + 1) x.1 p)
      (tail : Run n x z) : Run (n + 1) x z
  | stop {n x p} (proposal : L.Proposes A (n + 1) x.1 p)
      (reject : ¬ ∃ d, Improves A x (p, d)) : Run (n + 1) x x
  | update {n x y z} (proposal : L.Proposes A (n + 1) x.1 y.1)
      (check : Improves A x y) (tail : Run n y z) : Run (n + 1) x z

/-- A run always has a result, even if SP1 fails on every new point. -/
theorem exists_run (n : ℕ) (x : P × ℝ) : ∃ z, L.Run A n x z := by
  induction n generalizing x with
  | zero => exact ⟨_, .done x⟩
  | succ n ih =>
    by_cases h : ∃ p, L.Proposes A (n + 1) x.1 p
    · obtain ⟨p, hp⟩ := h
      by_cases ok : ∃ d, Improves A x (p, d)
      · obtain ⟨d, hd⟩ := ok
        obtain ⟨z, hz⟩ := ih (p, d)
        exact ⟨z, .update hp hd hz⟩
      · exact ⟨_, .stop hp ok⟩
    · obtain ⟨z, hz⟩ := ih x
      exact ⟨z, .skip h hz⟩

variable {L A} {n : ℕ} {x y z : P × ℝ}

/-- No classifier guarantee, differentiability of the score, or accuracy
of the estimated gradient is needed for this finite-run invariant. -/
theorem Run.verified (hr : L.Run A n x z) (hx : A.Verified x) :
    A.Verified z ∧ z.2 ≤ x.2 := by
  induction hr with
  | done | stationary | stop => exact ⟨hx, le_rfl⟩
  | skip _ _ ih => exact ih hx
  | update _ check _ ih =>
    obtain ⟨hz, hle⟩ := ih check.1
    exact ⟨hz, hle.trans check.2⟩

/-- The checked run retains a global optimum if it starts with one. -/
theorem Run.preserve_best (hr : L.Run A n x z) (hx : Offline.Best A.Verified x) :
    Offline.Best A.Verified z ∧ z.2 = x.2 := by
  obtain ⟨hz, hle⟩ := hr.verified hx.1
  exact ⟨⟨hz, fun y hy ↦ hle.trans (hx.2 y hy)⟩, le_antisymm hle (hx.2 z hz)⟩

/-- Exact missing condition for a score-only update on the set of
proposals that can beat the incumbent. Covers the GD retry in Algorithm 1. -/
theorem score_only_iff :
    (∀ y : P × ℝ, L.Proposes A n x.1 y.1 → (A.observe y.1).Score y.2 →
      y.2 ≤ x.2 → A.Verified y) ↔
    ∀ p, L.Proposes A n x.1 p → (∃ d, (A.observe p).Score d ∧ d ≤ x.2) →
      p ∈ A.domain ∧ A.success p := by
  constructor
  · rintro h p hp ⟨d, hd, hle⟩
    have hv := h (p, d) hp hd hle
    exact ⟨hv.1, hv.2.1⟩
  · intro h y hy hd hle
    exact ⟨(h _ hy ⟨_, hd, hle⟩).1, (h _ hy ⟨_, hd, hle⟩).2, hd⟩

end Search

/-- Transfer continuous classifier preservation to SP1 only on a screened
parameter path and under soundness. No derivative of the distance is needed. -/
theorem IsParameterFlow.success {A : Offline P} {H : P → ℝ} {β : ℝ → ℝ}
    {x v : ℝ → P} {p : P} {s t a b : ℝ} {box : Set P}
    (hf : IsParameterFlow x v p s t) (hp : 0 ≤ H p) (hβ : IsExtendedClassK β a b)
    (hl : ∀ r ∈ Icc s t, -b ≤ H (x r))
    (hrow : ∀ r ∈ Icc s t, v r ∈ guidedDirections H β box (x r))
    (hd : MapsTo x (Icc s t) A.domain) (hs : A.Sound H) :
    ∀ r ∈ Icc s t, A.success (x r) :=
  fun r hr ↦ hs _ (hd hr) (hf.accepted hp hβ hl hrow r hr)

end SafeAutonomyCBF.Learning
