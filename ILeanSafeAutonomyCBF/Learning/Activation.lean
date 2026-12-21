module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# First activation and the offline problem (§5.1, (5.2), (5.5)–(5.8))

An observation fixes a trajectory, a control convention and one obstacle.
Its partial score may be available on a failed prefix. SP1 success is a
separate test. A classifier acts on parameters, not on plant states.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning

/-- The window may be all physical times or just the sampled times. -/
structure Observation where
  window : Set ℝ
  residual : ℝ → ℝ
  margin : ℝ → ℝ

namespace Observation

/-- Equality of the HOCBF row, not equality of the obstacle margin. -/
def First (o : Observation) (t : ℝ) : Prop :=
  IsLeast {s ∈ o.window | o.residual s = 0} t

/-- The graph of (5.5). Never assign a default distance to a missing event. -/
def Score (o : Observation) (d : ℝ) : Prop :=
  ∃ t, o.First t ∧ o.margin t = d

variable {o : Observation} {s t d e : ℝ}

theorem First.unique (hs : o.First s) (ht : o.First t) : s = t :=
  le_antisymm (hs.2 ht.1) (ht.2 hs.1)

theorem Score.unique (hd : o.Score d) (he : o.Score e) : d = e := by
  obtain ⟨s, hs, rfl⟩ := hd
  obtain ⟨t, ht, rfl⟩ := he
  exact congrArg _ (hs.unique ht)

theorem no_score (h : ∀ t ∈ o.window, o.residual t ≠ 0) (d : ℝ) : ¬ o.Score d := by
  rintro ⟨t, ht, _⟩
  exact h t ht.1.1 ht.1.2

/-- Compactness and continuity suffice. A sampled hold can jump, so these
hypotheses must be checked before using the continuous-time version. -/
theorem score_exists_iff (hc : IsCompact o.window) (hr : ContinuousOn o.residual o.window) :
    (∃ d, o.Score d) ↔ ∃ t ∈ o.window, o.residual t = 0 := by
  constructor
  · rintro ⟨_, t, ht, _⟩
    exact ⟨t, ht.1⟩
  · intro h
    have hclosed : IsClosed {t ∈ o.window | o.residual t = 0} :=
      hc.isClosed.isClosed_eq hr continuousOn_const
    obtain ⟨t, ht⟩ := (hc.of_isClosed_subset hclosed fun _ hx ↦ hx.1).exists_isLeast h
    exact ⟨_, t, ht, rfl⟩

/-- No continuity is required on a finite grid. -/
theorem score_exists_iff_finite (hf : o.window.Finite) :
    (∃ d, o.Score d) ↔ ∃ t ∈ o.window, o.residual t = 0 := by
  constructor
  · rintro ⟨_, t, ht, _⟩
    exact ⟨t, ht.1⟩
  · intro h
    obtain ⟨t, ht⟩ :=
      (hf.sep fun t ↦ o.residual t = 0).isCompact.exists_isLeast h
    exact ⟨_, t, ht, rfl⟩

end Observation

/-- One fixed experiment, solver selection and obstacle, varying the parameter.
Use the same execution for labelling and for measuring the score. -/
structure Offline (P : Type*) where
  domain : Set P
  success : P → Prop
  observe : P → Observation

namespace Offline

variable {P : Type*} (A : Offline P)

/-- Only screened parameters are labelled in Algorithm 1. -/
def label (p : P) : Option ℤ := by
  classical
  exact if p ∈ A.domain then some (if A.success p then 1 else -1) else none

/-- Agreement on the retained training or test points, including both signs. -/
def Fits (H : P → ℝ) (samples : Set P) : Prop :=
  ∀ p ∈ samples, p ∈ A.domain ∧ (0 ≤ H p ↔ A.success p)

/-- Parameter-space soundness of (5.8), restricted to screened parameters. -/
def Sound (H : P → ℝ) : Prop :=
  ∀ p ∈ A.domain, 0 ≤ H p → A.success p

/-- Feasible graph for minimizing (5.6), with the actual online check. -/
def Verified (x : P × ℝ) : Prop :=
  x.1 ∈ A.domain ∧ A.success x.1 ∧ (A.observe x.1).Score x.2

/-- The learned problem replaces the online check by the sign in (5.8). -/
def Predicted (H : P → ℝ) (x : P × ℝ) : Prop :=
  x.1 ∈ A.domain ∧ 0 ≤ H x.1 ∧ (A.observe x.1).Score x.2

/-- The global comparison ranges over the specified graph, including the minimizer. -/
def Best (G : P × ℝ → Prop) (x : P × ℝ) : Prop :=
  G x ∧ ∀ y, G y → x.2 ≤ y.2

variable {A} {p : P} {x : P × ℝ} {H : P → ℝ} {samples : Set P}

theorem label_positive_iff : A.label p = some 1 ↔ p ∈ A.domain ∧ A.success p := by
  classical
  unfold label
  split_ifs <;> simp_all

theorem label_negative_iff : A.label p = some (-1) ↔ p ∈ A.domain ∧ ¬ A.success p := by
  classical
  unfold label
  split_ifs <;> simp_all

/-- Only false positives with an actual score can enter the predicted graph. -/
theorem transfer_iff :
    (∀ x, A.Predicted H x → A.Verified x) ↔
      ∀ p ∈ A.domain, 0 ≤ H p → (∃ d, (A.observe p).Score d) → A.success p := by
  constructor
  · rintro h p hp hH ⟨d, hd⟩
    exact (h (p, d) ⟨hp, hH, hd⟩).2.1
  · rintro h x ⟨hp, hH, hd⟩
    exact ⟨hp, h _ hp hH ⟨_, hd⟩, hd⟩

/-- Soundness suffices for feasibility. To transfer optimality it suffices
to retain one true minimizer, even if many feasible points are rejected. -/
theorem Best.transfer {y : P × ℝ} (hx : Best (A.Predicted H) x)
    (hs : A.Sound H) (hy : Best A.Verified y) (hkeep : 0 ≤ H y.1) :
    Best A.Verified x ∧ x.2 = y.2 := by
  have h : A.Verified x := ⟨hx.1.1, hs _ hx.1.1 hx.1.2.1, hx.1.2.2⟩
  have hle := hx.2 y ⟨hy.1.1, hkeep, hy.1.2.2⟩
  exact ⟨⟨h, fun z hz ↦ hle.trans (hy.2 z hz)⟩, le_antisymm hle (hy.2 _ h)⟩

/-- A quantitative alternative to extrapolating sample accuracy. The
lower estimate must apply to a margin certifying the whole online test. -/
theorem sound_of_cover [PseudoMetricSpace P] {M : P → ℝ} {L : ℝ}
    (cert : ∀ p ∈ A.domain, 0 ≤ M p → A.success p)
    (bound : ∀ p ∈ A.domain, ∀ s ∈ samples, M s - M p ≤ L * dist p s)
    (cover : ∀ p ∈ A.domain, 0 ≤ H p → ∃ s ∈ samples, L * dist p s ≤ M s) :
    A.Sound H := by
  intro p hp hH
  obtain ⟨s, hs, hm⟩ := cover p hp hH
  exact cert p hp (by linarith [bound p hp s hs])

end Offline
end SafeAutonomyCBF.Learning
