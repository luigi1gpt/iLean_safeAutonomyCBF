module

public import ILeanSafeAutonomyCBF.Feasibility.Invariant

set_option linter.style.header false

/-! # Definition 4.1 with an explicit successor relation

The relation specifies the choices actually allowed, e.g. a selected QP
optimizer and a hold duration. Its states can also include a clock. A
qualified current state must have a successor. Universal quantification
then covers ties and nondeterministic transitions.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF

/-- One step of feasibility for the underlying QP. The next application of
the rule additionally requires domain membership and the level condition. -/
def IsFeasibilityConstraintOn {Z : Type*} (X : Set Z) (F : Z → Prop)
    (step : Z → Z → Prop) (B : Z → ℝ) : Prop :=
  ∀ x ∈ X, F x → 0 ≤ B x → (∃ z, step x z) ∧ ∀ z, step x z → F z

variable {Z : Type*} {X : Set Z} {F : Z → Prop} {step : Z → Z → Prop} {B : Z → ℝ}

/-- A preserved sufficient level and a nonblocking transition suffice. -/
theorem isFeasibilityConstraintOn_of_preserved
    (hgood : ∀ x ∈ X, 0 ≤ B x → F x)
    (hlive : ∀ x ∈ X, F x → 0 ≤ B x → ∃ z, step x z)
    (hstep : ∀ x ∈ X, F x → 0 ≤ B x → ∀ z, step x z → z ∈ X ∧ 0 ≤ B z) :
    IsFeasibilityConstraintOn X F step B := by
  intro x hx hf hb
  refine ⟨hlive x hx hf hb, fun z hz ↦ ?_⟩
  obtain ⟨hx', hb'⟩ := hstep x hx hf hb z hz
  exact hgood z hx' hb'

/-- Iterate Definition 4.1 only when its side conditions propagate. -/
theorem IsFeasibilityConstraintOn.along (h : IsFeasibilityConstraintOn X F step B)
    (hstep : ∀ x ∈ X, F x → 0 ≤ B x → ∀ z, step x z → z ∈ X ∧ 0 ≤ B z)
    {y : ℕ → Z} (hchain : ∀ n, step (y n) (y (n + 1)))
    (hx : y 0 ∈ X) (hf : F (y 0)) (hb : 0 ≤ B (y 0)) :
    ∀ n, y n ∈ X ∧ F (y n) ∧ 0 ≤ B (y n) := by
  intro n
  induction n with
  | zero => exact ⟨hx, hf, hb⟩
  | succ n ih =>
    obtain ⟨hd, hp⟩ := hstep _ ih.1 ih.2.1 ih.2.2 _ (hchain n)
    exact ⟨hd, (h _ ih.1 ih.2.1 ih.2.2).2 _ (hchain n), hp⟩

namespace ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A positive-length hold with the actual auxiliary inequality on the
whole closed segment. It need not minimize the sample objective. -/
def HasCertifiedHold (S : ControlAffineSystem E U) (B : E → ℝ) (αf : ℝ → ℝ)
    (X : Set E) (x z : E) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ u ∈ S.inputs, ∃ y : ℝ → E,
    y 0 = x ∧ y τ = z ∧ IsSolutionOn (S.closedLoop fun _ ↦ u) y (Icc 0 τ) ∧
    ∀ t ∈ Icc 0 τ, y t ∈ X ∧ 0 ≤ S.cbfValue B αf (y t) u

/-- The terminal state of each certified hold is eligible for another step. -/
theorem HasCertifiedHold.endpoint {S : ControlAffineSystem E U} {B : E → ℝ}
    {αf : ℝ → ℝ} {X : Set E} {x z : E}
    (h : S.HasCertifiedHold B αf X x z) (hs : ContDiff ℝ 1 B)
    (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hi : 0 ≤ B x) :
    z ∈ X ∧ 0 ≤ B z := by
  obtain ⟨τ, hτ, u, _, y, rfl, rfl, hy, hr⟩ := h
  have ht := right_mem_Icc.mpr hτ.le
  exact ⟨(hr τ ht).1, hy.safe_of_cbf hs hn hi (fun t h ↦ (hr t h).2) τ ht⟩

end ControlAffineSystem

end SafeAutonomyCBF
