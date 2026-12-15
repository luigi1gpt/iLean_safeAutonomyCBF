module

public import ILeanSafeAutonomyCBF.Synthesis.CBFQP
public import ILeanSafeAutonomyCBF.CBF.ForwardInvariance
public import ILeanSafeAutonomyCBF.Invariance.Intersection

set_option linter.style.header false

/-! # From pointwise CBF–CLF decisions to continuous-time feedback

The pair must be selected on the entire safe set. Regularity of the actual
control is a separate hypothesis. No continuity of the slack is required.
-/

@[expose] public section

open Set

namespace SafeAutonomyCBF.OCP.CBFData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι}

/-- A feedback law and a slack function selecting feasible pairs of (2.21). -/
def FeasibleFeedback (D : P.CBFData) (k : ℝ × E → U) (δ : ℝ × E → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ z ∈ safeSet P.b, (D.pointwise z).Feasible (k (t, z), δ (t, z))

/-- The same selection quantifiers, requiring a global optimizer at each state. -/
def OptimalFeedback (D : P.CBFData) (k : ℝ × E → U) (δ : ℝ × E → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ z ∈ safeSet P.b, (D.pointwise z).IsOptimal (k (t, z), δ (t, z))

variable {D : P.CBFData} {k : ℝ × E → U} {δ : ℝ × E → ℝ}

/-- A pointwise minimizing selector supplies all the constraints used below. -/
theorem OptimalFeedback.feasible (h : D.OptimalFeedback k δ) : D.FeasibleFeedback k δ :=
  fun t ht z hz ↦ (h t ht z hz).1

/-- Supply the hard row and input membership to the feedback version of Theorem 2.1. -/
theorem FeasibleFeedback.forwardInvariant (h : D.FeasibleFeedback k δ)
    (hb : P.sys.IsCBFWith P.b D.α) (hk : LocallyLipschitz k) :
    IsForwardInvariant (P.sys.closedLoop k) (safeSet P.b) :=
  hb.forwardInvariant hk fun t ht z hz ↦ (h t ht z hz).1

/-- The safe-set selection applies at every time of a solution starting safely. -/
theorem FeasibleFeedback.along (h : D.FeasibleFeedback k δ)
    (hb : P.sys.IsCBFWith P.b D.α) (hk : LocallyLipschitz k)
    {x : ℝ → E} (hx : IsSolution (P.sys.closedLoop k) x) (h₀ : x 0 ∈ safeSet P.b)
    {t : ℝ} (ht : 0 ≤ t) :
    (D.pointwise (x t)).Feasible (k (t, x t), δ (t, x t)) :=
  h t ht _ (h.forwardInvariant hb hk x hx h₀ t ht)

/-- One controller for a family of constraints on the same system.
Each selection must work on its own safe set, even outside the intersection. -/
theorem forwardInvariant_iInter_of_feasibleFeedback {J : Type*}
    {S : ControlAffineSystem E U} (Ps : J → OCP E U ι) (Ds : ∀ i, (Ps i).CBFData)
    (slack : J → ℝ × E → ℝ) (hs : ∀ i, (Ps i).sys = S)
    (hb : ∀ i, (Ps i).sys.IsCBFWith (Ps i).b (Ds i).α) (hk : LocallyLipschitz k)
    (hf : ∀ i, (Ds i).FeasibleFeedback k (slack i)) :
    IsForwardInvariant (S.closedLoop k) (⋂ i, safeSet (Ps i).b) := by
  apply IsForwardInvariant.iInter
  intro i
  rw [← hs i]
  exact (hf i).forwardInvariant (hb i) hk

end SafeAutonomyCBF.OCP.CBFData
