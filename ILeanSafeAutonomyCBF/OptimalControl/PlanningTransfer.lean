module

public import ILeanSafeAutonomyCBF.OptimalControl.Reference
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv

set_option linter.style.header false

/-! # Global comparisons for the planning step of Section 8.2.1

A relaxation can be used to rule out a better feasible plan. Cost comparisons
must range over all terminal times, even after minimizing on each time slice.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ ι' κ' σ' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  {Q : FreeOCP E U ι' κ' σ'} {p : Plan E U} {β γ d : ℝ} {S : Set ℝ} {F : ℝ → ℝ}

/-- A changed model may represent the same decisions by different processes.
Every strictly better competitor must still be strictly better after mapping. -/
theorem IsOptimal.transfer {φ : Plan E U → Plan E U} (h : Q.IsOptimal γ (φ p))
    (hp : P.Valid p) (hmap : ∀ q, P.Valid q → Q.Valid (φ q))
    (horder : ∀ q r, P.Valid q → P.Valid r →
      P.cost β q < P.cost β r → Q.cost γ (φ q) < Q.cost γ (φ r)) :
    P.IsOptimal β p := by
  refine ⟨hp, fun q hq ↦ le_of_not_gt fun hlt ↦ ?_⟩
  exact (horder q p hq hp hlt).not_ge (h.2 _ (hmap q hq))

/-- Same field, endpoints and running cost. The simplified model may drop
safety rows, enlarge either box, or enlarge the state domain. -/
structure Relaxation (P : FreeOCP E U ι κ σ) (Q : FreeOCP E U ι' κ' σ') : Prop where
  startTime : Q.t₀ = P.t₀
  initial : Q.initial = P.initial
  target : Q.target = P.target
  drift : Q.sys.f = P.sys.f
  gain : Q.sys.g = P.sys.g
  running : Q.C = P.C
  inputs : P.sys.inputs ⊆ Q.sys.inputs
  domain : P.X ⊆ Q.X
  states : P.states.inputs ⊆ Q.states.inputs
  safety : ∀ x ∈ P.X, (∀ i, 0 ≤ P.b i x) → ∀ j, 0 ≤ Q.b j x

/-- Dropping constraints preserves feasibility in the forward direction. -/
theorem Relaxation.feasible (h : P.Relaxation Q) (hp : P.Feasible p) : Q.Feasible p := by
  refine ⟨⟨by rw [h.startTime]; exact hp.time, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hp.terminal.trans h.target.symm⟩
  · rw [h.startTime, h.initial, hp.start]
  · rw [h.startTime]
    simpa only [IsSolutionOn, ControlAffineSystem.closedLoop, h.drift, h.gain] using hp.solution
  · rw [h.startTime]
    exact fun t ht ↦ h.inputs (hp.inputs t ht)
  · rw [h.startTime]
    exact fun t ht ↦ h.domain (hp.domain t ht)
  · rw [h.startTime]
    exact fun t ht ↦ h.states (hp.state t ht)
  · rw [h.startTime]
    exact fun j t ht ↦ h.safety _ (hp.domain t ht) (fun i ↦ hp.safe i t ht) j

/-- The relaxed optimum already has integrable cost. Only the original
feasibility constraints need checking when the objective and dynamics agree. -/
theorem Relaxation.optimal_iff_feasible (h : P.Relaxation Q) (hq : Q.IsOptimal β p) :
    P.IsOptimal β p ↔ P.Feasible p := by
  have hi (q : Plan E U) : Q.CostIntegrable q ↔ P.CostIntegrable q := by
    rw [CostIntegrable, h.startTime, h.running, CostIntegrable]
  have he (q : Plan E U) : Q.cost β q = P.cost β q := by
    simp only [cost, effort, h.startTime, h.running]
  refine ⟨fun hp ↦ hp.1.1, fun hp ↦ ?_⟩
  apply IsOptimal.transfer (φ := id) hq ⟨hp, (hi _).mp hq.1.2⟩
  · exact fun q hv ↦ ⟨h.feasible hv.1, (hi q).mpr hv.2⟩
  · exact fun q r _ _ hlt ↦ by simpa only [id, he] using hlt

/-- The total cost of a best plan for each attainable terminal time.
The inequalities and witnesses refer to the very same valid domain. -/
structure TimeProfile (P : FreeOCP E U ι κ σ) (β : ℝ) (S : Set ℝ) (F : ℝ → ℝ) : Prop where
  covers : ∀ q, P.Valid q → q.T ∈ S
  lower : ∀ q, P.Valid q → F q.T ≤ P.cost β q
  attain : ∀ T ∈ S, ∃ q, P.Valid q ∧ q.T = T ∧ P.cost β q = F T

/-- Equality on the chosen slice and a global minimum of the profile are
jointly necessary and sufficient. -/
theorem TimeProfile.optimal_iff (h : P.TimeProfile β S F) (hp : P.Valid p) :
    P.IsOptimal β p ↔ P.cost β p = F p.T ∧ IsMinOn F S p.T := by
  have upper (ho : P.IsOptimal β p) (T : ℝ) (ht : T ∈ S) : P.cost β p ≤ F T := by
    obtain ⟨q, hv, _, he⟩ := h.attain T ht
    exact (ho.2 q hv).trans_eq he
  constructor
  · intro ho
    exact ⟨le_antisymm (upper ho _ (h.covers _ hp)) (h.lower _ hp),
      fun t ht ↦ (h.lower _ hp).trans (upper ho t ht)⟩
  rintro ⟨he, hm⟩
  exact ⟨hp, fun q hq ↦ he.trans_le ((hm (h.covers q hq)).trans (h.lower q hq))⟩

/-- Two-sided variations of terminal time are available at an interior point.
No convexity is needed in this direction. -/
theorem TimeProfile.deriv_eq_zero (h : P.TimeProfile β S F) (hp : P.IsOptimal β p)
    (hi : p.T ∈ interior S) (hd : HasDerivAt F d p.T) : d = 0 := by
  have hm := ((h.optimal_iff hp.1).mp hp).2
  exact (hm.isLocalMin (mem_interior_iff_mem_nhds.mp hi)).hasDerivAt_eq_zero hd

/-- A convex lower bound touching the candidate also works without slice
attainment elsewhere. The derivative sign test includes endpoint optima. -/
theorem optimal_of_convex_minorant (hp : P.Valid p) (hc : ConvexOn ℝ S F)
    (hS : ∀ q, P.Valid q → q.T ∈ S) (hl : ∀ q, P.Valid q → F q.T ≤ P.cost β q)
    (he : P.cost β p = F p.T) (hd : HasDerivAt F d p.T)
    (hs : ∀ q, P.Valid q → 0 ≤ d * (q.T - p.T)) : P.IsOptimal β p := by
  refine ⟨hp, fun q hq ↦ he.trans_le (le_trans ?_ (hl q hq))⟩
  rcases lt_trichotomy p.T q.T with hlt | heq | hgt
  · have h := hc.le_slope_of_hasDerivAt (hS p hp) (hS q hq) hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h
    exact sub_nonneg.mp ((hs q hq).trans h)
  · exact (congrArg F heq).le
  · have h := hc.slope_le_of_hasDerivAt (hS q hq) (hS p hp) hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt), ← neg_sub q.T p.T, mul_neg] at h
    exact sub_nonpos.mp (h.trans (neg_nonpos.mpr (hs q hq)))

/-- Convexity is required of the best total cost as a function of terminal
time. Convexity of the running cost in the control alone is not used. -/
theorem TimeProfile.optimal_iff_stationary (h : P.TimeProfile β S F) (hp : P.Valid p)
    (hc : ConvexOn ℝ S F) (hi : p.T ∈ interior S) (hd : HasDerivAt F d p.T) :
    P.IsOptimal β p ↔ P.cost β p = F p.T ∧ d = 0 := by
  refine ⟨fun ho ↦ ⟨((h.optimal_iff hp).mp ho).1, h.deriv_eq_zero ho hi hd⟩, ?_⟩
  rintro ⟨he, rfl⟩
  exact optimal_of_convex_minorant hp hc h.covers h.lower he hd (fun _ _ ↦ by simp)

end SafeAutonomyCBF.FreeOCP
