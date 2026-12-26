module

public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # One principal row in a frozen RACBF program

Project the origin onto a single half-space in the two scalar inputs.
Other hard rows and the soft row are retained by checking feasibility of
the projection with zero slack. Regularity is relative to the parameter
domain, which can be a state slice or a set of time-state pairs.
-/

@[expose] public noncomputable section

open Set Filter

namespace SafeAutonomyCBF.RACBF.Halfspace

/-- Least-energy command for a nonzero normal with row a u + b ν ≥ d. -/
def project (a b d : ℝ) : (ℝ × ℝ) × ℝ :=
  ((a * max 0 d / (a ^ 2 + b ^ 2), b * max 0 d / (a ^ 2 + b ^ 2)), 0)

/-- The principal row is active for a positive threshold. -/
theorem row {a b : ℝ} (hn : 0 < a ^ 2 + b ^ 2) (d : ℝ) :
    a * (project a b d).1.1 + b * (project a b d).1.2 = max 0 d := by
  change a * (a * _ / _) + b * (b * _ / _) = _
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
    show a * (a * max 0 d) + b * (b * max 0 d) = max 0 d * (a ^ 2 + b ^ 2) by ring]
  exact mul_div_cancel_right₀ _ hn.ne'

/-- A feasible competitor pays at least the squared input displacement
and its full slack penalty above the cost of the projection. -/
theorem cost_gap (Q : PointProblem (ℝ × ℝ)) {a b d : ℝ} (hn : 0 < a ^ 2 + b ^ 2)
    (he : ∀ w, Q.effort w = w.1 ^ 2 + w.2 ^ 2) (z : (ℝ × ℝ) × ℝ)
    (hz : d ≤ a * z.1.1 + b * z.1.2) :
    Q.cost (project a b d) + ((z.1.1 - (project a b d).1.1) ^ 2 +
      (z.1.2 - (project a b d).1.2) ^ 2 + Q.weight * z.2 ^ 2) ≤ Q.cost z := by
  let p := project a b d
  have h : 0 ≤ max 0 d / (a ^ 2 + b ^ 2) *
      ((a * z.1.1 + b * z.1.2) - (a * p.1.1 + b * p.1.2)) := by
    rw [show a * p.1.1 + b * p.1.2 = _ from row hn d]
    rcases le_total d 0 with h | h
    · simp [max_eq_left h]
    rw [max_eq_right h]
    exact mul_nonneg (div_nonneg h hn.le) (sub_nonneg.mpr hz)
  have hv : 0 ≤ p.1.1 * (z.1.1 - p.1.1) + p.1.2 * (z.1.2 - p.1.2) := by
    have hu : p.1.1 = a * (max 0 d / (a ^ 2 + b ^ 2)) := mul_div_assoc ..
    have hν : p.1.2 = b * (max 0 d / (a ^ 2 + b ^ 2)) := mul_div_assoc ..
    convert h using 1
    rw [hu, hν]
    ring
  change Q.cost p + _ ≤ _
  rw [PointProblem.cost, PointProblem.cost, he, he, show p.2 = 0 from rfl]
  change p.1.1 ^ 2 + p.1.2 ^ 2 + Q.weight * (0 : ℝ) ^ 2 +
    ((z.1.1 - p.1.1) ^ 2 + (z.1.2 - p.1.2) ^ 2 + Q.weight * z.2 ^ 2) ≤ _
  linarith only [hv]

/-- A half-space containing every feasible decision suffices if its
projection also satisfies the remaining constraints. -/
theorem optimal_iff (Q : PointProblem (ℝ × ℝ)) {a b d : ℝ} (hn : 0 < a ^ 2 + b ^ 2)
    (he : ∀ w, Q.effort w = w.1 ^ 2 + w.2 ^ 2) (hp : 0 < Q.weight)
    (hr : ∀ z, Q.Feasible z → d ≤ a * z.1.1 + b * z.1.2)
    (hf : Q.Feasible (project a b d)) (z : (ℝ × ℝ) × ℝ) :
    Q.IsOptimal z ↔ z = project a b d := by
  constructor
  · intro hz
    have h := (cost_gap Q hn he z (hr z hz.1)).trans (hz.2 _ hf)
    have hu := sq_nonneg (z.1.1 - (project a b d).1.1)
    have hν := sq_nonneg (z.1.2 - (project a b d).1.2)
    have hδ := mul_nonneg hp.le (sq_nonneg z.2)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hu, hν, hδ, h]))
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [hu, hν, hδ, h]))
    · change z.2 = 0
      apply sq_eq_zero_iff.mp
      exact (mul_eq_zero.mp (show Q.weight * z.2 ^ 2 = 0 by
        linarith only [hu, hν, hδ, h])).resolve_left hp.ne'
  · rintro rfl
    refine ⟨hf, fun w hw ↦ le_trans ?_ (cost_gap Q hn he w (hr w hw))⟩
    exact le_add_of_nonneg_right (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hp.le (sq_nonneg _)))

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {a b d : X → ℝ}

/-- Pointwise nonvanishing suffices for local estimates, even where
the principal constraint changes between active and inactive. -/
theorem locallyLipschitzOn (ha : LocallyLipschitzOn s a) (hb : LocallyLipschitzOn s b)
    (hd : LocallyLipschitzOn s d) (hn : ∀ x ∈ s, 0 < a x ^ 2 + b x ^ 2) :
    LocallyLipschitzOn s (fun x ↦ project (a x) (b x) (d x)) := by
  let g : s → (ℝ × ℝ) × ℝ := fun x ↦ ((a x, b x), max 0 (d x))
  have hg : LocallyLipschitz g :=
    (ha.restrict.prodMk hb.restrict).prodMk (hd.restrict.const_max 0)
  let f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p ↦
    ((p.1.1 * p.2 / (p.1.1 ^ 2 + p.1.2 ^ 2), p.1.2 * p.2 / (p.1.1 ^ 2 + p.1.2 ^ 2)), 0)
  apply locallyLipschitzOn_iff_restrict.mpr
  change LocallyLipschitz (f ∘ g)
  intro x
  have hden : (g x).1.1 ^ 2 + (g x).1.2 ^ 2 ≠ 0 := (hn x x.property).ne'
  have hf : ContDiffAt ℝ 1 f (g x) := by
    have h₁ : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) (g x) := contDiffAt_fst.fst
    have h₂ : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) (g x) := contDiffAt_fst.snd
    have h₃ : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × ℝ ↦ p.2) (g x) := contDiffAt_snd
    have hsq := (h₁.pow 2).add (h₂.pow 2)
    have h₄ := (h₁.mul h₃).div hsq hden
    have h₅ := (h₂.mul h₃).div hsq hden
    exact (h₄.prodMk h₅).prodMk contDiffAt_const
  obtain ⟨K, u, hu, hu'⟩ := hf.exists_lipschitzOnWith
  obtain ⟨L, v, hv, hv'⟩ := hg x
  exact ⟨K * L, v ∩ g ⁻¹' u, inter_mem hv (hg.continuous.continuousAt hu),
    hu'.comp (hv'.mono inter_subset_left) ((mapsTo_preimage g u).mono_left inter_subset_right)⟩

/-- Any optimal selection from the full family inherits the projection's
local Lipschitz bounds on the stated parameter domain. -/
theorem feedback {Q : X → PointProblem (ℝ × ℝ)} {k : X → (ℝ × ℝ) × ℝ}
    (ha : LocallyLipschitzOn s a) (hb : LocallyLipschitzOn s b)
    (hd : LocallyLipschitzOn s d) (hn : ∀ x ∈ s, 0 < a x ^ 2 + b x ^ 2)
    (he : ∀ x ∈ s, ∀ w, (Q x).effort w = w.1 ^ 2 + w.2 ^ 2)
    (hp : ∀ x ∈ s, 0 < (Q x).weight)
    (hr : ∀ x ∈ s, ∀ z, (Q x).Feasible z → d x ≤ a x * z.1.1 + b x * z.1.2)
    (hf : ∀ x ∈ s, (Q x).Feasible (project (a x) (b x) (d x)))
    (hk : ∀ x ∈ s, (Q x).IsOptimal (k x)) : LocallyLipschitzOn s k := by
  apply locallyLipschitzOn_iff_restrict.mpr
  have eq : s.domRestrict k = s.domRestrict (fun x ↦ project (a x) (b x) (d x)) :=
    funext fun x ↦ (optimal_iff _ (hn x x.property) (he x x.property) (hp x x.property)
      (hr x x.property) (hf x x.property) _).mp (hk x x.property)
  rw [eq]
  exact (locallyLipschitzOn ha hb hd hn).restrict

end SafeAutonomyCBF.RACBF.Halfspace
