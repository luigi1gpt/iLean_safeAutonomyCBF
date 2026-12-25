module

public import ILeanSafeAutonomyCBF.Adaptive.WeightSelection
import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Comparing first-order trajectories in Section 6.3.2

Fix a physical scalar output x and its actual velocity u. The auxiliary system
is an integrator with unrestricted input and free safe initialization. The
PACBF has identity gain and a selectable continuous terminal multiplier. These
predicates compare executed rows along one path, independently of objectives,
input synthesis and any extension of that path beyond the given time set.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.AdaptiveComparison

/-- A continuous nonnegative penalty on the whole path, without a global cap. -/
def PenaltyTrace (I : Set ℝ) (x u : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, HasDerivWithinAt x (u t) I t) ∧
  ∃ p : ℝ → ℝ, ContinuousOn p I ∧ ∀ t ∈ I, 0 ≤ p t ∧ 0 ≤ u t + p t * x t

/-- A single auxiliary trajectory satisfying both safe levels and both
executed inequalities. The two gains are fixed throughout I. -/
def RelaxationTrace (I : Set ℝ) (x u α β : ℝ → ℝ) : Prop :=
  (∀ t ∈ I, HasDerivWithinAt x (u t) I t) ∧
  ∃ r ν : ℝ → ℝ, ∀ t ∈ I, HasDerivWithinAt r (ν t) I t ∧
    r t ∈ Icc 0 (x t) ∧ 0 ≤ u t - ν t + α (x t - r t) ∧ 0 ≤ ν t + β (r t)

variable {I : Set ℝ} {x u α β : ℝ → ℝ} {a d : ℝ}

/-- A common linear gain cancels the auxiliary channel. Conversely one can
split the output equally and use half the actual physical velocity. -/
theorem linear_trace_iff (k : ℝ) :
    RelaxationTrace I x u (fun z ↦ k * z) (fun z ↦ k * z) ↔
    ∀ t ∈ I, HasDerivWithinAt x (u t) I t ∧ 0 ≤ x t ∧ 0 ≤ u t + k * x t := by
  constructor
  · rintro ⟨hd, r, ν, h⟩ t ht
    obtain ⟨_, ⟨hr, hx⟩, hp, hq⟩ := h t ht
    exact ⟨hd t ht, hr.trans hx, by linarith⟩
  · intro h
    refine ⟨fun t ht ↦ (h t ht).1, fun t ↦ (1 / 2) * x t, fun t ↦ (1 / 2) * u t, ?_⟩
    intro t ht
    obtain ⟨hd, hx, hu⟩ := h t ht
    refine ⟨hd.const_mul _, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private theorem gain_ceiling (hg : ClassKOn α (Ici 0)) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : ℝ, 0 ≤ z → α z ≤ L * z := by
  obtain ⟨K, hk⟩ := hg.lipschitz
  refine ⟨K + 1, add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one, ?_⟩
  intro z hz
  have h := hk.dist_le_mul z hz 0 le_rfl
  rw [Real.dist_eq, hg.zero, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hz] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    zero_le_one) hz))

/-- Even distinct nonlinear gains in the project's Lipschitz class K
admit a single constant penalty dominating their sum on safe levels. -/
theorem RelaxationTrace.exists_constant (h : RelaxationTrace I x u α β)
    (hα : ClassKOn α (Ici 0)) (hβ : ClassKOn β (Ici 0)) :
    ∃ k : ℝ, 0 < k ∧ ∀ t ∈ I, 0 ≤ u t + k * x t := by
  obtain ⟨L, hL, h₁⟩ := gain_ceiling hα
  obtain ⟨M, hM, h₂⟩ := gain_ceiling hβ
  obtain ⟨_, r, ν, hr⟩ := h
  refine ⟨max L M, lt_max_of_lt_left hL, ?_⟩
  intro t ht
  obtain ⟨_, ⟨hz, hx⟩, hp, hq⟩ := hr t ht
  have hg := sub_nonneg.mpr hx
  have hb := (h₁ _ hg).trans (mul_le_mul_of_nonneg_right (le_max_left L M) hg)
  have hc := (h₂ _ hz).trans (mul_le_mul_of_nonneg_right (le_max_right L M) hz)
  linarith

/-- A safe relaxation lift always gives a penalty lift under the same
physical trajectory, with unrestricted terminal penalty. -/
theorem RelaxationTrace.penalty (h : RelaxationTrace I x u α β)
    (hα : ClassKOn α (Ici 0)) (hβ : ClassKOn β (Ici 0)) : PenaltyTrace I x u := by
  obtain ⟨k, hk, hu⟩ := h.exists_constant hα hβ
  exact ⟨h.1, fun _ ↦ k, continuousOn_const, fun t ht ↦ ⟨hk.le, hu t ht⟩⟩

/-- Choosing both fixed class K gains on a nonnegative physical path is
equivalent to admitting a penalty with a uniform ceiling on that same set.
The implication to a relaxation lift only needs a pointwise bounded penalty. -/
theorem relaxation_iff_bounded_penalty (hd : ∀ t ∈ I, HasDerivWithinAt x (u t) I t)
    (hx : ∀ t ∈ I, 0 ≤ x t) :
    (∃ α β, ClassKOn α (Ici 0) ∧ ClassKOn β (Ici 0) ∧ RelaxationTrace I x u α β) ↔
    ∃ (p : ℝ → ℝ) (M : ℝ), ∀ t ∈ I, p t ∈ Icc 0 M ∧ 0 ≤ u t + p t * x t := by
  constructor
  · rintro ⟨α, β, hα, hβ, h⟩
    obtain ⟨k, hk, hu⟩ := h.exists_constant hα hβ
    exact ⟨fun _ ↦ k, k, fun t ht ↦ ⟨⟨hk.le, le_rfl⟩, hu t ht⟩⟩
  · rintro ⟨p, M, h⟩
    have hk : 0 < max 1 M := lt_max_of_lt_left zero_lt_one
    refine ⟨_, _, classKOn_linearGain hk _, classKOn_linearGain hk _,
      (linear_trace_iff _).mpr ?_⟩
    intro t ht
    obtain ⟨hp, hu⟩ := h t ht
    exact ⟨hd t ht, hx t ht, hu.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hp.2.trans (le_max_right _ _)) (hx t ht)))⟩

private theorem identity_gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

/-- Scalar Theorem 6.2 on a ray. The penalty may grow without bound as
time tends to infinity. -/
theorem penalty_iff_positive (h₀ : 0 < x a)
    (hd : ∀ t ≥ a, HasDerivWithinAt x (u t) (Ici a) t) (hu : ContinuousOn u (Ici a)) :
    PenaltyTrace (Ici a) x u ↔ ∀ t ≥ a, 0 < x t := by
  have h := PACBF.positive_iff_continuous_weight h₀ hd identity_gain hu
  exact ⟨fun p ↦ h.mpr p.2, fun hx ↦ ⟨hd, h.mp hx⟩⟩

/-- On a compact time interval with positive start and continuous velocity,
both design classes accept exactly the strictly positive paths. The common
slope may be chosen after fixing the path and the interval. -/
theorem finite_comparison (h₀ : 0 < x a)
    (hd : ∀ t ∈ Icc a d, HasDerivWithinAt x (u t) (Icc a d) t)
    (hu : ContinuousOn u (Icc a d)) :
    (PenaltyTrace (Icc a d) x u ↔ ∀ t ∈ Icc a d, 0 < x t) ∧
    ((∃ k : ℝ, 0 < k ∧ RelaxationTrace (Icc a d) x u (fun z ↦ k * z) (fun z ↦ k * z)) ↔
      ∀ t ∈ Icc a d, 0 < x t) := by
  have pos : PenaltyTrace (Icc a d) x u → ∀ t ∈ Icc a d, 0 < x t := by
    rintro ⟨_, p, hc, hp⟩
    obtain ⟨M, hm⟩ := isCompact_Icc.bddAbove_image hc
    exact PACBF.positive_on (p := p) h₀ hd identity_gain (fun t ht ↦ (hp t ht).1)
      ⟨M, fun t ht ↦ hm (mem_image_of_mem p ht)⟩ (fun t ht ↦ (hp t ht).2)
  have lift : (∀ t ∈ Icc a d, 0 < x t) →
      ∃ k : ℝ, 0 < k ∧ RelaxationTrace (Icc a d) x u (fun z ↦ k * z) (fun z ↦ k * z) := by
    intro hx
    obtain ⟨k, hk, h⟩ := PACBF.exists_constant_weight identity_gain hx
      (fun t ht ↦ (hd t ht).continuousWithinAt) hu
    exact ⟨k, hk, (linear_trace_iff k).mpr fun t ht ↦
      ⟨hd t ht, (hx t ht).le, (h t ht).le⟩⟩
  have project : (∃ k : ℝ, 0 < k ∧
      RelaxationTrace (Icc a d) x u (fun z ↦ k * z) (fun z ↦ k * z)) →
      PenaltyTrace (Icc a d) x u := by
    rintro ⟨k, hk, h⟩
    exact h.penalty (classKOn_linearGain hk _) (classKOn_linearGain hk _)
  exact ⟨⟨pos, project ∘ lift⟩, ⟨pos ∘ project, lift⟩⟩

end SafeAutonomyCBF.AdaptiveComparison
