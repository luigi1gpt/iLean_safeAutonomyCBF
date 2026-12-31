module

public import ILeanSafeAutonomyCBF.OptimalControl.Reference
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-! # Normalizing free-time costs (8.5)–(8.6)

A single positive scale preserves all comparisons. A horizon-dependent divisor
requires a comparison across horizons, even when it really is the supremum.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace SafeAutonomyCBF.FreeOCP

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  {p q : Plan E U} {α m : ℝ} {M : ℝ → ℝ}

/-- Exact test for the existence of positive real normalizers. A zero or unbounded
range has no such normalizer. No compactness assumption or maximum is needed. -/
theorem exists_scale_iff :
    (∃ M, P.IsScale M) ↔ ∀ p, P.Valid p →
      BddAbove (P.values p.T) ∧ ∃ z ∈ P.values p.T, 0 < z := by
  constructor
  · rintro ⟨M, hM⟩ p hp
    obtain ⟨hpos, hl⟩ := hM p hp
    refine ⟨⟨_, hl.1⟩, ?_⟩
    by_contra! h
    exact hpos.not_ge (hl.2 h)
  · intro h
    refine ⟨fun T ↦ sSup (P.values T), fun p hp ↦ ?_⟩
    obtain ⟨hb, z, hz, hpos⟩ := h p hp
    exact ⟨hpos.trans_le (le_csSup hb hz), isLUB_csSup ⟨z, hz⟩ hb⟩

/-- Nested time intervals make the book's exact normalizers nondecreasing. -/
theorem IsScale.mono (h : P.IsScale M) (hp : P.Valid p) (hq : P.Valid q)
    (ht : p.T ≤ q.T) : M p.T ≤ M q.T := by
  refine (h p hp).2.2 ?_
  rintro _ ⟨x, hx, u, hu, t, ht', rfl⟩
  exact (h q hq).2.1 ⟨x, hx, u, hu, t, ⟨ht'.1, ht'.2.trans ht⟩, rfl⟩

/-- Each running term on the actual path is bounded by the full-domain supremum. -/
theorem IsScale.along (h : P.IsScale M) (hp : P.Valid p) {t : ℝ}
    (ht : t ∈ Icc P.t₀ p.T) : P.C (p.x t) (p.u t) t ≤ M p.T :=
  (h p hp).2.1 ⟨_, hp.1.domain t ht, _, hp.1.inputs t ht, t, ht, rfl⟩

/-- The separated cost agrees with the integral of the normalized running term.
This algebraic identity alone does not validate the denominator. -/
theorem normalized_eq_integral (hp : P.CostIntegrable p) (α : ℝ) (M : ℝ → ℝ) :
    P.normalized α M p =
      ∫ t in P.t₀..p.T, α + (1 - α) * P.C (p.x t) (p.u t) t / M p.T := by
  unfold CostIntegrable at hp
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hp.const_mul (1 - α)).div_const (M p.T)), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm (p.T - P.t₀), intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  rfl

theorem timeWeight_nonneg (ha : α ∈ Ico (0 : ℝ) 1) (hm : 0 < m) :
    0 ≤ timeWeight α m :=
  div_nonneg (mul_nonneg ha.1 hm.le) (sub_nonneg.mpr ha.2.le)

/-- For a positive trade-off, using the same β in (8.5) on two horizons
requires and suffices for equality of their scales. -/
theorem timeWeight_eq_iff (ha : α ∈ Ioo (0 : ℝ) 1) {n : ℝ} :
    timeWeight α m = timeWeight α n ↔ m = n := by
  unfold timeWeight
  rw [div_left_inj₀ (sub_pos.mpr ha.2).ne', mul_right_inj' ha.1.ne']

/-- A pointwise identity, also valid at α = 0 without forming α / β. -/
theorem normalized_eq_scaled (P : FreeOCP E U ι κ σ) (p : Plan E U)
    (ha : α < 1) (hm : 0 < M p.T) :
    P.normalized α M p = (1 - α) * (P.reweighted α M p / M p.T) := by
  have h := sub_pos.mpr ha
  unfold normalized reweighted cost timeWeight
  field_simp

/-- Constancy is needed here only on the comparison domain. The fixed scale
may be an external bound; it need not be a sharp supremum. -/
theorem normalized_le_iff (P : FreeOCP E U ι κ σ) (ha : α < 1) (hm : 0 < m)
    (hp : M p.T = m) (hq : M q.T = m) :
    P.normalized α M p ≤ P.normalized α M q ↔
      P.cost (timeWeight α m) p ≤ P.cost (timeWeight α m) q := by
  rw [P.normalized_eq_scaled p ha (hp.symm ▸ hm : 0 < M p.T),
    P.normalized_eq_scaled q ha (hq.symm ▸ hm : 0 < M q.T)]
  simp only [reweighted, hp, hq, mul_le_mul_iff_right₀ (sub_pos.mpr ha),
    div_le_div_iff_of_pos_right hm]

/-- Equality of the two argmin sets without assuming either one is nonempty. -/
theorem normalized_optimal_iff (ha : α ∈ Ico (0 : ℝ) 1) (hm : 0 < m)
    (hc : ∀ r, P.Valid r → M r.T = m) :
    P.Minimizes (P.normalized α M) p ↔ P.IsOptimal (timeWeight α m) p := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun q hq ↦ (P.normalized_le_iff ha.2 hm (hc p hp) (hc q hq)).mp (h q hq)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun q hq ↦ (P.normalized_le_iff ha.2 hm (hc p hp) (hc q hq)).mpr (h q hq)⟩

/-- At zero weight the fixed-scale normalized problem minimizes effort alone. -/
theorem zero_optimal_iff (P : FreeOCP E U ι κ σ) (hm : 0 < m) :
    P.Minimizes (P.normalized 0 (fun _ ↦ m)) p ↔ P.IsOptimal 0 p := by
  simpa [timeWeight] using
    (normalized_optimal_iff (P := P) (p := p) (M := fun _ ↦ m)
      (α := 0) ⟨le_rfl, zero_lt_one⟩ hm fun _ _ ↦ rfl)

/-- At α = 1 interpret (8.6) directly on the same domain, without using (8.5). -/
theorem one_optimal_iff (P : FreeOCP E U ι κ σ) (M : ℝ → ℝ) :
    P.Minimizes (P.normalized 1 M) p ↔
      P.Valid p ∧ ∀ q, P.Valid q → p.T ≤ q.T := by
  simp [Minimizes, normalized]

/-- Exact cross-multiplication test for unequal scales. -/
theorem normalized_le_iff_cross (P : FreeOCP E U ι κ σ) (ha : α < 1)
    (hp : 0 < M p.T) (hq : 0 < M q.T) :
    P.normalized α M p ≤ P.normalized α M q ↔
      P.reweighted α M p * M q.T ≤ P.reweighted α M q * M p.T := by
  rw [P.normalized_eq_scaled p ha hp, P.normalized_eq_scaled q ha hq,
    mul_le_mul_iff_right₀ (sub_pos.mpr ha), div_le_div_iff₀ hp hq]

/-- Convert a fixed nonnegative time price back to the book's trade-off. -/
theorem tradeoff_of_weight {β : ℝ} (hb : 0 ≤ β) (hm : 0 < m) :
    β / (β + m) ∈ Ico (0 : ℝ) 1 ∧ timeWeight (β / (β + m)) m = β := by
  have hs : 0 < β + m := add_pos_of_nonneg_of_pos hb hm
  have hl : β / (β + m) < 1 := (div_lt_one hs).mpr (lt_add_of_pos_right _ hm)
  refine ⟨⟨div_nonneg hb hs.le, hl⟩, ?_⟩
  have he : 1 - β / (β + m) = m / (β + m) := by
    rw [one_sub_div hs.ne', add_sub_cancel_left]
  unfold timeWeight
  rw [he]
  field_simp

/-- Necessary and sufficient test for one minimizer at variable scales. -/
theorem normalized_min_iff_cross (ha : α < 1) (hM : ∀ r, P.Valid r → 0 < M r.T)
    (hp : P.Valid p) :
    P.Minimizes (P.normalized α M) p ↔ ∀ q, P.Valid q →
      P.reweighted α M p * M q.T ≤ P.reweighted α M q * M p.T := by
  have h := fun q hq ↦ P.normalized_le_iff_cross ha (p := p) (q := q) (hM p hp) (hM q hq)
  exact ⟨fun f q hq ↦ (h q hq).mp (f.2 q hq), fun f ↦ ⟨hp, fun q hq ↦ (h q hq).mpr (f q hq)⟩⟩

/-- With an attained original minimum, normalization preserves the entire argmin
set exactly when all optimal ties persist and every other valid cost separates
strictly from the baseline after cross multiplication. J can be (8.1) with
a fixed β or the cost obtained by recomputing (8.5) on every horizon. -/
theorem normalized_argmin_iff {J : Plan E U → ℝ}
    (hp : P.Minimizes J p) (ha : α < 1) (hM : ∀ r, P.Valid r → 0 < M r.T) :
    (∀ q, P.Minimizes J q ↔ P.Minimizes (P.normalized α M) q) ↔
      (∀ q, P.Valid q → J q = J p →
        P.reweighted α M p * M q.T = P.reweighted α M q * M p.T) ∧
      (∀ q, P.Valid q → J p < J q →
        P.reweighted α M p * M q.T < P.reweighted α M q * M p.T) := by
  have cross {r s} (hr : P.Valid r) (hs : P.Valid s) :=
    P.normalized_le_iff_cross (p := r) (q := s) ha (hM r hr) (hM s hs)
  constructor
  · intro same
    have hpn := (same p).mp hp
    constructor
    · intro q hq he
      have hqn := (same q).mp ⟨hq, fun r hr ↦ he.le.trans (hp.2 r hr)⟩
      exact le_antisymm ((cross hp.1 hq).mp (hpn.2 q hq)) ((cross hq hp.1).mp (hqn.2 p hp.1))
    · intro q hq hl
      apply lt_of_not_ge
      intro h
      have hqn : P.Minimizes (P.normalized α M) q :=
        ⟨hq, fun r hr ↦ ((cross hq hp.1).mpr h).trans (hpn.2 r hr)⟩
      exact hl.not_ge (((same q).mpr hqn).2 p hp.1)
  · rintro ⟨ties, sep⟩ q
    have hpn : P.Minimizes (P.normalized α M) p := by
      refine (normalized_min_iff_cross ha hM hp.1).mpr fun r hr ↦ ?_
      rcases (hp.2 r hr).eq_or_lt with he | hl
      · exact (ties r hr he.symm).le
      · exact (sep r hr hl).le
    constructor
    · intro hq
      have he := ties q hq.1 (le_antisymm (hq.2 p hp.1) (hp.2 q hq.1))
      exact ⟨hq.1, fun r hr ↦ ((cross hq.1 hp.1).mpr he.ge).trans (hpn.2 r hr)⟩
    · intro hq
      have he : J q ≤ J p := le_of_not_gt fun hl ↦
        (sep q hq.1 hl).not_ge ((cross hq.1 hp.1).mp (hq.2 p hp.1))
      exact ⟨hq.1, fun r hr ↦ he.trans (hp.2 r hr)⟩

end SafeAutonomyCBF.FreeOCP
