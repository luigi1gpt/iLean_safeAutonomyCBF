module

public import ILeanSafeAutonomyCBF.Foundations.ClassK
public import ILeanSafeAutonomyCBF.Foundations.RelaxedBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Strict comparison and choice of a scalar weight (Theorem 6.2)

These results concern a specified trajectory. Selecting an algebraic multiplier
does not synthesize a trajectory of the auxiliary control system.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

variable {a d : ℝ} {y dy p α : ℝ → ℝ}

/-- A bound on each finite prefix. No common ceiling at infinity is required. -/
def BoundedWeight (a : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ d ≥ a, ∃ M : ℝ, ∀ t ∈ Icc a d, p t ≤ M

/-- Continuity implies the required finite-prefix bounds. -/
theorem boundedWeight_of_continuousOn (hc : ContinuousOn p (Ici a)) :
    BoundedWeight a p := by
  intro d _
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (hc.mono (show Icc a d ⊆ Ici a from Icc_subset_Ici_self))
  exact ⟨M, fun t ht ↦ hM (mem_image_of_mem p ht)⟩

/-- Explicit lower estimate with slope L and weight ceiling M on a closed segment.
The inequality for the gain is needed only on nonnegative arguments. -/
theorem weighted_exp_lower_on {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hd : ∀ t ∈ Icc a d, HasDerivWithinAt y (dy t) (Icc a d) t)
    (hg : ∀ x : ℝ, 0 ≤ x → α x ≤ L * x)
    (hp : ∀ t ∈ Icc a d, p t ∈ Icc 0 M)
    (hy : ∀ t ∈ Icc a d, 0 ≤ y t)
    (hu : ∀ t ∈ Icc a d, 0 ≤ dy t + p t * α (y t)) :
    ∀ t ∈ Icc a d, Real.exp (-(M * L) * (t - a)) * y a ≤ y t := by
  intro t ht
  have sub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  have h : ∀ s ∈ Icc a t, -dy s + M * L * -y s ≤ 0 := by
    intro s hs
    have hs' := sub hs
    have hle := (mul_le_mul_of_nonneg_left (hg _ (hy s hs')) (hp s hs').1).trans
      (mul_le_mul_of_nonneg_right (hp s hs').2 (mul_nonneg hL.le (hy s hs')))
    rw [mul_neg, mul_assoc, ← neg_add, neg_nonpos]
    exact (hu s hs').trans (add_le_add le_rfl hle)
  have he := relaxed_bound_of_deriv (v := fun s ↦ -y s) (v' := fun s ↦ -dy s)
    (mul_pos hM hL) (fun s hs ↦ ((hd s (sub hs)).mono sub).neg) h ht.1
  simpa only [zero_div, zero_mul, add_zero, mul_neg, neg_le_neg_iff] using he

/-- Rule out a first contact. Only nonnegative arguments of the gain are needed. -/
theorem positive_on (h0 : 0 < y a)
    (hd : ∀ t ∈ Icc a d, HasDerivWithinAt y (dy t) (Icc a d) t)
    (hg : ClassKOn α (Ici 0)) (hp : ∀ t ∈ Icc a d, 0 ≤ p t)
    (hb : ∃ M : ℝ, ∀ t ∈ Icc a d, p t ≤ M)
    (hu : ∀ t ∈ Icc a d, 0 ≤ dy t + p t * α (y t)) :
    ∀ t ∈ Icc a d, 0 < y t := by
  intro t ht
  by_contra! hn
  have hc : ContinuousOn y (Icc a d) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hz : IsClosed {s ∈ Icc a d | y s = 0} :=
    isClosed_Icc.isClosed_eq hc continuousOn_const
  have hsub : Icc a t ⊆ Icc a d := Icc_subset_Icc le_rfl ht.2
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' ht.1 (hc.mono hsub)
    (show (0 : ℝ) ∈ Icc (y t) (y a) from ⟨hn, h0.le⟩)
  obtain ⟨b, ⟨hb', heq⟩, hfirst⟩ :=
    (isCompact_Icc.of_isClosed_subset hz (fun _ hs ↦ hs.1)).exists_isLeast
      ⟨q, hsub hq, he⟩
  have sub : Icc a b ⊆ Icc a d := Icc_subset_Icc le_rfl hb'.2
  have hy : ∀ s ∈ Icc a b, 0 ≤ y s := by
    intro s hs
    by_contra! hneg
    have sub' : Icc a s ⊆ Icc a d := Icc_subset_Icc le_rfl (sub hs).2
    obtain ⟨c, hcs, hzero⟩ := intermediate_value_Icc' hs.1 (hc.mono sub')
      (show (0 : ℝ) ∈ Icc (y s) (y a) from ⟨hneg.le, h0.le⟩)
    have hbs : b ≤ s := (hfirst ⟨sub' hcs, hzero⟩).trans hcs.2
    exact hneg.ne ((le_antisymm hs.2 hbs).symm ▸ heq)
  obtain ⟨M, hm⟩ := hb
  obtain ⟨K, hk⟩ := hg.lipschitz
  have slope : ∀ x : ℝ, 0 ≤ x → α x ≤ ((K : ℝ) + 1) * x := by
    intro x hx
    have h := hk.dist_le_mul x hx 0 le_rfl
    rw [Real.dist_eq, hg.zero, sub_zero, Real.dist_eq, sub_zero, abs_of_nonneg hx] at h
    exact (le_abs_self _).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx))
  have pos := weighted_exp_lower_on (p := p)
    (add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one)
    (show 0 < max 1 M from lt_max_of_lt_left zero_lt_one)
    (fun s hs ↦ (hd s (sub hs)).mono sub) slope
    (fun s hs ↦ ⟨hp s (sub hs), (hm s (sub hs)).trans (le_max_right _ _)⟩)
    hy (fun s hs ↦ hu s (sub hs)) b (right_mem_Icc.mpr hb'.1)
  exact (mul_pos (Real.exp_pos _) h0).not_ge (pos.trans heq.le)

/-- Least nonnegative weight for an actual scalar row at a positive level. -/
def requiredWeight (α : ℝ → ℝ) (x v : ℝ) : ℝ := max 0 (-v / α x)

/-- Exact threshold for a fixed velocity. The zero-level case is separate. -/
theorem requiredWeight_le_iff {x v c : ℝ} (hg : ClassKOn α (Ici 0)) (hx : 0 < x) :
    requiredWeight α x v ≤ c ↔ 0 ≤ c ∧ 0 ≤ v + c * α x := by
  have hpos := hg.increasing (show (0 : ℝ) ∈ Ici 0 from le_rfl) (mem_Ici.mpr hx.le) hx
  rw [hg.zero] at hpos
  rw [requiredWeight, max_le_iff, div_le_iff₀ hpos, neg_le_iff_add_nonneg, add_comm v]

/-- At a boundary, no finite weight changes the derivative test. -/
theorem exists_weight_iff {x v : ℝ} (hg : ClassKOn α (Ici 0)) (hx : 0 ≤ x) :
    (∃ c : ℝ, 0 ≤ c ∧ 0 ≤ v + c * α x) ↔ 0 < x ∨ 0 ≤ v := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he, hg.zero]
    simp only [mul_zero, add_zero, lt_self_iff_false, false_or]
    exact ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨0, le_rfl, hv⟩⟩
  exact iff_of_true
    ⟨_, (requiredWeight_le_iff hg hp).mp le_rfl⟩ (.inl hp)

/-- On a positive trajectory, an a priori uniform ceiling works exactly when
it bounds the whole ratio. Then the ceiling itself works as a constant choice. -/
theorem bounded_selection_iff {T : Set ℝ} {M : ℝ}
    (hg : ClassKOn α (Ici 0)) (hy : ∀ t ∈ T, 0 < y t) :
    (∃ p : ℝ → ℝ, ∀ t ∈ T, p t ∈ Icc 0 M ∧ 0 ≤ dy t + p t * α (y t)) ↔
    ∀ t ∈ T, requiredWeight α (y t) (dy t) ≤ M := by
  constructor
  · rintro ⟨p, hp⟩ t ht
    obtain ⟨⟨h0, hm⟩, hrow⟩ := hp t ht
    exact ((requiredWeight_le_iff hg (hy t ht)).mpr ⟨h0, hrow⟩).trans hm
  · refine fun h ↦ ⟨fun _ ↦ M, fun t ht ↦ ?_⟩
    obtain ⟨h0, hrow⟩ := (requiredWeight_le_iff hg (hy t ht)).mp (h t ht)
    exact ⟨⟨h0, le_rfl⟩, hrow⟩

/-- The pointwise least choice is continuous wherever the level stays positive
and the velocity and the level are continuous. -/
theorem continuousOn_requiredWeight {T : Set ℝ}
    (hg : ClassKOn α (Ici 0)) (hy : ∀ t ∈ T, 0 < y t)
    (hc : ContinuousOn y T) (hv : ContinuousOn dy T) :
    ContinuousOn (fun t ↦ requiredWeight α (y t) (dy t)) T := by
  obtain ⟨_, hα⟩ := hg.lipschitz
  unfold requiredWeight
  apply ContinuousOn.sup continuousOn_const
  refine hv.neg.div (hα.continuousOn.comp hc (fun t ht ↦ (hy t ht).le)) ?_
  intro t ht
  have hp := hg.increasing (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (mem_Ici.mpr (hy t ht).le) (hy t ht)
  rw [hg.zero] at hp
  exact hp.ne'

/-- A continuous velocity on a finite segment supplies a single constant
weight. Compactness is used on time and the denominator stays positive. -/
theorem exists_constant_weight (hg : ClassKOn α (Ici 0))
    (hy : ∀ t ∈ Icc a d, 0 < y t) (hc : ContinuousOn y (Icc a d))
    (hv : ContinuousOn dy (Icc a d)) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc a d, 0 < dy t + M * α (y t) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (continuousOn_requiredWeight hg hy hc hv)
  refine ⟨max 1 B + 1, add_pos (lt_max_of_lt_left zero_lt_one) zero_lt_one, ?_⟩
  intro t ht
  have h : requiredWeight α (y t) (dy t) ≤ B :=
    hB (mem_image_of_mem _ ht)
  have hp := hg.increasing (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (mem_Ici.mpr (hy t ht).le) (hy t ht)
  rw [hg.zero] at hp
  have hlt : -dy t / α (y t) < max 1 B + 1 :=
    ((le_max_right _ _).trans (h.trans (le_max_right 1 B))).trans_lt (lt_add_one _)
  linarith [(div_lt_iff₀ hp).mp hlt]

/-- The strict scalar reading of Theorem 6.2 with a continuous velocity.
There exists a single continuous choice on the entire ray, not necessarily
a bounded constant. The multiplier is free, not an auxiliary state. -/
theorem positive_iff_continuous_weight (h0 : 0 < y a)
    (hd : ∀ t ≥ a, HasDerivWithinAt y (dy t) (Ici a) t)
    (hg : ClassKOn α (Ici 0)) (hv : ContinuousOn dy (Ici a)) :
    (∀ t ≥ a, 0 < y t) ↔
    ∃ p : ℝ → ℝ, ContinuousOn p (Ici a) ∧ ∀ t ≥ a, 0 ≤ p t ∧ 0 ≤ dy t + p t * α (y t) := by
  constructor
  · intro hy
    refine ⟨_, continuousOn_requiredWeight hg hy
      (fun t ht ↦ (hd t ht).continuousWithinAt) hv, fun t ht ↦ ?_⟩
    exact (requiredWeight_le_iff hg (hy t ht)).mp le_rfl
  · rintro ⟨p, hc, hu⟩ t ht
    exact positive_on (p := p) h0 (fun s hs ↦ (hd s hs.1).mono Icc_subset_Ici_self)
      hg (fun s hs ↦ (hu s hs.1).1) (boundedWeight_of_continuousOn hc t ht)
      (fun s hs ↦ (hu s hs.1).2) t (right_mem_Icc.mpr ht)

end SafeAutonomyCBF.PACBF
