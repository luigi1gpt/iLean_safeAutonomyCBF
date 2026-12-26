module

import Examples.RACBFMoving
import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # State regularity of the first-order RACBF projection

On the slice r = 1 the soft row has residual zero. Replacing the power 3/2 in
counterexample 139 by a square gives a locally Lipschitz normal, including
at the join. Both inputs and the slack now have one Lipschitz constant on
the entire compact slice.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.RACBF
open Examples.RACBFProjection (S A D design certificate optimal_proj)

namespace Tests.RACBFFeedback

noncomputable section

def barrier (x : ℝ) := 2 + x + (max x 0) ^ 2

def normal (x : ℝ) := 1 + 2 * max x 0

def threshold (x : ℝ) := normal x + 1 - barrier x

def segment := Icc (-(1 : ℝ) / 4) (1 / 4)

theorem derivative (x : ℝ) : HasDerivAt barrier (normal x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ 2 + y) 1 x := (hasDerivAt_id' x).const_add _
  have left (hx : x ≤ 0) : HasDerivWithinAt barrier (normal x) (Iic 0) x := by
    rw [normal, max_eq_right hx, mul_zero, add_zero]
    refine h.hasDerivWithinAt.congr_of_mem (fun y hy ↦ ?_) hx
    simp [barrier, max_eq_right (show y ≤ 0 from hy)]
  have right (hx : 0 ≤ x) : HasDerivWithinAt barrier (normal x) (Ici 0) x := by
    have h' : HasDerivAt (fun y : ℝ ↦ 2 + y + y ^ 2) (1 + 2 * x) x := by
      simpa using! h.add ((hasDerivAt_id' x).pow 2)
    rw [normal, max_eq_left hx]
    refine h'.hasDerivWithinAt.congr_of_mem (fun y hy ↦ ?_) hx
    rw [barrier, max_eq_left (show 0 ≤ y from hy)]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (left hx.le).hasDerivAt (Iic_mem_nhds hx)
  · apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := (0 : ℝ))]
    exact (left le_rfl).union (right le_rfl)
  · exact (right hx.le).hasDerivAt (Ici_mem_nhds hx)

theorem normal_bound (x : ℝ) : 1 ≤ normal x := by
  unfold normal
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_right _ _))

theorem normal_lip : LocallyLipschitz normal := by
  have h : LocallyLipschitz (fun x : ℝ ↦ max x 0) := LocallyLipschitz.id.max_const _
  unfold normal
  simp only [two_mul]
  exact (LocallyLipschitz.const 1).add (h.add h)

theorem threshold_lip : LocallyLipschitz threshold := by
  have hc : ContDiff ℝ 1 barrier := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x ↦ (derivative x).differentiableAt, ?_⟩
    rw [show deriv barrier = normal from funext fun x ↦ (derivative x).deriv]
    exact normal_lip.continuous
  exact (normal_lip.add (LocallyLipschitz.const 1)).sub hc.locallyLipschitz

theorem threshold_bounds {x : ℝ} (hx : x ∈ segment) : threshold x ∈ Icc 0 1 := by
  obtain ⟨hl, hu⟩ := hx
  unfold threshold normal barrier
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> nlinarith

theorem interior {x : ℝ} (hx : x ∈ segment) : 0 < barrier x - 1 := by
  unfold barrier
  linarith [hx.1, sq_nonneg (max x 0)]

def feedback (x : ℝ) := Halfspace.project (normal x) (-1) (threshold x)

theorem compact_lip : ∃ K, LipschitzOnWith K feedback segment := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (show IsCompact segment from
    isCompact_Icc)
  apply Halfspace.locallyLipschitzOn normal_lip.locallyLipschitzOn
    (LocallyLipschitz.const (-1)).locallyLipschitzOn threshold_lip.locallyLipschitzOn
  intro x _
  linarith [sq_nonneg (normal x)]

theorem optimal (t : ℝ) {x : ℝ} (hx : x ∈ segment) (z : (ℝ × ℝ) × ℝ) :
    ((design barrier).point t (x, 1)).IsOptimal z ↔ z = feedback x :=
  optimal_proj t (derivative x) (normal_bound x) rfl (threshold_bounds hx).2 z

/-- One common bound works at any time and for any pointwise minimizing selection. -/
theorem verified :
    IsRACBFWith S A (D barrier) 0 ∧
    (∀ t x, x ∈ segment → (x, 1) ∈ safe S A (D barrier) t ∧
      ((design barrier).point t (x, 1)).HasUniqueOptimum) ∧
    ∃ K, ∀ t (k : ℝ → (ℝ × ℝ) × ℝ),
      (∀ x ∈ segment, ((design barrier).point t (x, 1)).IsOptimal (k x)) →
      LipschitzOnWith K k segment := by
  refine ⟨certificate derivative normal_lip.continuous normal_bound, ?_, ?_⟩
  · intro t x hx
    refine ⟨?_, feedback x, (optimal t hx _).mpr rfl, fun z hz ↦ (optimal t hx z).mp hz⟩
    constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
    · exact (interior hx).le
    · exact zero_le_one
  · obtain ⟨K, hK⟩ := compact_lip
    refine ⟨K, ?_⟩
    intro t k hk x hx y hy
    rw [(optimal t hx _).mp (hk x hx), (optimal t hy _).mp (hk y hy)]
    exact hK hx hy

theorem joined :
    feedback (-(1 : ℝ) / 4) = ((1 / 8, -(1 / 8)), 0) ∧
    feedback 0 = ((0, 0), 0) ∧ feedback (1 / 4) = ((9 / 104, -(3 / 52)), 0) := by
  norm_num [feedback, Halfspace.project, threshold, barrier, normal, max_def]

/-- A separate sharp estimate at the join, using the max norm of the product. -/
theorem at_join {x : ℝ} (hx : x ∈ segment) : dist (feedback x) (feedback 0) ≤ |x| / 2 := by
  have ha := normal_bound x
  have hd := (threshold_bounds hx).1
  have h : threshold x ≤ |x| := by
    unfold threshold normal barrier
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      linarith
    · rw [max_eq_left h, abs_of_nonneg h]
      linarith [sq_nonneg x]
  have hn : 0 < normal x ^ 2 + (-1 : ℝ) ^ 2 := by linarith [sq_nonneg (normal x)]
  have h₁ : 2 * normal x ≤ normal x ^ 2 + (-1 : ℝ) ^ 2 := by
    linarith [sq_nonneg (normal x - 1)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_left h (zero_le_one.trans ha)
  rw [joined.2.1, show (((0, 0), 0) : (ℝ × ℝ) × ℝ) = 0 from rfl, dist_zero_right]
  simp only [feedback, Halfspace.project, max_eq_right hd, Prod.norm_def, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_pos hn, abs_of_nonneg hd, abs_of_nonneg (zero_le_one.trans ha),
    abs_neg, abs_one, abs_zero, max_le_iff]
  refine ⟨⟨(div_le_iff₀ hn).mpr ?_, (div_le_iff₀ hn).mpr ?_⟩, by positivity⟩
  · linarith
  · linarith [mul_le_mul_of_nonneg_left ha (abs_nonneg x)]

/-! ## Nonzero tracking error on a two-dimensional state rectangle -/

def rectangle : Set (ℝ × ℝ) := segment ×ˢ Icc 1 (5 / 4)

def demand (y : ℝ × ℝ) := threshold y.1 + (y.2 - 1)

def jointFeedback (y : ℝ × ℝ) := Halfspace.project (normal y.1) (-1) (demand y)

theorem inside : ((0, 9 / 8) : ℝ × ℝ) ∈ _root_.interior rectangle := by
  rw [rectangle, segment, interior_prod_eq, interior_Icc, interior_Icc]
  norm_num [mem_prod]

theorem joint_safe (t : ℝ) {x r : ℝ} (hy : (x, r) ∈ rectangle) :
    (x, r) ∈ safe S A (D barrier) t ∧ 0 < barrier x - r ∧ 0 < r := by
  obtain ⟨⟨hl, _⟩, hr, hr'⟩ := hy
  have hp : 0 < barrier x - r := by
    unfold barrier
    linarith [sq_nonneg (max x 0)]
  have hpr : 0 < r := zero_lt_one.trans_le hr
  refine ⟨?_, hp, hpr⟩
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · exact hp.le
  · exact hpr.le

/-- The second inequality keeps the projected control strong enough to allow
zero slack even when the tracking error is positive. -/
theorem demand_bounds {x r : ℝ} (hy : (x, r) ∈ rectangle) :
    demand (x, r) ∈ Icc 0 (1 / 2) ∧
    (r - 1) * (normal x ^ 2 + (-1 : ℝ) ^ 2) ≤ 2 * demand (x, r) := by
  have ht := (threshold_bounds hy.1).1
  obtain ⟨⟨hl, hu⟩, hr, hr'⟩ := hy
  change -(1 : ℝ) / 4 ≤ x at hl
  change x ≤ 1 / 4 at hu
  change 1 ≤ r at hr
  change r ≤ 5 / 4 at hr'
  have hu' : threshold x ≤ 1 / 4 := by
    unfold threshold barrier normal
    rcases le_total x 0 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith [sq_nonneg x]
  change threshold x + (r - 1) ∈ Icc 0 (1 / 2) ∧
    (r - 1) * (normal x ^ 2 + (-1 : ℝ) ^ 2) ≤ 2 * (threshold x + (r - 1))
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rcases le_total x 0 with h | h
  · rw [normal, max_eq_right h]
    linarith
  · unfold threshold normal barrier
    rw [max_eq_left h]
    have he : r - 1 ≤ 1 / 4 := by linarith
    have hc : 0 ≤ 4 * x * (1 + x) := by positivity
    linarith only [mul_le_mul_of_nonneg_left he hc,
      mul_le_mul_of_nonneg_left hu h, h]

theorem joint_rows (t x r u ν δ : ℝ) :
    ((design barrier).point t (x, r)).Feasible ((u, ν), δ) ↔
      u ∈ Icc (-2) 2 ∧ -r ≤ ν ∧ demand (x, r) ≤ normal x * u + (-1) * ν ∧
      2 * (r - 1) * ν + (r - 1) ^ 2 ≤ δ := by
  have hd : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (r - 1)) r := by
    simpa using ((hasDerivAt_id' r).sub_const 1).fun_pow 2
  have hr : ((design barrier).point t (x, r)).residual (u, ν) =
      2 * (r - 1) * ν + (r - 1) ^ 2 := by
    change fderiv ℝ (fun y ↦ (y - 1) ^ 2) r 0 +
      fderiv ℝ (fun y ↦ (y - 1) ^ 2) r ν + 1 * (r - 1) ^ 2 = _
    simp [hd.hasFDerivAt.fderiv, mul_comm]
  have he : demand (x, r) = normal x - barrier x + r := by
    change normal x + 1 - barrier x + (r - 1) = _
    linarith
  rw [PointProblem.Feasible, hr, he]
  constructor
  · rintro ⟨⟨⟨⟨_, _, hν⟩, hm⟩, hu⟩, hδ⟩
    change 0 ≤ A.hocbfValue ((D barrier).r ∘ Prod.snd) (D barrier).β 1 (t, r) ν at hν
    change 0 ≤ value S A (D barrier) t (x, r) (u, ν) at hm
    rw [Examples.RACBFProjection.aux_row] at hν
    rw [Examples.RACBFProjection.row (derivative x)] at hm
    exact ⟨hu (), by linarith, by linarith, hδ⟩
  · rintro ⟨hu, hν, hm, hδ⟩
    refine ⟨⟨⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩, fun _ ↦ hu⟩, hδ⟩
    · change 0 ≤ A.hocbfValue ((D barrier).r ∘ Prod.snd) (D barrier).β 1 (t, r) ν
      rw [Examples.RACBFProjection.aux_row]
      linarith
    · change 0 ≤ value S A (D barrier) t (x, r) (u, ν)
      rw [Examples.RACBFProjection.row (derivative x)]
      linarith

theorem joint_feasible (t : ℝ) {x r : ℝ} (hy : (x, r) ∈ rectangle) :
    ((design barrier).point t (x, r)).Feasible (jointFeedback (x, r)) := by
  obtain ⟨⟨hl, hu⟩, hs⟩ := demand_bounds hy
  have ha := normal_bound x
  have hr : 1 ≤ r := hy.2.1
  have hn : 0 < normal x ^ 2 + (-1 : ℝ) ^ 2 := by linarith [sq_nonneg (normal x)]
  let z := Halfspace.project (normal x) (-1) (demand (x, r))
  apply (joint_rows t x r z.1.1 z.1.2 z.2).mpr
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (show (-2 : ℝ) ≤ 0 by norm_num).trans
      (div_nonneg (mul_nonneg (zero_le_one.trans ha) (le_max_left _ _)) hn.le)
  · apply (div_le_iff₀ hn).mpr
    rw [max_eq_right hl]
    linarith [mul_le_mul_of_nonneg_left hu (zero_le_one.trans ha),
      sq_nonneg (normal x - 1), sq_nonneg (normal x)]
  · refine (neg_le_neg hr).trans ((le_div_iff₀ hn).mpr ?_)
    rw [max_eq_right hl]
    linarith [sq_nonneg (normal x)]
  · exact (le_max_right 0 _).trans (Halfspace.row hn _).ge
  · have hν : z.1.2 ≤ -(r - 1) / 2 := by
      apply (div_le_iff₀ hn).mpr
      rw [max_eq_right hl]
      linarith
    change 2 * (r - 1) * z.1.2 + (r - 1) ^ 2 ≤ 0
    linarith only [mul_le_mul_of_nonneg_left hν (sub_nonneg.mpr hr)]

theorem joint_optimal (t : ℝ) {y : ℝ × ℝ} (hy : y ∈ rectangle) (z : (ℝ × ℝ) × ℝ) :
    ((design barrier).point t y).IsOptimal z ↔ z = jointFeedback y := by
  have hn : 0 < normal y.1 ^ 2 + (-1 : ℝ) ^ 2 := by linarith [sq_nonneg (normal y.1)]
  refine Halfspace.optimal_iff _ (d := demand y) hn ?_ zero_lt_one ?_ (joint_feasible t hy) z
  · intro w
    change ‖w.1‖ ^ 2 + 1 * w.2 ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, one_mul]
  · rintro ⟨⟨u, ν⟩, δ⟩ hz
    exact ((joint_rows t y.1 y.2 u ν δ).mp hz).2.2.1

theorem joint_lip : ∃ K, LipschitzOnWith K jointFeedback rectangle := by
  have hf : LocallyLipschitz (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst.locallyLipschitz
  have hg : LocallyLipschitz (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd.locallyLipschitz
  have hd : LocallyLipschitz demand :=
    (threshold_lip.comp hf).add (hg.sub (LocallyLipschitz.const 1))
  have hc : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  apply Halfspace.locallyLipschitzOn (normal_lip.comp hf).locallyLipschitzOn
    (LocallyLipschitz.const (-1)).locallyLipschitzOn hd.locallyLipschitzOn
  intro y _
  change 0 < normal y.1 ^ 2 + (-1 : ℝ) ^ 2
  linarith [sq_nonneg (normal y.1)]

/-- One bound covers both state coordinates. Safety here means membership
of the initial state, with no claim that the rectangle is invariant. -/
theorem joint_verified :
    (∀ t y, y ∈ rectangle → y ∈ safe S A (D barrier) t ∧
      ((design barrier).point t y).HasUniqueOptimum) ∧
    ∃ K, ∀ t (k : ℝ × ℝ → (ℝ × ℝ) × ℝ),
      (∀ y ∈ rectangle, ((design barrier).point t y).IsOptimal (k y)) →
      LipschitzOnWith K k rectangle := by
  constructor
  · intro t y hy
    exact ⟨(joint_safe t hy).1, jointFeedback y, (joint_optimal t hy _).mpr rfl,
      fun z hz ↦ (joint_optimal t hy z).mp hz⟩
  · obtain ⟨K, hK⟩ := joint_lip
    refine ⟨K, ?_⟩
    intro t k hk x hx y hy
    rw [(joint_optimal t hx _).mp (hk x hx), (joint_optimal t hy _).mp (hk y hy)]
    exact hK hx hy

end

end Tests.RACBFFeedback
