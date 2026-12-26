module

public import Examples.SingleIntegrator
public import ILeanSafeAutonomyCBF.Synthesis.RelaxationQP
public import ILeanSafeAutonomyCBF.Synthesis.RelaxationFeedback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First-order RACBF and a moving halfspace

For x' = u - 1 and r' = ν, the physical box is imposed on the frozen
problem. The static inputs in Definition 6.2 are unrestricted. On r = 1
the squared tracking error and its derivative vanish.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Examples.SingleIntegrator (integrator id_classKOn)

namespace Examples.RACBFProjection

@[expose] public noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f _ := -1
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

abbrev A := integrator

def D (b : ℝ → ℝ) : Data ℝ ℝ := ⟨1, b, id, fun _ ↦ id, fun _ ↦ id⟩

def bounds : PACBF.TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -2
  upper _ _ := 2
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

def design (b : ℝ → ℝ) : Design ℝ ℝ ℝ Unit (D b) where
  plant := S
  aux := A
  bounds := bounds
  error r := r - 1
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

theorem dynamics (x r u ν : ℝ) :
    (joint S A).f (x, r) + (joint S A).g (x, r) (u, ν) = (u - 1, ν) := by
  simp [joint, augment, S, A, integrator, sub_eq_add_neg, add_comm]

private theorem chain {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {P : ControlAffineSystem E U}
    {b : E → ℝ} (hd : P.HasRelativeDegreeOn b univ 1) (hs : ContDiff ℝ 1 b) :
    P.HasHOCBFChain (b ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (hd.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), fun _ _ _ ↦ (hs.comp contDiff_snd).contDiffAt,
    fun _ _ ↦ Or.inr ⟨id_classKOn _, differentiable_id.differentiableOn⟩, ?_, ?_,
    fun _ _ _ ↦ rfl⟩
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact ((hs.comp contDiff_snd).differentiable one_ne_zero).differentiableAt
  · intro i hi
    omega

theorem aux_row (b : ℝ → ℝ) (t r ν : ℝ) :
    A.hocbfValue ((D b).r ∘ Prod.snd) (D b).β 1 (t, r) ν = ν + r := by
  change A.hocbfValue (id ∘ Prod.snd) (D b).β 1 (t, r) ν = _
  rw [hocbfValue_one_eq_bookValue _ _ (differentiableAt_id.comp _ differentiableAt_snd),
    bookValue_one_autonomous]
  exact SingleIntegrator.value r ν

private theorem aux_certificate (b : ℝ → ℝ) :
    A.IsHOCBFWith ((D b).r ∘ Prod.snd) (D b).β 1 0 := by
  have hd : A.HasRelativeDegreeOn id univ 1 := by
    refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro x _ he
    have h : A.lieG id x 1 = 0 := DFunLike.congr_fun he 1
    simp [lieG, A, integrator, fderiv_id] at h
  apply isHOCBFWith_of_inputs (chain hd contDiff_id)
  intro t _ r _
  refine ⟨-r, mem_univ _, ?_⟩
  exact ((aux_row b t r (-r)).trans (neg_add_cancel r)).ge

private def gap (b : ℝ → ℝ) (y : ℝ × ℝ) := b y.1 - y.2

theorem row {b : ℝ → ℝ} {x a : ℝ} (hx : HasDerivAt b a x) (t r u ν : ℝ) :
    value S A (D b) t (x, r) (u, ν) = a * (u - 1) - ν + (b x - r) := by
  have h := (hx.comp_hasFDerivAt (x, r) (hasFDerivAt_fst (𝕜 := ℝ))).sub hasFDerivAt_snd
  have hd : DifferentiableAt ℝ (gap b ∘ Prod.snd) (t, x, r) :=
    h.differentiableAt.comp (t, x, r) (differentiableAt_snd (𝕜 := ℝ))
  change (joint S A).hocbfValue (gap b ∘ Prod.snd) (D b).α 1 (t, x, r) (u, ν) = _
  rw [hocbfValue_one_eq_bookValue _ _ hd, bookValue_one_autonomous]
  unfold cbfValue lieF lieG gap
  erw [h.fderiv]
  simp [joint, augment, S, A, integrator, D]
  ring

theorem certificate {b f : ℝ → ℝ} (hb : ∀ x, HasDerivAt b (f x) x)
    (hc : Continuous f) (hf : ∀ x, 1 ≤ f x) : IsRACBFWith S A (D b) 0 := by
  have hs : ContDiff ℝ 1 b := by
    rw [contDiff_one_iff_deriv, show deriv b = f from funext fun x ↦ (hb x).deriv]
    exact ⟨fun x ↦ (hb x).differentiableAt, hc⟩
  have hg : ContDiff ℝ 1 (gap b) := (hs.comp contDiff_fst).sub contDiff_snd
  have hd : (joint S A).HasRelativeDegreeOn (gap b) univ 1 := by
    refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun y _ ↦
      hg.differentiable one_ne_zero y, ?_⟩
    intro y _ he
    have h : (joint S A).lieG (gap b) y (0, 1) = 0 := DFunLike.congr_fun he (0, 1)
    unfold lieG gap at h
    erw [(((hb y.1).comp_hasFDerivAt y (hasFDerivAt_fst (𝕜 := ℝ))).sub
      hasFDerivAt_snd).fderiv] at h
    simp [joint, augment, S, A, integrator] at h
  refine ⟨?_, aux_certificate b, chain hd hg, ?_, ?_⟩
  · refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty,
      fun x _ ↦ (hb x).differentiableAt, ?_⟩
    intro x _ he
    have h : S.lieG b x 1 = 0 := DFunLike.congr_fun he 1
    simp [lieG, S, (hb x).hasFDerivAt.fderiv] at h
    linarith [hf x]
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · rintro t _ ⟨x, r⟩ _
    apply sup_nonneg_of_mem (w := (1 - b x / f x, -r))
    refine ⟨⟨mem_univ _, mem_univ _, ((aux_row b t r (-r)).trans (neg_add_cancel r)).ge⟩, ?_⟩
    rw [row (hb x)]
    have hn : f x ≠ 0 := by linarith [hf x]
    exact le_of_eq (by field_simp; ring)

/-- Since the real square root vanishes on the negative ray, this is
2 + x + (2/3) (max x 0)^(3/2). -/
def barrier (x : ℝ) := 2 + x + (2 / 3) * (x * Real.sqrt x)

theorem barrier_deriv (x : ℝ) : HasDerivAt barrier (1 + Real.sqrt x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt y) ((3 / 2) * Real.sqrt x) x := by
    by_cases h : x = 0
    · subst x
      rw [Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have h0 := Real.continuous_sqrt.continuousAt (x := 0)
      rw [ContinuousAt, Real.sqrt_zero] at h0
      refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 0 := ht
      simp [smul_eq_mul, hne]
    convert (hasDerivAt_id' x).mul (Real.hasDerivAt_sqrt h) using 1
    rcases lt_or_gt_of_ne h with hn | hp
    · simp [Real.sqrt_eq_zero_of_nonpos hn.le]
    · have hs := Real.sqrt_pos.mpr hp
      field_simp
      nlinarith [Real.sq_sqrt hp.le]
  convert ((hasDerivAt_id' x).const_add 2).add (hd.const_mul (2 / 3)) using 1
  · funext y
    simp [barrier]
  · ring

theorem barrier_certificate : IsRACBFWith S A (D barrier) 0 :=
  certificate barrier_deriv (continuous_const.add Real.continuous_sqrt)
    (fun x ↦ le_add_of_nonneg_right (Real.sqrt_nonneg x))

def offset (s : ℝ) := s - s ^ 2 - (2 / 3) * s ^ 3

theorem offset_bounds {s : ℝ} (hs : s ∈ Icc 0 (1 / 4)) :
    s / 2 ≤ offset s ∧ offset s ≤ 1 := by
  have hs2 : s ^ 2 ≤ s / 4 := by nlinarith [mul_le_mul_of_nonneg_left hs.2 hs.1]
  have hs3 : s ^ 3 ≤ s ^ 2 / 4 := by nlinarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg s)]
  unfold offset
  constructor
  · linarith [hs.1]
  · linarith [hs.2, sq_nonneg s, pow_nonneg hs.1 3]

theorem barrier_safe (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (1 / 4)) :
    (s ^ 2, 1) ∈ safe S A (D barrier) t ∧ 0 < barrier (s ^ 2) - 1 ∧ (0 : ℝ) < 1 := by
  have hp : 0 < barrier (s ^ 2) - 1 := by
    unfold barrier
    rw [Real.sqrt_sq hs.1]
    linarith [sq_nonneg s, pow_nonneg hs.1 3]
  refine ⟨?_, hp, zero_lt_one⟩
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · exact hp.le
  · exact zero_le_one

theorem feasible_iff {b : ℝ → ℝ} {x a : ℝ} (t : ℝ) (hx : HasDerivAt b a x)
    (u ν δ : ℝ) :
    ((design b).point t (x, 1)).Feasible ((u, ν), δ) ↔
      u ∈ Icc (-2) 2 ∧ -1 ≤ ν ∧ a + 1 - b x ≤ a * u - ν ∧ 0 ≤ δ := by
  have hd : HasDerivAt (fun r : ℝ ↦ (r - 1) ^ 2) 0 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).sub_const 1).fun_pow 2
  have hr : ((design b).point t (x, 1)).residual (u, ν) = 0 := by
    change fderiv ℝ (fun r ↦ (r - 1) ^ 2) 1 0 +
      fderiv ℝ (fun r ↦ (r - 1) ^ 2) 1 ν + 1 * (1 - 1) ^ 2 = 0
    simp [hd.hasFDerivAt.fderiv]
  rw [PointProblem.Feasible, hr]
  constructor
  · rintro ⟨⟨⟨⟨_, _, hν⟩, hm⟩, hu⟩, hδ⟩
    change 0 ≤ A.hocbfValue ((D b).r ∘ Prod.snd) (D b).β 1 (t, 1) ν at hν
    change 0 ≤ value S A (D b) t (x, 1) (u, ν) at hm
    rw [aux_row] at hν
    rw [row hx] at hm
    exact ⟨hu (), by linarith, by linarith, hδ⟩
  · rintro ⟨hu, hν, hm, hδ⟩
    refine ⟨⟨⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩, fun _ ↦ hu⟩, hδ⟩
    · change 0 ≤ A.hocbfValue ((D b).r ∘ Prod.snd) (D b).β 1 (t, 1) ν
      rw [aux_row]
      linarith
    · change 0 ≤ value S A (D b) t (x, 1) (u, ν)
      rw [row hx]
      linarith

/-- The projection obeys the auxiliary barrier and the time-dependent
physical input bound, as well as the soft row with zero slack. -/
theorem optimal_proj {b : ℝ → ℝ} {x a d : ℝ} (t : ℝ) (hx : HasDerivAt b a x)
    (ha : 1 ≤ a) (he : d = a + 1 - b x) (hd : d ≤ 1) (z : (ℝ × ℝ) × ℝ) :
    ((design b).point t (x, 1)).IsOptimal z ↔ z = Halfspace.project a (-1) d := by
  have hn : 0 < a ^ 2 + (-1 : ℝ) ^ 2 := by nlinarith [sq_nonneg a]
  refine Halfspace.optimal_iff _ hn ?_ zero_lt_one ?_ ?_ z
  · intro w
    change ‖w.1‖ ^ 2 + 1 * w.2 ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, one_mul]
  · rintro ⟨⟨u, ν⟩, δ⟩ hz
    obtain ⟨_, _, hm, _⟩ := (feasible_iff t hx u ν δ).mp hz
    change d ≤ a * u + -1 * ν
    linarith
  · let w := Halfspace.project a (-1) d
    apply (feasible_iff t hx w.1.1 w.1.2 w.2).mpr
    have hm : max 0 d ≤ 1 := max_le zero_le_one hd
    have hp : 0 ≤ max 0 d := le_max_left _ _
    refine ⟨⟨?_, ?_⟩, ?_, ?_, le_rfl⟩
    · exact (show (-2 : ℝ) ≤ 0 by norm_num).trans
        (div_nonneg (mul_nonneg (zero_le_one.trans ha) hp) hn.le)
    · change a * max 0 d / (a ^ 2 + (-1 : ℝ) ^ 2) ≤ 2
      apply (div_le_iff₀ hn).mpr
      nlinarith [mul_le_mul_of_nonneg_left hm (zero_le_one.trans ha), sq_nonneg (a - 1)]
    · change -1 ≤ -1 * max 0 d / (a ^ 2 + (-1 : ℝ) ^ 2)
      apply (le_div_iff₀ hn).mpr
      nlinarith [sq_nonneg a]
    · rw [← he, sub_eq_add_neg, ← neg_one_mul w.1.2, Halfspace.row hn]
      exact le_max_right _ _

theorem optimal {b : ℝ → ℝ} {x a d : ℝ} (t : ℝ) (hx : HasDerivAt b a x)
    (ha : 1 ≤ a) (he : d = a + 1 - b x) (hd : d ∈ Icc 0 1) (z : (ℝ × ℝ) × ℝ) :
    ((design b).point t (x, 1)).IsOptimal z ↔
      z = ((a * d / (1 + a ^ 2), -d / (1 + a ^ 2)), 0) := by
  rw [optimal_proj t hx ha he hd.2, Halfspace.project, max_eq_right hd.1, neg_one_mul,
    show a ^ 2 + (-1 : ℝ) ^ 2 = 1 + a ^ 2 by ring]

theorem barrier_optimal (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (1 / 4)) (z : (ℝ × ℝ) × ℝ) :
    ((design barrier).point t (s ^ 2, 1)).IsOptimal z ↔
      z = (((1 + s) * offset s / (1 + (1 + s) ^ 2), -offset s / (1 + (1 + s) ^ 2)), 0) := by
  have hx := barrier_deriv (s ^ 2)
  rw [Real.sqrt_sq hs.1] at hx
  obtain ⟨hl, hu⟩ := offset_bounds hs
  apply optimal t hx (le_add_of_nonneg_right hs.1) _ ⟨by linarith [hs.1], hu⟩
  rw [barrier, Real.sqrt_sq hs.1, offset]
  ring

end

end Examples.RACBFProjection
