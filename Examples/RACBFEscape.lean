module

public import Examples.SingleIntegrator
public import ILeanSafeAutonomyCBF.Adaptive.Relaxation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # First-order RACBF with quadratic drift

The same feedback witnesses the joint supremum on the entire main region
and executes both rows everywhere. The drift can still cause finite escape.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.RACBF
open Examples.SingleIntegrator (integrator id_classKOn)

namespace Examples.RACBFEscape

@[expose] public noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f x := x ^ 2 - x
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := by
    have h : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2 - x) := (contDiff_id.pow 2).sub contDiff_id
    exact h.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

abbrev A := integrator

def D : Data ℝ ℝ := ⟨1, id, id, fun _ ↦ id, fun _ ↦ id⟩

def k (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (0, -p.2.2)

theorem lipschitz : LipschitzWith 1 k := by
  have h : LipschitzWith (1 * 1) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) :=
    LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
  unfold k
  simpa using (LipschitzWith.const (0 : ℝ)).prodMk h.neg

theorem closedLoop_eq :
    (joint S A).closedLoop k = fun p ↦ (p.2.1 ^ 2 - p.2.1, -p.2.2) := by
  funext p
  simp [closedLoop, joint, augment, S, A, integrator, k]

theorem safe_iff (t : ℝ) (y : ℝ × ℝ) :
    y ∈ safe S A D t ↔ 0 ≤ y.2 ∧ y.2 ≤ y.1 := by
  constructor
  · intro h
    exact ⟨h.2 0 Nat.one_pos, sub_nonneg.mp (h.1 0 Nat.one_pos)⟩
  · rintro ⟨hr, hx⟩
    constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
    · exact sub_nonneg.mpr hx
    · exact hr

private theorem degree {P : ControlAffineSystem ℝ ℝ}
    (hg : ∀ x, P.g x = ContinuousLinearMap.id ℝ ℝ) : P.HasRelativeDegreeOn id univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro x _ he
  have h : P.lieG id x 1 = 0 := DFunLike.congr_fun he 1
  simp [lieG, hg, fderiv_id] at h

private def gap (y : ℝ × ℝ) := y.1 - y.2

private theorem gap_degree : (joint S A).HasRelativeDegreeOn gap univ 1 := by
  apply hasRelativeDegreeOn_one_iff.mpr
  refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst.sub differentiableAt_snd, ?_⟩
  intro y _ he
  have h : (joint S A).lieG gap y (1, 0) = 0 := DFunLike.congr_fun he (1, 0)
  unfold lieG gap at h
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub hasFDerivAt_snd).fderiv] at h
  change (1 : ℝ) - 0 = 0 at h
  simp at h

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

theorem aux_eq_zero (t : ℝ) (y : ℝ × ℝ) :
    A.hocbfValue (D.r ∘ Prod.snd) D.β D.m (t, y.2) (k (t, y)).2 = 0 := by
  change A.hocbfValue (id ∘ Prod.snd) D.β 1 (t, y.2) (-y.2) = _
  rw [hocbfValue_one_eq_bookValue _ _ (differentiableAt_id.comp _ differentiableAt_snd),
    bookValue_one_autonomous]
  exact (SingleIntegrator.value y.2 (-y.2)).trans (neg_add_cancel y.2)

theorem main_eq_sq (t : ℝ) (y : ℝ × ℝ) :
    value S A D t y (k (t, y)) = y.1 ^ 2 := by
  have dg : DifferentiableAt ℝ (gap ∘ Prod.snd) (t, y) :=
    differentiableAt_snd.fst.sub differentiableAt_snd.snd
  change (joint S A).hocbfValue (gap ∘ Prod.snd) D.α 1 (t, y) (k (t, y)) = _
  rw [hocbfValue_one_eq_bookValue _ _ dg, bookValue_one_autonomous]
  unfold cbfValue lieF lieG gap
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).sub hasFDerivAt_snd).fderiv]
  change y.1 ^ 2 - y.1 + 0 - 0 + (0 - -y.2) + (y.1 - y.2) = _
  ring

theorem executes (t : ℝ) (y : ℝ × ℝ) : k (t, y) ∈ inputs S A D t y :=
  ⟨⟨by norm_num [k, S], mem_univ _, (aux_eq_zero t y).ge⟩,
    (main_eq_sq t y).symm ▸ sq_nonneg y.1⟩

theorem certificate : IsRACBFWith S A D 0 := by
  refine ⟨degree (fun _ ↦ rfl), ?_, chain gap_degree (contDiff_fst.sub contDiff_snd), ?_,
    fun t _ y _ ↦ sup_nonneg_of_mem (executes t y)⟩
  · apply isHOCBFWith_of_inputs (chain (degree (fun _ ↦ rfl)) contDiff_id)
    exact fun t _ r _ ↦ ⟨_, (executes t (r, r)).1.2⟩
  · intro i hi
    change i + 1 < 1 at hi
    omega

theorem signs : Signs D :=
  ⟨fun _ _ _ hx ↦ hx.le, fun _ _ _ hx ↦ hx.le⟩

theorem invariant :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) 0 :=
  certificate.forwardInvariant_of_feedback signs (fun t _ ↦ executes t)

/-- Every finite solution from a safe start stays safe, including its endpoint. -/
theorem segment {x : ℝ → ℝ × ℝ} {d : ℝ}
    (hx : IsSolutionOn ((joint S A).closedLoop k) x (Icc 0 d))
    (hi : x 0 ∈ safe S A D 0) :
    ∀ t ∈ Icc 0 d, x t ∈ safe S A D t :=
  certificate.mem_on signs hx hi (fun t _ ↦ executes t (x t))

end

end Examples.RACBFEscape
