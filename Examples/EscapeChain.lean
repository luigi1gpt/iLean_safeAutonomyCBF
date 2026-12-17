module

public import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Ring

/-! # A feasible second-order barrier with an unobserved escaping state

For q′ = v, v′ = u, r′ = 1 + r², the output q and its first derivative
are independent of r. The feedback −q − 2v satisfies the last row everywhere.
The conclusions below quantify over existing solutions, on a segment or a ray.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.EscapeChain

@[expose] public noncomputable section

abbrev X := (ℝ × ℝ) × ℝ

def S : ControlAffineSystem X ℝ where
  f x := ((x.1.2, 0), 1 + x.2 ^ 2)
  g _ := (ContinuousLinearMap.inr ℝ ℝ ℝ).prod 0
  inputs := univ
  closed_inputs := isClosed_univ
  drift_lip := by
    have h : ContDiff ℝ 1 (fun x : X ↦ (((x.1.2, 0), 1 + x.2 ^ 2) : X)) :=
      (contDiff_fst.snd.prodMk contDiff_const).prodMk (contDiff_const.add (contDiff_snd.pow 2))
    exact h.locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b (w : ℝ × X) : ℝ := w.2.1.1
def gains (_ : ℕ) : ℝ → ℝ := id
def k (w : ℝ × X) : ℝ := -w.2.1.1 - 2 * w.2.1.2
def z₀ : X := ((1, 0), 0)
def region : ℝ → Set X := S.hocbfRegion b gains 2

theorem closed (w : ℝ × X) :
    S.closedLoop k w = ((w.2.1.2, -w.2.1.1 - 2 * w.2.1.2), 1 + w.2.2 ^ 2) := by
  change ((w.2.1.2 + 0, 0 + k w), 1 + w.2.2 ^ 2 + 0) = _
  rw [add_zero, zero_add, add_zero]
  rfl

theorem drift : S.iteratedTotalF b 1 = fun w ↦ w.2.1.2 := by
  funext w
  rw [iteratedTotalF_succ, iteratedTotalF_zero, totalDerivative]
  erw [(hasFDerivAt_snd (𝕜 := ℝ) (p := w)).fst.fst.fderiv]
  rfl

theorem first : S.hocbfPsi b gains 1 = fun w ↦ w.2.1.2 + w.2.1.1 := by
  funext w
  change S.iteratedTotalF b 1 w + _ = _
  rw [drift]
  rfl

theorem mem_region {a : ℝ} {x : X} :
    x ∈ region a ↔ 0 ≤ x.1.1 ∧ 0 ≤ x.1.2 + x.1.1 := by
  rw [region, mem_hocbfRegion_iff]
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    rw [first] at h₁
    exact ⟨h 0 (by decide), h₁⟩
  · intro h i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    · rw [first]
      exact h.2

theorem initial (a : ℝ) : z₀ ∈ region a := by
  simp [mem_region, z₀]

theorem row0 (w : ℝ × X) : S.timeLieG b w = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [timeLieG, lieG]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).fst.fderiv]
  rfl

theorem drift_row (w : ℝ × X) (u : ℝ) : S.timeLieG (S.iteratedTotalF b 1) w u = u := by
  rw [drift, timeLieG, lieG]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).snd.fderiv]
  rfl

theorem row1 (w : ℝ × X) (u : ℝ) : S.timeLieG (S.hocbfPsi b gains 1) w u = u := by
  rw [first, timeLieG, lieG]
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)
  erw [(hd.snd.add hd.fst).fderiv]
  exact add_zero u

theorem value (w : ℝ × X) (u : ℝ) :
    S.hocbfValue b gains 2 w u = u + 2 * w.2.1.2 + w.2.1.1 := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, row1, hocbfPsi_succ, first]
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).fst
  dsimp only [totalDerivative]
  erw [(hd.snd.add hd.fst).fderiv]
  change 0 + w.2.1.2 + (w.2.1.2 + w.2.1.1) + u = _
  ring

theorem row_zero (w : ℝ × X) : S.hocbfValue b gains 2 w (k w) = 0 := by
  rw [value, k]
  ring

theorem selected (w : ℝ × X) : k w ∈ S.hocbfInputs b gains 2 w :=
  ⟨mem_univ _, (row_zero w).ge⟩

theorem chain (a : ℝ) : S.HasHOCBFChain b gains 2 a := by
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, by decide, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ contDiff_snd.fst.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro i hi w _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [drift]
      exact differentiableAt_snd.fst.snd
  · intro i hi w _
    obtain rfl : i = 0 := by omega
    exact row0 w
  · intro w _ he
    have hv := drift_row w 1
    rw [show S.timeLieG (S.iteratedTotalF b 1) w = 0 from he] at hv
    simp at hv
  · intro i _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
      differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [first]
      exact differentiableAt_snd.fst.snd.add differentiableAt_snd.fst.fst
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact row0 _
  · intro t _ z
    exact ContinuousLinearMap.ext fun u ↦ (row1 (t, z) u).trans (drift_row (t, z) u).symm

theorem certificate (a : ℝ) : S.IsHOCBFWith b gains 2 a :=
  isHOCBFWith_of_inputs (chain a) (fun _ _ _ _ ↦ ⟨_, selected _⟩)

theorem segment {a d : ℝ} {x : ℝ → X} (_had : a ≤ d)
    (hx : IsSolutionOn (S.closedLoop k) x (Icc a d)) (ha : x a ∈ region a) :
    ∀ t ∈ Icc a d, x t ∈ region t :=
  (chain a).mem_on le_rfl hx ha (fun _ _ _ _ h ↦ h.le) (fun _ _ _ ↦ (row_zero _).ge)

theorem invariant (a : ℝ) : IsTimeVaryingInvariantFrom (S.closedLoop k) region a :=
  (chain a).forwardInvariant_of_feedback (fun _ _ _ h ↦ h.le) (fun _ _ _ ↦ selected _)

theorem feedback_smooth (n) : ContDiff ℝ n k :=
  contDiff_snd.fst.fst.neg.sub (contDiff_const.mul contDiff_snd.fst.snd)

theorem closed_smooth (n) : ContDiff ℝ n (S.closedLoop k) := by
  rw [funext closed]
  exact (contDiff_snd.fst.snd.prodMk (feedback_smooth n)).prodMk
    (contDiff_const.add (contDiff_snd.snd.pow 2))

end
end Examples.EscapeChain
