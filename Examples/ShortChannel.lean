module

public import Examples.IntegralBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # A state-dependent short channel in (3.16)

For q′ = p + h(p)s and p′ = n, augment s′ = ν. The short channel
coefficient h stays positive, but differentiating it contributes to the
coefficient of n in the augmented row. The chain below concerns relative
degree and regularity, without a global claim of input feasibility.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Examples.ShortChannel

@[expose] public noncomputable section

abbrev Plane := ℝ × ℝ
abbrev State := Plane × ℝ
abbrev Point := ℝ × State

def h (p : ℝ) := 1 + p + p ^ 2

theorem h_lower (p : ℝ) : 3 / 4 ≤ h p := by
  unfold h
  nlinarith [sq_nonneg (p + 1/2)]

theorem h_pos (p : ℝ) : 0 < h p := lt_of_lt_of_le (by norm_num) (h_lower p)

def plant : ControlAffineSystem Plane Plane where
  f := IntegralBarrier.plant.f
  g x := (h x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  inputs := univ ×ˢ Icc 0 1
  closed_inputs := isClosed_univ.prod isClosed_Icc
  drift_lip := IntegralBarrier.plant.drift_lip
  gain_lip := by
    let A : Plane →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0
    let B : Plane →L[ℝ] Plane := (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have he (x : Plane) :
        (h x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) =
          h x.2 • A + B := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp [A, B]
    simp_rw [he]
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    unfold h
    fun_prop

def W : IntegralExtension plant ℝ ℝ ℝ Unit where
  aux := IntegralBounds.integrator
  direct := univ
  closed := isClosed_univ
  R := ContinuousLinearMap.inl ℝ ℝ ℝ
  J := ContinuousLinearMap.inr ℝ ℝ ℝ
  bounds := IntegralBounds.bounds 0 1
  admissible := IntegralBarrier.W.admissible

def gains (_ : ℕ) : ℝ → ℝ := id
def out : Point → ℝ := integralOutput Prod.fst

def dirs : Unit ⊕ Unit → Plane := Sum.elim (fun _ ↦ (1, 0)) (fun _ ↦ (0, 1))
def orders : Unit ⊕ Unit → ℕ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)

theorem domain (w : Point) : W.domain w = univ ×ˢ Icc (-w.2.2) (1 - w.2.2) := by
  change univ ×ˢ (IntegralBounds.bounds 0 1).inputs IntegralBounds.integrator (w.1, w.2.2) = _
  rw [IntegralBounds.inputs, zero_sub]

theorem lieF_q : plant.lieF Prod.fst = Prod.snd := by
  funext z
  rw [lieF, fderiv_fst]
  rfl

theorem printed (x : Plane) (n : ℝ) : plant.lieG (plant.lieF Prod.fst) x (W.R n) = n := by
  rw [lieF_q, lieG, fderiv_snd]
  rfl

theorem short (x : Plane) : plant.lieG Prod.fst x (W.J 1) = h x.2 := by
  rw [lieG, fderiv_fst]
  exact mul_one _

theorem channels : plant.HasRelativeDegreeSetOn Prod.fst univ dirs orders := by
  rintro (j | j)
  · change plant.HasChannelDegreeOn Prod.fst univ (1, 0) 2
    refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
    · intro i hi z _
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact differentiableAt_fst
      · change DifferentiableAt ℝ (plant.lieF Prod.fst) z
        rw [lieF_q]
        exact differentiableAt_snd
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      rw [iteratedLieF_zero, lieG, fderiv_fst]
      exact mul_zero _
    · intro z _
      exact (printed z 1).trans_ne one_ne_zero
  · change plant.HasChannelDegreeOn Prod.fst univ (0, 1) 1
    refine ⟨univ_nonempty, by decide, ?_, fun _ hi ↦ by omega, ?_⟩
    · intro i hi z _
      obtain rfl : i = 0 := by omega
      exact differentiableAt_fst
    · intro z _
      exact (short z).trans_ne (h_pos z.2).ne'

theorem drift :
    W.system.iteratedTotalF out 1 = fun w ↦ w.2.1.2 + h w.2.1.2 * w.2.2 := by
  funext w
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).fst.fst
  rw [iteratedTotalF_succ, iteratedTotalF_zero, totalDerivative]
  erw [hd.fderiv]
  rfl

theorem first :
    W.system.hocbfPsi out gains 1 =
      fun w ↦ w.2.1.2 + h w.2.1.2 * w.2.2 + w.2.1.1 := by
  funext w
  change W.system.iteratedTotalF out 1 w + _ = _
  rw [drift]
  rfl

theorem row0 (w : Point) : W.system.timeLieG out w = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [timeLieG, lieG]
  erw [(hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).fst.fderiv]
  exact mul_zero _

private theorem hF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {p' : E →L[ℝ] ℝ} {x : E} (hp : HasFDerivAt p p' x) :
    HasFDerivAt (fun y ↦ h (p y)) (p' + (2 * p x) • p') x := by
  have hd := ((hasFDerivAt_const (1 : ℝ) x).add hp).add (hp.pow 2)
  simpa [h, two_mul] using! hd

theorem drift_row (w : Point) (u : Plane) :
    W.system.timeLieG (W.system.iteratedTotalF out 1) w u =
      (1 + w.2.2 * (1 + 2 * w.2.1.2)) * u.1 + h w.2.1.2 * u.2 := by
  rw [drift, timeLieG, lieG]
  have hp := (hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)).snd
  erw [(hp.add ((hF hp).mul hasFDerivAt_snd)).fderiv]
  change u.1 + (h w.2.1.2 * u.2 + w.2.2 * (u.1 + 2 * w.2.1.2 * u.1)) = _
  ring

theorem row1 (w : Point) (u : Plane) :
    W.system.timeLieG (W.system.hocbfPsi out gains 1) w u =
      (1 + w.2.2 * (1 + 2 * w.2.1.2)) * u.1 + h w.2.1.2 * u.2 := by
  rw [first, timeLieG, lieG]
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := w.2)
  erw [((hx.snd.add ((hF hx.snd).mul hasFDerivAt_snd)).add hx.fst).fderiv]
  change u.1 + (h w.2.1.2 * u.2 + w.2.2 * (u.1 + 2 * w.2.1.2 * u.1)) + h w.2.1.2 * 0 = _
  ring

theorem value (w : Point) (u : Plane) :
    W.system.hocbfValue out gains 2 w u =
      (1 + w.2.2 * (1 + 2 * w.2.1.2)) * u.1 + h w.2.1.2 * u.2 +
        2 * (w.2.1.2 + h w.2.1.2 * w.2.2) + w.2.1.1 := by
  rw [hocbfValue, show 2 - 1 = (1 : ℕ) by decide, row1, hocbfPsi_succ, first]
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).fst
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).snd
  dsimp only [totalDerivative]
  erw [((hx.snd.add ((hF hx.snd).mul hs)).add hx.fst).fderiv]
  change (0 + 0 + (h w.2.1.2 * 0 + w.2.2 * ((0 + 0) + 2 * w.2.1.2 * (0 + 0))) +
    (w.2.1.2 + h w.2.1.2 * w.2.2)) + (w.2.1.2 + h w.2.1.2 * w.2.2 + w.2.1.1) + _ = _
  ring

theorem chain (a : ℝ) : W.system.HasHOCBFChain out gains 2 a := by
  refine ⟨⟨⟨(a, 0), le_rfl, mem_univ _⟩, by decide, ?_, ?_, ?_⟩,
    fun _ _ _ ↦ contDiff_snd.fst.fst.contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro i hi w _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [drift]
      unfold h
      fun_prop
  · intro i hi w _
    obtain rfl : i = 0 := by omega
    exact row0 w
  · intro w _ he
    have hv := drift_row w (0, 1)
    rw [show W.system.timeLieG (W.system.iteratedTotalF out 1) w = 0 from he] at hv
    exact (h_pos w.2.1.2).ne' (by simpa using hv.symm)
  · exact fun _ _ ↦ Or.inr
      ⟨SingleIntegrator.id_classKOn _, differentiable_id.differentiableOn⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst.fst
    · rw [first]
      unfold h
      fun_prop
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact row0 _
  · intro t _ z
    exact ContinuousLinearMap.ext fun u ↦ (row1 (t,z) u).trans (drift_row (t,z) u).symm

end
end Examples.ShortChannel
