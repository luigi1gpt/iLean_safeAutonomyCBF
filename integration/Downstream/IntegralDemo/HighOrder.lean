module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 4.2.2 on a second-order system with bounded controls

For x′ = y − x and y′ = −u, the two identity gains give ψ₁ = y and
the last row y − u. On [−1,1] its maximum B = y + 1 is attained at
−1. The gain 2 id gives a state-only candidate φ = y + 2. Starting
with both levels zero, this extremizer yields y = t, x = t − 1 + exp(−t).
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.HighOrder

noncomputable section

abbrev State := ℝ × ℝ

def S : ControlAffineSystem State ℝ where
  f z := (z.2 - z.1, 0)
  g _ := -ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := ((LipschitzWith.prod_snd.sub LipschitzWith.prod_fst).prodMk
    (LipschitzWith.const _)).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def b : State → ℝ := Prod.fst
def α (_ : ℕ) : ℝ → ℝ := id
def αf (r : ℝ) := 2 * r
def φ (z : State) := z.2 + 2
def path (t : ℝ) : State := (t - 1 + Real.exp (-t), t)

private theorem drift : S.lieF b = fun z ↦ z.2 - z.1 := by
  funext z
  rw [lieF, b, fderiv_fst]
  rfl

private theorem lower (z : State) : S.lieG b z = 0 := by
  rw [lieG, b, fderiv_fst]
  ext
  simp [S]

private theorem leading (z : State) :
    S.lieG (S.lieF b) z = -ContinuousLinearMap.id ℝ ℝ := by
  rw [drift, lieG]
  erw [((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub hasFDerivAt_fst).fderiv]
  ext
  simp [S]

theorem degree : S.HasRelativeDegreeOn b univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · change DifferentiableAt ℝ (S.lieF b) z
      rw [drift]
      exact differentiableAt_snd.sub differentiableAt_fst
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact lower z
  · intro z _ h
    have he : S.lieG (S.lieF b) z 1 = 0 := DFunLike.congr_fun h 1
    simp [leading] at he

theorem first : S.autonomousPsi b α 1 = Prod.snd := by
  funext z
  change S.lieF b z + z.1 = _
  rw [drift, sub_add_cancel]

theorem chain : S.HasHOCBFChain (b ∘ Prod.snd) α 2 0 := by
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), fun _ _ _ ↦ contDiff_snd.fst.contDiffAt,
    fun _ _ ↦ Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩, ?_, ?_, ?_⟩
  · intro i hi t _ z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_snd.fst
    · rw [hocbfPsi_autonomous, first]
      exact differentiableAt_snd.snd
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact lower z
  · intro t _ z
    rw [show 2 - 1 = (1 : ℕ) by decide, hocbfPsi_autonomous, first, iteratedTotalF_autonomous]
    change S.lieG Prod.snd z = S.lieG (S.lieF b) z
    rw [leading, lieG, fderiv_snd]
    rfl

theorem corner : S.IsFeasibilityCorner (S.autonomousPsi b α 1) univ (-1) := by
  refine ⟨⟨le_rfl, neg_one_lt_zero.le.trans zero_le_one⟩, fun z _ u hu ↦ ?_⟩
  rw [first, lieG, fderiv_snd]
  exact neg_le_neg hu.1

theorem barrier : S.highFeasibilityBarrier b α 1 (-1) = fun z ↦ z.2 + 1 := by
  funext z
  rw [highFeasibilityBarrier, first]
  simp [feasibilityBarrier, cbfValue, lieF, lieG, fderiv_snd, S, α, add_comm]

theorem residual (z : State) (u : ℝ) : S.highFeasibilityResidual b α 1 (-1) αf z u = φ z := by
  change S.cbfValue (S.highFeasibilityBarrier b α 1 (-1)) αf z u -
    S.cbfValue (S.autonomousPsi b α 1) (α 1) z u = _
  rw [barrier, first]
  simp [cbfValue, lieF, lieG, fderiv_add_const, fderiv_snd, S, α, αf, φ]
  ring

theorem recovered_degree : S.HasRelativeDegreeOn (S.highFeasibilityBarrier b α 1 (-1)) univ 1 := by
  apply highBarrier_degree_one_of_independent (αf := αf) chain univ_nonempty
  · intro z _
    rw [barrier]
    exact differentiableAt_snd.add_const 1
  · intro z _ u v
    rw [residual, residual]

theorem solution (T : ℝ) : IsSolutionOn (S.closedLoop fun _ ↦ -1) path (Icc 0 T) := by
  intro t _
  have hd := hasDerivAt_id' t
  have hx := (hd.sub_const 1).add hd.neg.exp
  have he : S.closedLoop (fun _ ↦ -1) (t, path t) =
      (1 + Real.exp (-t) * (-1), 1) := by
    ext <;> simp [closedLoop, S, path]
    ring
  rw [he]
  exact (hx.prodMk hd).hasDerivWithinAt

theorem initial : path 0 ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 0 := by
  rw [mem_hocbfRegion_iff]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp [hocbfPsi_zero, b, path]
  · rw [hocbfPsi_autonomous, first]
    exact le_rfl

theorem conditions :
    S.CandidateConditions (S.autonomousPsi b α 1) (α 1) (-1) αf univ φ 1 := by
  have hφ (z : State) : S.lieG φ z = -ContinuousLinearMap.id ℝ ℝ := by
    unfold φ
    rw [lieG, fderiv_add_const, fderiv_snd]
    rfl
  refine highCandidate_of_parallel chain (fun z _ u ↦ (residual z u).symm)
    ?_ ?_ one_pos ?_ ⟨neg_one_lt_zero.le, zero_le_one⟩
  · apply hasRelativeDegreeOn_one_iff.mpr
    refine ⟨univ_nonempty, fun _ _ ↦ differentiableAt_snd.add_const 2, ?_⟩
    intro z _ h
    have he : S.lieG φ z 1 = 0 := DFunLike.congr_fun h 1
    simp [hφ] at he
  · intro z _
    unfold φ
    rw [lieF, fderiv_add_const, fderiv_snd]
    exact le_rfl
  · intro z _
    rw [hφ, one_smul]
    exact (leading z).symm

private theorem smooth : ContDiff ℝ 1 (S.highFeasibilityBarrier b α 1 (-1)) := by
  rw [barrier]
  exact contDiff_snd.add contDiff_const

private theorem sign (r : ℝ) (hr : r < 0) : αf r ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le

private theorem gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

private theorem startB : 0 ≤ S.highFeasibilityBarrier b α 1 (-1) (path 0) := by
  simp [barrier, path]

private theorem startφ : 0 ≤ φ (path 0) := by
  simp [φ, path]

/-- Theorem 4.4. Check (4.25) on the actual segment and infer availability
of a bounded control for the original row at its terminal state. -/
theorem feasible (t : ℝ) (ht : 0 ≤ t) :
    (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t)).Nonempty := by
  refine hocbfInputs_nonempty_on_of_highBarrier corner (solution t)
    (fun _ _ ↦ mem_univ _) ((corner.high_iff (mem_univ _) 0).mpr startB)
    smooth sign ?_ t ⟨ht, le_rfl⟩
  intro s hs
  rw [barrier]
  simp [cbfValue, lieF, lieG, fderiv_add_const, fderiv_snd, αf, S, path]
  linarith [hs.1]

/-- Static Theorem 4.5 even at the limiting state y = −1. -/
theorem common (t : ℝ) (z : State) (hz : -1 ≤ z.2) :
    ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∩ S.safeInputs φ id z,
      u ∈ S.safeInputs (S.highFeasibilityBarrier b α 1 (-1)) αf z := by
  refine conditions.high_common_input corner (mem_univ _) ?_ ?_ gain t
  · rw [barrier]
    linarith
  · unfold φ
    linarith

/-- Constructive Theorem 4.5. The chosen input itself satisfies all rows. -/
theorem controller (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ φ (path t) ∧
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t) ∩ S.safeInputs φ id (path t) ∧
    (-1 : ℝ) ∈ S.safeInputs (S.highFeasibilityBarrier b α 1 (-1)) αf (path t) :=
  conditions.high_corner_solution corner (solution t) (fun _ _ ↦ mem_univ _) startB startφ
    (fun _ _ ↦ smooth.differentiable_one _) sign gain t ⟨ht, le_rfl⟩

/-- Use the actual hard row to propagate the entire intersection and
recover safety of the original position. -/
theorem safety (t : ℝ) (ht : 0 ≤ t) :
    path t ∈ S.hocbfRegion (b ∘ Prod.snd) α 2 t ∧ 0 ≤ b (path t) :=
  chain.region_and_output_on (solution t) initial (fun _ _ _ hr ↦ hr.le)
    (fun s hs ↦ (controller s hs.1).2.1.1) t ⟨ht, le_rfl⟩

end

end IntegralDemo.HighOrder
