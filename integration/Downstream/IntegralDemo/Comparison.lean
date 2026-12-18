module

import ILeanSafeAutonomyCBF
import all IntegralDemo.HighOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A strict scaled lower bound on the downstream second-order plant

With x′ = y − x, y′ = −u and |u| ≤ 1 the exact margin is B = y + 1.
For y ≤ 1/4 the level L = y + 1/4 satisfies 2 L < B. Its row with gain
2 id splits as (y − u) + (y + 1/2). We test a static point, the maximizing
input −1 on [0, 1/4], and the equilibrium input 0 on an arbitrary horizon.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open IntegralDemo.HighOrder (State S b α path first corner barrier solution)

namespace IntegralDemo.Comparison

noncomputable section

def X : Set State := {z | z.2 ≤ 1 / 4}
def L : State → ℝ := fun z ↦ z.2 + 1 / 4
def ψ : State → ℝ := fun z ↦ z.2 + 1 / 2

private theorem dL (z : State) : fderiv ℝ L z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_snd.add_const (1 / 4 : ℝ)).fderiv

private theorem dψ (z : State) : fderiv ℝ ψ z = ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_snd.add_const (1 / 2 : ℝ)).fderiv

theorem strict_bound (z : State) (hz : z ∈ X) :
    2 * L z < S.highFeasibilityBarrier b α 1 (-1) z := by
  change z.2 ≤ 1 / 4 at hz
  rw [barrier]
  unfold L
  linarith

theorem comparison : S.HighFeasibilityComparison b α 1 (-1) X L ψ 2 := by
  refine ⟨⟨corner.1, fun z _ ↦ corner.2 z (mem_univ _)⟩, zero_lt_two,
    fun z hz ↦ (strict_bound z hz).le, ?_, ?_⟩
  · intro z _ u
    rw [first]
    simp [L, ψ, cbfValue, lieF, lieG, dL, fderiv_snd, S, α]
    ring
  · intro z _
    simp [lieF, lieG, dψ, S]

private theorem unit_gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

private theorem level_smooth : ContDiff ℝ 1 L := contDiff_snd.add contDiff_const
private theorem candidate_smooth : ContDiff ℝ 1 ψ := contDiff_snd.add contDiff_const

/-- A negative lower bound coexists with joint feasibility. -/
theorem conservative (t : ℝ) :
    let z : State := (0, -1 / 2)
    L z < 0 ∧ ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∩ S.safeInputs ψ id z,
      u ∈ S.safeInputs L (fun r ↦ 2 * r) z := by
  intro z
  have hz : z ∈ X := by change z.2 ≤ 1 / 4; norm_num [z]
  have hp : 0 ≤ ψ z := by norm_num [ψ, z]
  refine ⟨by norm_num [L, z], (comparison.common_iff hz hp unit_gain t).mp ?_⟩
  rw [barrier]
  norm_num [z]

/-- Whenever the candidate is nonnegative on X, the maximizing input itself works. -/
theorem selected (t : ℝ) (z : State) (hz : z ∈ X) (hp : 0 ≤ ψ z) :
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∩ S.safeInputs ψ id z ∧
      (-1 : ℝ) ∈ S.safeInputs L (fun r ↦ 2 * r) z := by
  refine comparison.corner_mem hz ?_ hp unit_gain t
  rw [barrier]
  unfold ψ at hp
  linarith

/-- A fixed maximizing input constructs a joint signal on the domain of comparison. -/
theorem extremal :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4), 0 ≤ ψ (path t) ∧ 0 ≤ L (path t) ∧
      (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t) ∩ S.safeInputs ψ id (path t) ∧
      (-1 : ℝ) ∈ S.safeInputs L (fun r ↦ 2 * r) (path t) :=
  comparison.corner_solution (solution _) (fun _ ht ↦ ht.2)
    (by norm_num [L, path]) (by norm_num [ψ, path])
    (fun _ _ ↦ level_smooth.differentiable_one _)
    (fun _ _ ↦ candidate_smooth.differentiable_one _) unit_gain

/-- Infer pointwise feasibility from the lower level and its row alone. -/
theorem available :
    ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      (S.hocbfInputs (b ∘ Prod.snd) α 2 (t, path t)).Nonempty := by
  refine hocbfInputs_nonempty_on_of_lower_bound comparison.corner comparison.pos.le
    comparison.lower (solution _) (fun _ ht ↦ ht.2) (by norm_num [L, path]) level_smooth
    (β := fun r ↦ 2 * r) (fun _ hr ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le) ?_
  intro t ht
  simp [L, cbfValue, lieF, lieG, dL, S, path]
  linarith [ht.1]

/-- A different input satisfies the original and candidate rows at equilibrium. -/
theorem equilibrium (T : ℝ) :
    ∀ _ ∈ Icc 0 T, 0 ≤ ψ (0, 0) ∧ 0 ≤ L (0, 0) ∧
      (0 : ℝ) ∈ S.safeInputs L (fun r ↦ 2 * r) (0, 0) := by
  have hy : IsSolutionOn (S.closedLoop fun _ ↦ 0) (fun _ ↦ (0, 0)) (Icc 0 T) := by
    intro t _
    have he : S.closedLoop (fun _ ↦ 0) (t, (0, 0)) = 0 := by
      ext <;> simp [closedLoop, S]
    rw [he]
    exact hasDerivWithinAt_const _ _ _
  have hz : ((0, 0) : State) ∈ X := by change (0 : ℝ) ≤ 1 / 4; norm_num
  refine comparison.preserve hy (fun _ _ ↦ hz) (by norm_num [L]) (by norm_num [ψ])
    level_smooth candidate_smooth (αu := id) (fun _ h ↦ h.le) ?_
  intro t _
  have hu : (0 : ℝ) ∈ S.inputs := ⟨neg_one_lt_zero.le, zero_le_one⟩
  refine ⟨⟨hu, ?_⟩, hu, ?_⟩
  · rw [hocbfValue_eq_cbfValue_last, first]
    simp [cbfValue, lieF, fderiv_snd, S, α]
  · norm_num [cbfValue, lieF, dψ, S, ψ]

end

end IntegralDemo.Comparison
