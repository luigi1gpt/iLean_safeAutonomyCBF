module

public import ILeanSafeAutonomyCBF.OptimalControl.HardRows
public import ILeanSafeAutonomyCBF.HOCBF.Disturbed
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option linter.style.header false

/-! # From the hard rows to physical safety on a supplied execution

The initial tests cover every lower level. Regularity, interference by
the control at lower levels, and projections of the actual disturbance
are checked along the graph, without assuming state-box membership.
-/

@[expose] public noncomputable section

namespace SafeAutonomyCBF.FreeOCP

open Set ControlAffineSystem

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (P : FreeOCP E U ι κ σ)
  (R : HardSpec σ κ)

/-- Input fixed before the disturbance is chosen. All rows use that input.
Only the final levels are quantified here. -/
theorem mem_hardInputs_iff_forall {M : ℝ} (hM : 0 ≤ M) (t : ℝ) (x : E) (u : U) :
    u ∈ P.hardInputs R M t x ↔ u ∈ P.sys.inputs ∧ ∀ z : E, ‖z‖ ≤ M →
      ∀ j, 0 ≤ P.hardValue R j t x u + P.hardGradient R j t x z := by
  constructor
  · exact fun h ↦ ⟨h.1, fun z hz j ↦ (margin_iff_forall_add_nonneg hM).mp (h.2 j) z hz⟩
  · exact fun h ↦ ⟨h.1, fun j ↦ (margin_iff_forall_add_nonneg hM).mpr fun z hz ↦ h.2 z hz j⟩

theorem hardInputs_antitone (t : ℝ) (x : E) :
    Antitone (fun M ↦ P.hardInputs R M t x) :=
  fun _ _ h _ hu ↦ ⟨hu.1, fun j ↦
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (hu.2 j)⟩

/-- A lower projection nonnegative uniformly on a full positive-radius
ball must vanish. This is a limitation of this particular sufficient test. -/
theorem lower_projection_iff_zero {L : E →L[ℝ] ℝ} {M : ℝ} (hM : 0 < M) :
    (∀ z : E, ‖z‖ ≤ M → 0 ≤ L z) ↔ L = 0 := by
  constructor
  · intro h
    have hle : ‖L‖ * M ≤ 0 :=
      (margin_iff_forall_add_nonneg hM.le).mpr fun z hz ↦ by simpa only [zero_add] using h z hz
    by_contra hn
    exact (mul_pos (norm_pos_iff.mpr hn) hM).not_ge hle
  · rintro rfl z _
    exact le_rfl

/-- Initial intersection and graph hypotheses for the weighted chains.
The sign condition concerns the chosen extension on negative arguments. -/
structure HardChainOn (p : Plan E U) : Prop where
  initial : ∀ j, P.initial ∈ P.sys.hocbfRegion (P.hardBarrier j ∘ Prod.snd)
    (R.α j) (R.order j) P.t₀
  regular : ∀ j i, i < R.order j → ∀ t ∈ Icc P.t₀ p.T,
    DifferentiableAt ℝ (P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd) (R.α j) i) (t, p.x t)
  lower : ∀ j i, i + 1 < R.order j → ∀ t ∈ Icc P.t₀ p.T,
    P.sys.timeLieG (P.sys.hocbfPsi (P.hardBarrier j ∘ Prod.snd) (R.α j) i) (t, p.x t) = 0
  sign : ∀ j i, i < R.order j → ∀ r < (0 : ℝ), R.α j i r ≤ 0

/-- A standalone condition on levels strictly below the last derivative. -/
def LowerProjections (p : Plan E U) (w : ℝ → E) : Prop :=
  ∀ j i, i + 1 < R.order j → ∀ t ∈ Icc P.t₀ p.T,
    0 ≤ P.sys.hocbfGradient (P.hardBarrier j ∘ Prod.snd) (R.α j) i (t, p.x t) (w t)

theorem hardBarrier_differentiable (j : HardRow σ κ) : Differentiable ℝ (P.hardBarrier j) := by
  rcases j with j | (i | i)
  · exact (P.smooth j).differentiable one_ne_zero
  · exact (differentiable_const _).sub (P.states.coord i).differentiable
  · exact (P.states.coord i).differentiable.sub (differentiable_const _)

/-- Order one requires only the original safety and box tests at the initial point. -/
theorem unitLinear_chain (p : Plan E U) (hs : ∀ j, 0 ≤ P.b j P.initial)
    (hb : P.initial ∈ P.states.inputs) : P.HardChainOn HardSpec.unitLinear p := by
  constructor
  · intro j
    apply mem_hocbfRegion_iff.mpr
    rw [HardSpec.unitLinear_order]
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (P.hardBarrier_iff _).mpr ⟨hs, hb⟩ j
  · intro j i hi t _
    rw [HardSpec.unitLinear_order] at hi
    obtain rfl : i = 0 := by omega
    exact ((P.hardBarrier_differentiable j).comp differentiable_snd) _
  · intro j i hi
    rw [HardSpec.unitLinear_order] at hi
    omega
  · intro j i _ r hr
    change 1 * r ≤ 0
    simpa only [one_mul] using hr.le

variable {P R} {D : P.Tracking} {p : Plan E U} {M : ℝ → ℝ}

namespace Tracking.Execution

/-- Exact correction for a specified disturbance. Neither the state limits
nor the original safety inequalities are assumed along the execution. -/
theorem bounds_of_projected (hp : D.Execution p) (hc : P.HardChainOn R p)
    (hl : P.LowerProjections R p D.w)
    (hr : ∀ t ∈ Icc P.t₀ p.T, ∀ j, 0 ≤ P.hardValue R j t (p.x t) (p.u t) +
      P.hardGradient R j t (p.x t) (D.w t)) :
    ∀ t ∈ Icc P.t₀ p.T, (∀ j, 0 ≤ P.b j (p.x t)) ∧ p.x t ∈ P.states.inputs := by
  have h (t : ℝ) (ht : t ∈ Icc P.t₀ p.T) (j : HardRow σ κ) : 0 ≤ P.hardBarrier j (p.x t) := by
    have ha := hc.initial j
    rw [← hp.start] at ha
    have hs := hocbf_mem_on_disturbed (k := fun q ↦ p.u q.1) (w := D.w)
      hp.solution ha (hc.regular j) (hc.lower j) (hc.sign j) (hl j)
      (fun s h' ↦ hr s h' j) t ht
    exact mem_hocbfRegion_iff.mp hs 0 (R.order_pos j)
  exact fun t ht ↦ (P.hardBarrier_iff _).mp (h t ht)

/-- Assemble the physical comparison domain after verifying the other restrictions. -/
theorem physical_of_projected (hp : D.Execution p) (hc : P.HardChainOn R p)
    (hd : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X)
    (hi : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.sys.inputs)
    (hl : P.LowerProjections R p D.w)
    (hr : ∀ t ∈ Icc P.t₀ p.T, ∀ j, 0 ≤ P.hardValue R j t (p.x t) (p.u t) +
      P.hardGradient R j t (p.x t) (D.w t)) : D.Physical p := by
  have h := hp.bounds_of_projected hc hl hr
  exact ⟨hp, hi, hd, fun t ht ↦ (h t ht).2, fun j t ht ↦ (h t ht).1 j⟩

/-- Norm budget, common admissible input and a lower-level projection check. -/
theorem physical_of_hardInputs (hp : D.Execution p) (hc : P.HardChainOn R p)
    (hd : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X) (hl : P.LowerProjections R p D.w)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖D.w t‖ ≤ M t)
    (hu : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.hardInputs R (M t) t (p.x t)) : D.Physical p := by
  refine hp.physical_of_projected hc hd (fun t ht ↦ (hu t ht).1) hl ?_
  intro t ht
  exact ((P.mem_hardInputs_iff_forall R ((norm_nonneg _).trans (hw t ht)) _ _ _).mp
    (hu t ht)).2 _ (hw t ht)

/-- No disturbance. Use the printed rows, with their expansion checks. -/
theorem physical_of_printed (hp : D.Execution p) (hc : P.HardChainOn R p)
    (hd : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X)
    (hw : ∀ t ∈ Icc P.t₀ p.T, D.w t = 0)
    (he : ∀ t ∈ Icc P.t₀ p.T, ∀ j, P.ExpansionAt R j t (p.x t))
    (hu : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.box.inputs ∧
      ∀ j, 0 ≤ P.printedValue R j (p.x t) (p.u t)) : D.Physical p := by
  refine hp.physical_of_hardInputs (M := 0) hc hd ?_ ?_ ?_
  · intro j i _ t ht
    rw [hw t ht, map_zero]
  · intro t ht
    simp [hw t ht]
  · intro t ht
    exact (P.mem_hardInputs_zero_iff R _ _ _ (he t ht)).mpr (hu t ht)

/-- First-order unit gains. Only initial safety and box membership are needed
in addition to execution, model domain, budget and the common robust input. -/
theorem physical_of_unitLinear (hp : D.Execution p) (hs : ∀ j, 0 ≤ P.b j P.initial)
    (hb : P.initial ∈ P.states.inputs) (hd : ∀ t ∈ Icc P.t₀ p.T, p.x t ∈ P.X)
    (hw : ∀ t ∈ Icc P.t₀ p.T, ‖D.w t‖ ≤ M t)
    (hu : ∀ t ∈ Icc P.t₀ p.T, p.u t ∈ P.hardInputs HardSpec.unitLinear (M t) t (p.x t)) :
    D.Physical p := by
  refine hp.physical_of_hardInputs (P.unitLinear_chain p hs hb) hd ?_ hw hu
  intro j i hi
  rw [HardSpec.unitLinear_order] at hi
  omega

end Tracking.Execution

end SafeAutonomyCBF.FreeOCP
