module

public import Examples.UnicycleIntegral
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

/-! # Example 3.4. Relative degrees after the force integrator

At every point off the centre both first rows vanish. The third input
row on the augmented state is (v K, N / M). Its nonvanishing needs only
one active coefficient, while a pair of third orders requires both.
-/

open SafeAutonomyCBF.ControlAffineSystem Set
open scoped Topology

namespace Examples.Unicycle

@[expose] public noncomputable section

/-- Autonomous output underlying the time-state function `lifted r`. -/
def liftedMargin (r : ℝ) (y : Aug) : ℝ := margin r y.1

variable (M r : ℝ) {y : Aug}

private theorem below_one (hr : radius y.1 ≠ 0) (u : Input) :
    Along (liftedMargin r) y (flow y.1 (y.2 / M) u.1, u.2) (rate y.1) :=
  (margin_along r hr (y.2 / M) u.1).fst y.2 u.2

private theorem below_two (hr : radius y.1 ≠ 0) (u : Input) :
    Along ((augmented M).iteratedLieF (liftedMargin r) 1) y
      (flow y.1 (y.2 / M) u.1, u.2) (accel M y) := by
  have h := (rate_along hr (y.2 / M) u.1).fst y.2 u.2
  have he : (augmented M).iteratedLieF (liftedMargin r) 1 =ᶠ[𝓝 y] fun a ↦ rate a.1 :=
    ((radius_continuous.comp continuous_fst).continuousAt.eventually_ne hr).mono fun _ hq ↦
      (below_one M r hq (0, 0)).eq
  exact ⟨he.differentiableAt_iff.mpr h.diff, by rw [he.fderiv_eq]; exact h.eq⟩

private theorem leading_rate (hr : radius y.1 ≠ 0) (u : Input) :
    Along ((augmented M).iteratedLieF (liftedMargin r) 2) y
      (flow y.1 (y.2 / M) u.1, u.2)
      (driftThree y.1 + u.1 * (V y.1 * K y.1) + y.2 / M * (driftN y.1 + V y.1 * H y.1) +
        (u.2 / M * N y.1 + y.2 / M * driftN y.1)) := by
  have he : (augmented M).iteratedLieF (liftedMargin r) 2 =ᶠ[𝓝 y]
      fun a ↦ driftTwo a.1 + a.2 / M * N a.1 :=
    ((radius_continuous.comp continuous_fst).continuousAt.eventually_ne hr).mono fun _ hq ↦
      (below_two M r hq (0, 0)).eq
  have hu : Along Prod.snd y (flow y.1 (y.2 / M) u.1, u.2) u.2 :=
    ⟨differentiableAt_snd, by rw [fderiv_snd]; rfl⟩
  have h₂ := (two_along hr (y.2 / M) u.1).fst y.2 u.2
  have hN := (n_along hr (y.2 / M) u.1).fst y.2 u.2
  have h := h₂.add ((hu.mul (Along.const _ _ M⁻¹)).mul hN)
  simp only [div_eq_mul_inv] at he
  refine ⟨he.differentiableAt_iff.mpr h.diff, ?_⟩
  rw [he.fderiv_eq]
  exact h.eq.trans (by ring)

private theorem lifted_sub (b : Aug → ℝ) (y : Aug) (u : Input) :
    (augmented M).lieG b y u = fderiv ℝ b y (flow y.1 (y.2 / M) u.1, u.2) -
      fderiv ℝ b y (flow y.1 (y.2 / M) 0, 0) := by
  rw [← augmented_dynamics, map_add]
  exact (add_sub_cancel_left _ _).symm

theorem lifted_row_lower (hr : radius y.1 ≠ 0) (i : ℕ) (hi : i + 1 < 3) :
    (augmented M).lieG ((augmented M).iteratedLieF (liftedMargin r) i) y = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [lifted_sub, zero_apply, sub_eq_zero]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (below_one M r hr u).eq.trans (below_one M r hr (0, 0)).eq.symm
  · exact (below_two M r hr u).eq.trans (below_two M r hr (0, 0)).eq.symm

/-- The new decision is (u₁,ν), not (u₁,u₂). -/
theorem lifted_row_three (hr : radius y.1 ≠ 0) (u : Input) :
    (augmented M).lieG ((augmented M).iteratedLieF (liftedMargin r) 2) y u =
      u.1 * (V y.1 * K y.1) + u.2 / M * N y.1 := by
  rw [lifted_sub, (leading_rate M r hr u).eq]
  have hz := (leading_rate M r hr (0, 0)).eq
  dsimp at hz
  rw [hz]
  ring

private theorem lifted_smooth (hr : radius y.1 ≠ 0) (i : ℕ) (hi : i < 3) :
    DifferentiableAt ℝ ((augmented M).iteratedLieF (liftedMargin r) i) y := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact (below_one M r hr 0).diff
  · exact (below_two M r hr 0).diff
  · exact (leading_rate M r hr 0).diff

variable {D : Set Aug}

/-- The force integrator promotes (3,2) on the state projection to (3,3)
on the augmented region, and conversely. -/
theorem lifted_pair_iff (hM : 0 < M) (hne : D.Nonempty) (hr : ∀ y ∈ D, radius y.1 ≠ 0) :
    (augmented M).HasRelativeDegreeSetOn (liftedMargin r) D directions (fun _ ↦ 3) ↔
      (sys M).HasRelativeDegreeSetOn (margin r) (Prod.fst '' D) directions orders := by
  rw [degree_pair_iff M r hM (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hr y hy)]
  constructor
  · intro h
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      have he : (augmented M).HasChannelDegreeOn (liftedMargin r) D (1, 0) 3 := h 0
      simpa [lifted_row_three M r (hr y hy)] using he.leading y hy
    · rintro _ ⟨y, hy, rfl⟩
      have he : (augmented M).HasChannelDegreeOn (liftedMargin r) D (0, 1) 3 := h 1
      simpa [lifted_row_three M r (hr y hy), hM.ne'] using he.leading y hy
  · rintro ⟨hv, hn⟩ j
    change (augmented M).HasChannelDegreeOn (liftedMargin r) D (directions j) 3
    refine ⟨hne, by decide, fun i hi y hy ↦ lifted_smooth M r (hr y hy) i hi, ?_, ?_⟩
    · intro i hi y hy
      rw [lifted_row_lower M r (hr y hy) i hi, zero_apply]
    · intro y hy
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simpa [directions, lifted_row_three M r (hr y hy)] using hv y.1 (mem_image_of_mem _ hy)
      · simpa [directions, lifted_row_three M r (hr y hy), hM.ne'] using
          hn y.1 (mem_image_of_mem _ hy)

/-- The full row has order three iff at least one coefficient is active at
each point. The active direction need not be fixed throughout the region. -/
theorem lifted_degree_iff (hM : 0 < M) (hne : D.Nonempty) (hr : ∀ y ∈ D, radius y.1 ≠ 0) :
    (augmented M).HasRelativeDegreeOn (liftedMargin r) D 3 ↔
      ∀ y ∈ D, V y.1 * K y.1 ≠ 0 ∨ N y.1 ≠ 0 := by
  constructor
  · intro h y hy
    by_contra! hn
    apply h.leading y hy
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp [lifted_row_three M r (hr y hy), hn.1, hn.2]
  · intro h
    refine ⟨hne, by decide, fun i hi y hy ↦ lifted_smooth M r (hr y hy) i hi,
      fun i hi y hy ↦ lifted_row_lower M r (hr y hy) i hi, ?_⟩
    intro y hy he
    rcases h y hy with hv | hn
    · exact hv (by simpa [lifted_row_three M r (hr y hy)] using DFunLike.congr_fun he (1, 0))
    · exact hn (by simpa [lifted_row_three M r (hr y hy), hM.ne'] using
        DFunLike.congr_fun he (0, 1))

end
end Examples.Unicycle
