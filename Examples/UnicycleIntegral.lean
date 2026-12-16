module

public import Examples.UnicycleDegree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

/-! # The force integrator and the two third-order inequalities

At every point off the obstacle centre, evaluate the library's HOCBF recursion
on the augmented state. The full chain rule differentiates the drift part of
the second derivative along **both** input directions.
-/

open SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open scoped Topology

namespace Examples.Unicycle

@[expose] public noncomputable section

abbrev Aug := State × ℝ
abbrev Point := ℝ × Aug
def unitGains (_ : ℕ) : ℝ → ℝ := id
def lifted (r : ℝ) (p : Point) := margin r p.2.1

/-- The new state is (z, u₂). The decision is (u₁, ν), with ν = u₂'. -/
def augmented (M : ℝ) : ControlAffineSystem Aug Input where
  f := fun y ↦ (flow y.1 (y.2 / M) 0, 0)
  g := fun _ ↦ ContinuousLinearMap.prod
    (ContinuousLinearMap.prod 0 <| ContinuousLinearMap.prod 0 <|
      ContinuousLinearMap.prod 0 <| ContinuousLinearMap.prod 0
        (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  inputs := Set.univ
  closed_inputs := isClosed_univ
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    unfold flow V angle yaw
    fun_prop
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem augmented_dynamics (M : ℝ) (y : Aug) (u : Input) :
    (augmented M).f y + (augmented M).g y u = (flow y.1 (y.2 / M) u.1, u.2) := by
  simp [augmented, flow]

/-- Equation (3.13). -/
def second (M r : ℝ) (z : State) (force : ℝ) : ℝ :=
  driftTwo z + force / M * N z + 2 * rate z + margin r z

/-- Equations (3.14) and (3.20) as printed. In (3.14) ν denotes the
derivative of the second input. In (3.20) it is the new decision. -/
def printed (M r : ℝ) (z : State) (u : Input) (ν : ℝ) : ℝ :=
  driftThree z + V z * K z * u.1 + driftN z / M * u.2 + N z / M * ν +
    3 * driftTwo z + 3 * (N z / M) * u.2 + 3 * rate z + margin r z

/-- The term L_g₂(L_f² b) u₂, from the derivative of the drift part alone. -/
def omitted (M : ℝ) (z : State) (force : ℝ) : ℝ :=
  force / M * (driftN z + V z * H z)

variable (M r : ℝ) {z : State} {t force : ℝ}

theorem first (hr : radius z ≠ 0) :
    (augmented M).hocbfPsi (lifted r) unitGains 1 (t, z, force) =
      rate z + margin r z := by
  have h := ((margin_along r hr (force / M) 0).fst force (0 : ℝ)).snd t (1 : ℝ)
  exact congrArg (· + margin r z) h.eq

private theorem near {p : Point} (hr : radius p.2.1 ≠ 0) :
    ∀ᶠ q : Point in 𝓝 p, radius q.2.1 ≠ 0 :=
  (radius_continuous.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually_ne hr

theorem first_along (hr : radius z ≠ 0) (w ν : ℝ) :
    Along ((augmented M).hocbfPsi (lifted r) unitGains 1) (t, z, force)
      (1, flow z (force / M) w, ν) (driftTwo z + force / M * N z + rate z) := by
  have h := (((rate_along hr (force / M) w).add
    (margin_along r hr (force / M) w)).fst force ν).snd t (1 : ℝ)
  have he : (augmented M).hocbfPsi (lifted r) unitGains 1 =ᶠ[𝓝 (t, z, force)]
      fun q ↦ rate q.2.1 + margin r q.2.1 :=
    (near (p := (t, z, force)) hr).mono fun _ hq ↦ first M r hq
  exact ⟨he.differentiableAt_iff.mpr h.diff, by rw [he.fderiv_eq]; exact h.eq⟩

theorem second_level (hr : radius z ≠ 0) :
    (augmented M).hocbfPsi (lifted r) unitGains 2 (t, z, force) = second M r z force := by
  change totalDerivative (augmented M).timeDrift
    ((augmented M).hocbfPsi (lifted r) unitGains 1) (t, z, force) +
    (augmented M).hocbfPsi (lifted r) unitGains 1 (t, z, force) = _
  rw [first M r hr]
  have h := (first_along M r (force := force) (t := t) hr 0 0).eq
  change fderiv ℝ _ (t, z, force) (1, flow z (force / M) 0, 0) + _ = _
  rw [h, second]
  ring

theorem second_along (hr : radius z ≠ 0) (w ν : ℝ) :
    Along ((augmented M).hocbfPsi (lifted r) unitGains 2) (t, z, force)
      (1, flow z (force / M) w, ν)
      (printed M r z (w, force) ν + omitted M z force - second M r z force) := by
  let h := flow z (force / M) w
  have hu : Along Prod.snd (z, force) (h, ν) ν :=
    ⟨differentiableAt_snd, by rw [fderiv_snd]; rfl⟩
  have h2 := (two_along hr (force / M) w).fst force ν
  have hN := (n_along hr (force / M) w).fst force ν
  have hd := (rate_along hr (force / M) w).fst force ν
  have hb := (margin_along r hr (force / M) w).fst force ν
  have had := (((h2.add ((hu.mul (Along.const _ _ M⁻¹)).mul hN)).add
    ((Along.const _ _ 2).mul hd)).add hb).snd t (1 : ℝ)
  have he : (augmented M).hocbfPsi (lifted r) unitGains 2 =ᶠ[𝓝 (t, z, force)]
      fun q ↦ second M r q.2.1 q.2.2 :=
    (near (p := (t, z, force)) hr).mono fun _ hq ↦ second_level M r hq
  simp only [second, div_eq_mul_inv] at he
  refine ⟨he.differentiableAt_iff.mpr had.diff, ?_⟩
  rw [he.fderiv_eq]
  refine had.eq.trans ?_
  dsimp only [printed, omitted, second]
  ring

/-- The actual HOCBF value agrees with (3.20) plus the missing term.
This compares real Fréchet derivatives, without assuming (3.14) or (3.20). -/
theorem full_value (hr : radius z ≠ 0) (w ν : ℝ) :
    (augmented M).hocbfValue (lifted r) unitGains 3 (t, z, force) (w, ν) =
      printed M r z (w, force) ν + omitted M z force := by
  let S := augmented M
  let b := S.hocbfPsi (lifted r) unitGains 2
  have h := second_along M r (force := force) (t := t) hr w ν
  have he := totalDerivative_closedLoop (S := S) (fun _ ↦ (w, ν)) h.diff
  rw [totalDerivative, closedLoop, augmented_dynamics] at he
  change totalDerivative S.timeDrift b (t, z, force) + b (t, z, force) +
    S.timeLieG b (t, z, force) (w, ν) = _
  rw [add_right_comm]
  change totalDerivative (augmented M).timeDrift _ _ + _ + _ = _
  rw [← he, h.eq]
  unfold b S
  rw [second_level M r hr, sub_add_cancel]

/-- The right-hand expression in (3.13) in Lie notation. -/
theorem second_lie (hr : radius z ≠ 0) (u : Input) :
    second M r z u.2 =
      (sys M).iteratedLieF (margin r) 2 z +
      (sys M).lieG ((sys M).iteratedLieF (margin r) 1) z (0, 1) * u.2 +
      2 * (sys M).iteratedLieF (margin r) 1 z + margin r z := by
  rw [second, drift_one M r hr, drift_two M r hr, row_two M r hr]
  dsimp
  ring

/-- The literal Lie expansion in (3.14), also used in (3.20). -/
theorem printed_lie (hr : radius z ≠ 0) (u : Input) (ν : ℝ) :
    printed M r z u ν =
      (sys M).iteratedLieF (margin r) 3 z +
      (sys M).lieG ((sys M).iteratedLieF (margin r) 2) z (1, 0) * u.1 +
      (sys M).lieF (fun q ↦ (sys M).lieG ((sys M).iteratedLieF (margin r) 1) q (0, 1)) z * u.2 +
      (sys M).lieG ((sys M).iteratedLieF (margin r) 1) z (0, 1) * ν +
      3 * (sys M).iteratedLieF (margin r) 2 z +
      3 * (sys M).lieG ((sys M).iteratedLieF (margin r) 1) z (0, 1) * u.2 +
      3 * (sys M).iteratedLieF (margin r) 1 z + margin r z := by
  rw [printed, drift_one M r hr, drift_two M r hr, drift_three M r hr,
    drift_force M r hr, row_three M r hr, row_two M r hr]
  dsimp
  ring

/-- In particular this is a different derivative from L_f(L_g₂ L_f b). -/
theorem omitted_lie (hr : radius z ≠ 0) (s : ℝ) :
    omitted M z s = (sys M).lieG ((sys M).iteratedLieF (margin r) 2) z (0, 1) * s := by
  rw [omitted, row_three M r hr]
  dsimp
  ring

theorem value_eq_printed_iff (hr : radius z ≠ 0) (w ν : ℝ) :
    (augmented M).hocbfValue (lifted r) unitGains 3 (t, z, force) (w, ν) =
      printed M r z (w, force) ν ↔
    (sys M).lieG ((sys M).iteratedLieF (margin r) 2) z (0, 1) * force = 0 := by
  rw [full_value M r hr, omitted_lie M r hr, add_eq_left]

section Original

variable {M : ℝ} {x : ℝ → State} {T : Set ℝ} {k : ℝ × State → Input}

def accel (M : ℝ) (y : Aug) := driftTwo y.1 + y.2 / M * N y.1

/-- First time derivative of (3.12) on any original solution, including endpoints. -/
theorem deriv_margin (hx : IsSolutionOn ((sys M).closedLoop k) x T)
    (ht : t ∈ T) (hr : radius (x t) ≠ 0) :
    HasDerivWithinAt (fun s ↦ margin r (x s)) (rate (x t)) T t := by
  have hd := hx t ht
  rw [closedLoop, dynamics] at hd
  have ha := margin_along r hr ((k (t, x t)).2 / M) (k (t, x t)).1
  have he := ha.diff.hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [ha.eq] at he
  exact he

/-- Second time derivative of (3.12), before adding the unit gains. -/
theorem deriv_rate (hx : IsSolutionOn ((sys M).closedLoop k) x T)
    (ht : t ∈ T) (hr : radius (x t) ≠ 0) :
    HasDerivWithinAt (fun s ↦ rate (x s)) (accel M (x t, (k (t, x t)).2)) T t := by
  have hd := hx t ht
  rw [closedLoop, dynamics] at hd
  have ha := rate_along hr ((k (t, x t)).2 / M) (k (t, x t)).1
  have he := ha.diff.hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [ha.eq] at he
  exact he

/-- Third time derivative of (3.12). This only needs the derivative of the
force along the original solution, not differentiability of the other input. -/
theorem deriv_accel (hx : IsSolutionOn ((sys M).closedLoop k) x T)
    (ht : t ∈ T) (hr : radius (x t) ≠ 0) {ν : ℝ}
    (hu : HasDerivWithinAt (fun s ↦ (k (s, x s)).2) ν T t) :
    HasDerivWithinAt (fun s ↦ accel M (x s, (k (s, x s)).2))
      (printed M r (x t) (k (t, x t)) ν + omitted M (x t) (k (t, x t)).2 -
        (3 * accel M (x t, (k (t, x t)).2) + 3 * rate (x t) + margin r (x t))) T t := by
  have hd := hx t ht
  rw [closedLoop, dynamics] at hd
  let u := k (t, x t)
  let h := flow (x t) (u.2 / M) u.1
  have hf : Along Prod.snd (x t, u.2) (h, ν) ν :=
    ⟨differentiableAt_snd, by rw [fderiv_snd]; rfl⟩
  have h2 := (two_along hr (u.2 / M) u.1).fst u.2 ν
  have hN := (n_along hr (u.2 / M) u.1).fst u.2 ν
  have hd2 := h2.add ((hf.mul (Along.const _ _ M⁻¹)).mul hN)
  have he := hd2.diff.hasFDerivAt.comp_hasDerivWithinAt t (hd.prodMk hu)
  erw [hd2.eq] at he
  unfold accel
  simp only [div_eq_mul_inv]
  convert! he using 1
  dsimp only [u, printed, omitted]
  ring

end Original

/-- The ordinary second-order HOCBF value on (3.11) agrees with (3.13).
This is also the second constrained level on the augmented state. -/
theorem original_second (hr : radius z ≠ 0) (u : Input) :
    (sys M).hocbfValue (margin r ∘ Prod.snd) unitGains 2 (t, z) u =
      (augmented M).hocbfPsi (lifted r) unitGains 2 (t, z, u.2) := by
  let b := (sys M).hocbfPsi (margin r ∘ Prod.snd) unitGains 1
  have he : b =ᶠ[𝓝 (t, z)] (fun q ↦ rate q.2 + margin r q.2) := by
    have hn : ∀ᶠ q : ℝ × State in 𝓝 (t, z), radius q.2 ≠ 0 :=
      (radius_continuous.comp continuous_snd).continuousAt.eventually_ne hr
    refine hn.mono fun q h ↦ ?_
    exact congrArg (· + margin r q.2) ((margin_along r h 0 0).snd q.1 (1 : ℝ)).eq
  have hd := ((rate_along hr (u.2 / M) u.1).add
    (margin_along r hr (u.2 / M) u.1)).snd t (1 : ℝ)
  have hs : DifferentiableAt ℝ b (t, z) := he.differentiableAt_iff.mpr hd.diff
  have h := totalDerivative_closedLoop (S := sys M) (fun _ ↦ u) hs
  rw [totalDerivative, closedLoop, dynamics, he.fderiv_eq, hd.eq] at h
  change totalDerivative (sys M).timeDrift b (t, z) + b (t, z) +
    (sys M).timeLieG b (t, z) u = _
  rw [add_right_comm, ← h, he.eq_of_nhds, second_level M r hr, second]
  ring

end
end Examples.Unicycle
