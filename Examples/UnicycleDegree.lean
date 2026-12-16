module

public import Examples.Unicycle
public import ILeanSafeAutonomyCBF.Dynamics.ChannelDegree
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Ring

/-! # Example 3.3. Input rows and the ordered pair of channel degrees

The columns are angular acceleration and longitudinal force, in that order.
Neighbourhood equalities keep every derivative away from the obstacle centre.
-/

open SafeAutonomyCBF.ControlAffineSystem Set
open scoped Topology

namespace Examples.Unicycle

@[expose] public noncomputable section

variable (M r : ℝ) {z : State}

private theorem row_sub (b : State → ℝ) (z : State) (u : Input) :
    (sys M).lieG b z u = fderiv ℝ b z (flow z (u.2 / M) u.1) -
      fderiv ℝ b z (flow z 0 0) := by
  rw [← dynamics, map_add]
  exact (add_sub_cancel_left _ _).symm

theorem drift_one (hr : radius z ≠ 0) :
    (sys M).iteratedLieF (margin r) 1 z = rate z :=
  (margin_along r hr 0 0).eq

private theorem near_one (hr : radius z ≠ 0) :
    (sys M).iteratedLieF (margin r) 1 =ᶠ[𝓝 z] rate :=
  (radius_continuous.continuousAt.eventually_ne hr).mono fun _ h ↦ drift_one M r h

theorem drift_two (hr : radius z ≠ 0) :
    (sys M).iteratedLieF (margin r) 2 z = driftTwo z := by
  change fderiv ℝ ((sys M).iteratedLieF (margin r) 1) z (flow z 0 0) = _
  rw [(near_one M r hr).fderiv_eq, (rate_along hr 0 0).eq, zero_mul, add_zero]

private theorem near_two (hr : radius z ≠ 0) :
    (sys M).iteratedLieF (margin r) 2 =ᶠ[𝓝 z] driftTwo :=
  (radius_continuous.continuousAt.eventually_ne hr).mono fun _ h ↦ drift_two M r h

theorem drift_three (hr : radius z ≠ 0) :
    (sys M).iteratedLieF (margin r) 3 z = driftThree z := by
  change fderiv ℝ ((sys M).iteratedLieF (margin r) 2) z (flow z 0 0) = _
  rw [(near_two M r hr).fderiv_eq, (two_along hr 0 0).eq,
    zero_mul, add_zero, zero_mul, add_zero]

theorem row_one (hr : radius z ≠ 0) (u : Input) :
    (sys M).lieG ((sys M).iteratedLieF (margin r) 0) z u = 0 := by
  rw [iteratedLieF_zero, row_sub, (margin_along r hr _ _).eq,
    (margin_along r hr 0 0).eq, sub_self]

theorem row_two (hr : radius z ≠ 0) (u : Input) :
    (sys M).lieG ((sys M).iteratedLieF (margin r) 1) z u = u.2 / M * N z := by
  rw [row_sub, (near_one M r hr).fderiv_eq, (rate_along hr _ _).eq, (rate_along hr 0 0).eq]
  ring

/-- The force column of this row also contributes to the third time derivative. -/
theorem row_three (hr : radius z ≠ 0) (u : Input) :
    (sys M).lieG ((sys M).iteratedLieF (margin r) 2) z u =
      u.1 * (V z * K z) + u.2 / M * (driftN z + V z * H z) := by
  rw [row_sub, (near_two M r hr).fderiv_eq, (two_along hr _ _).eq, (two_along hr 0 0).eq]
  ring

/-- The drift derivative of the earlier force coefficient, a separate term in (3.14). -/
theorem drift_force (hr : radius z ≠ 0) :
    (sys M).lieF (fun w ↦ (sys M).lieG ((sys M).iteratedLieF (margin r) 1) w (0, 1)) z =
      driftN z / M := by
  have he : (fun w ↦ (sys M).lieG ((sys M).iteratedLieF (margin r) 1) w (0, 1)) =ᶠ[𝓝 z]
      (fun w ↦ 1 / M * N w) :=
    (radius_continuous.continuousAt.eventually_ne hr).mono fun _ h ↦ row_two M r h (0, 1)
  have hd := (Along.const z (flow z 0 0) (1 / M)).mul (n_along hr 0 0)
  rw [lieF, he.fderiv_eq]
  change fderiv ℝ (fun w ↦ 1 / M * N w) z (flow z 0 0) = _
  rw [hd.eq]
  ring

private theorem smooth_rows (hr : radius z ≠ 0) (i : ℕ) (hi : i < 3) :
    DifferentiableAt ℝ ((sys M).iteratedLieF (margin r) i) z := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact (margin_along r hr 0 0).diff
  · exact (rate_along hr 0 0).diff.congr_of_eventuallyEq (near_one M r hr)
  · exact (two_along hr 0 0).diff.congr_of_eventuallyEq (near_two M r hr)

variable {D : Set State}

/-- Angular acceleration first appears in row three exactly where the
speed and transverse projection are both nonzero. -/
theorem angular_degree_iff (hne : D.Nonempty) (hr : ∀ z ∈ D, radius z ≠ 0) :
    (sys M).HasChannelDegreeOn (margin r) D (1, 0) 3 ↔
      ∀ z ∈ D, V z * K z ≠ 0 := by
  have lead (z : State) (hz : z ∈ D) :
      (sys M).lieG ((sys M).iteratedLieF (margin r) 2) z (1, 0) = V z * K z := by
    simp [row_three M r (hr z hz)]
  constructor
  · intro h z hz
    rw [← lead z hz]
    exact h.leading z hz
  · intro h
    refine ⟨hne, by decide, fun i hi z hz ↦ smooth_rows M r (hr z hz) i hi, ?_, ?_⟩
    · intro i hi z hz
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact row_one M r (hr z hz) _
      · simp [row_two M r (hr z hz)]
    · intro z hz
      rw [show 3 - 1 = 2 by decide, lead z hz]
      exact h z hz

/-- Force first appears in row two exactly where the longitudinal
projection is nonzero. -/
theorem force_degree_iff (hM : 0 < M) (hne : D.Nonempty) (hr : ∀ z ∈ D, radius z ≠ 0) :
    (sys M).HasChannelDegreeOn (margin r) D (0, 1) 2 ↔ ∀ z ∈ D, N z ≠ 0 := by
  have lead (z : State) (hz : z ∈ D) :
      (sys M).lieG ((sys M).iteratedLieF (margin r) 1) z (0, 1) ≠ 0 ↔ N z ≠ 0 := by
    simp [row_two M r (hr z hz), hM.ne']
  constructor
  · exact fun h z hz ↦ (lead z hz).mp (h.leading z hz)
  · intro h
    refine ⟨hne, by decide, fun i hi z hz ↦ smooth_rows M r (hr z hz) i (by omega),
      ?_, fun z hz ↦ (lead z hz).mpr (h z hz)⟩
    intro i hi z hz
    obtain rfl : i = 0 := by omega
    exact row_one M r (hr z hz) _

/-- Channel 0 corresponds to the book's u₁ and channel 1 to u₂. -/
def directions (j : Fin 2) : Input := if j = 0 then (1, 0) else (0, 1)

def orders (j : Fin 2) : ℕ := if j = 0 then 3 else 2

theorem directions_span : Submodule.span ℝ (range directions) = ⊤ := by
  apply top_unique
  intro u _
  have h₁ := Submodule.subset_span (R := ℝ) (mem_range_self (f := directions) 0)
  have h₂ := Submodule.subset_span (R := ℝ) (mem_range_self (f := directions) 1)
  have he : u = u.1 • directions 0 + u.2 • directions 1 := by
    ext <;> simp [directions]
  exact he.symm ▸ (Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂))

/-- The ordered pair (3,2) on a region is conditional, even away from the centre. -/
theorem degree_pair_iff (hM : 0 < M) (hne : D.Nonempty) (hr : ∀ z ∈ D, radius z ≠ 0) :
    (sys M).HasRelativeDegreeSetOn (margin r) D directions orders ↔
      (∀ z ∈ D, V z * K z ≠ 0) ∧ ∀ z ∈ D, N z ≠ 0 := by
  constructor
  · intro h
    exact ⟨(angular_degree_iff M r hne hr).mp (h 0), (force_degree_iff M r hM hne hr).mp (h 1)⟩
  · rintro ⟨h₁, h₂⟩ j
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (angular_degree_iff M r hne hr).mpr h₁
    · exact (force_degree_iff M r hM hne hr).mpr h₂

/-- On the same region, Definition 3.1 detects the force channel at order two. -/
theorem overall_degree
    (h : (sys M).HasRelativeDegreeSetOn (margin r) D directions orders) :
    (sys M).HasRelativeDegreeOn (margin r) D 2 := by
  apply (h.hasRelativeDegreeOn_iff_isLeast directions_span).mpr
  refine ⟨⟨1, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  unfold orders
  split <;> decide

/-- A stationary vehicle cannot be assigned this pair on a region containing it. -/
theorem not_pair_at_rest (hz : z ∈ D) (hr : radius z ≠ 0) (hv : V z = 0) :
    ¬(sys M).HasRelativeDegreeSetOn (margin r) D directions orders := by
  intro h
  have ha : (sys M).HasChannelDegreeOn (margin r) D (1, 0) 3 := h 0
  apply ha.leading z hz
  simp [row_three M r hr, hv]

end
end Examples.Unicycle
