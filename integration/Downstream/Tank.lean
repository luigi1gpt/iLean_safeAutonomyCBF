module

import ILeanSafeAutonomyCBF

/-! # A downstream application of the public CBF API

A tank drains at unit rate. Inflow u belongs to [0, 1], so x' = -1 + u.
Choosing u = 1 balances the outflow even at the boundary x = 0.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

#check ControlAffineSystem.IsCBFWith.forwardInvariant
#check IsForwardInvariant.exists_safe_solution
#check IsForwardInvariant.inter

namespace Tank

noncomputable section

def plant : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ -1
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := Icc 0 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem full_inflow (z : ℝ) (hz : z ∈ safeSet id) :
    (1 : ℝ) ∈ plant.safeInputs id id z := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  simpa [cbfValue, lieF, lieG, plant, fderiv_id] using (show 0 ≤ z from hz)

theorem barrier : plant.IsCBFWith id id := by
  refine ⟨contDiff_id, Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
    strictMono_id.strictMonoOn _, rfl⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨hadm, hsafe⟩ := full_inflow z hz
    exact le_iSup_of_le (⟨1, hadm⟩ : plant.inputs) (EReal.coe_nonneg.mpr hsafe)
  · intro z _ h
    have h1 := DFunLike.congr_fun h 1
    simp [lieG, plant, fderiv_id] at h1

theorem invariant : IsForwardInvariant (plant.closedLoop fun _ ↦ 1) (safeSet id) :=
  barrier.forwardInvariant (LipschitzWith.const (1 : ℝ)).locallyLipschitz
    (fun _ _ ↦ full_inflow)

theorem complete : IsForwardComplete (plant.closedLoop fun _ ↦ 1) := by
  intro z
  refine ⟨fun _ ↦ z, ?_, rfl⟩
  intro t _
  simpa [closedLoop, plant] using (hasDerivAt_const t z).hasDerivWithinAt (s := Ici 0)

theorem exists_nonnegative_solution (z : ℝ) (hz : 0 ≤ z) :
    ∃ x, IsSolution (plant.closedLoop fun _ ↦ 1) x ∧ x 0 = z ∧
      ∀ t : ℝ, 0 ≤ t → 0 ≤ x t :=
  invariant.exists_safe_solution complete hz

/-! ## Section 2.5: optimize at the sampling times, then hold the chosen inflow

Start at the target level 1. With unit sampling period the tank drains to zero
on the first piece, then the controller keeps the level at zero. The CBF row
is enforced at the updates. Safety between them needs a separate proof.
-/

namespace Sampled

open SampledData

def P : OCP ℝ ℝ Unit where
  sys := plant
  box := InputBox.scalar 0 1
  inputs_eq := Set.ext fun _ ↦ InputBox.mem_scalar.symm
  T := 1
  T_pos := zero_lt_one
  initial := 1
  target := 1
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def D : P.CBFData where
  α := id
  classK := barrier.classK
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ h ↦ mul_self_pos.mpr h

theorem qp (z : ℝ) : (D.pointwise z).IsQuadraticProgram (Option Unit × Bool) :=
  D.pointwise_isQP z isQuadraticObjective_norm_sq

theorem unique (z : ℝ) (hz : 0 ≤ z) : (D.pointwise z).HasUniqueOptimum := by
  have hc : IsCompact P.box.inputs := InputBox.isCompact_scalar 0 1
  exact D.pointwise_hasUniqueOptimum z hc (D.pointwise_isFeasible_of_cbf z hc barrier hz)
    zero_lt_one (fun _ ↦ rfl)

theorem row (z u : ℝ) : plant.cbfValue id id z u = -1 + u + z := by
  simp [cbfValue, lieF, lieG, plant, fderiv_id]

private theorem residual (z u : ℝ) :
    plant.clfValue D.V D.ε z u = fderiv ℝ D.V z (-1 + u) + (z - 1) * (z - 1) := by
  change fderiv ℝ D.V z (-1) + fderiv ℝ D.V z u + 1 * D.V z = _
  rw [map_add, one_mul]
  rfl

/-- At the target, zero input and zero slack achieve zero cost. -/
theorem initial_optimal : (D.pointwise 1).IsOptimal (0, 0) := by
  have hd : HasDerivAt D.V 0 1 := by
    have hV (z : ℝ) : D.V z = (z - 1) ^ 2 := (sq _).symm
    rw [hasDerivAt_iff_isLittleO]
    simpa [hV, Real.norm_eq_abs] using
      Asymptotics.isLittleO_pow_sub_sub (1 : ℝ) (show 1 < 2 from one_lt_two)
  constructor
  · rw [D.pointwise_feasible_iff]
    change (0 : ℝ) ∈ (InputBox.scalar 0 1).inputs ∧ 0 ≤ plant.cbfValue id id 1 0 ∧
      plant.clfValue D.V D.ε 1 0 ≤ 0
    simp [row, residual, hd.hasFDerivAt.fderiv]
  · rintro ⟨u, d⟩ _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * (0 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 + 1 * d ^ 2
    simpa using add_nonneg (sq_nonneg ‖u‖) (sq_nonneg d)

/-- At the boundary the hard row forces full inflow, then the slack is at least one. -/
theorem boundary_optimal : (D.pointwise 0).IsOptimal (1, 1) := by
  constructor
  · exact ⟨full_inflow 0 (show (0 : ℝ) ≤ 0 from le_rfl), by
      change plant.clfValue D.V D.ε 0 1 ≤ 1
      simp [residual]⟩
  · rintro ⟨u, d⟩ h
    have hb : 0 ≤ plant.cbfValue id id 0 u := h.1.2
    rw [row, add_zero, neg_add_eq_sub, sub_nonneg] at hb
    have hu : u ∈ Icc (0 : ℝ) 1 := h.1.1
    obtain rfl := le_antisymm hu.2 hb
    have hd : plant.clfValue D.V D.ε 0 1 ≤ d := h.2
    simp [residual] at hd
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ zero_le_one (zero_le_one.trans hd)).mpr hd) zero_le_one)

def clock := Schedule.periodic 0 1 zero_lt_one

theorem tick (n : ℕ) : clock.tick n = n := by simp [clock, Schedule.periodic]

def decision : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | _ + 1 => (1, 1)

def inflow (n : ℕ) := (decision n).1

def level : ℕ → ℝ → ℝ
  | 0 => fun t ↦ 1 - t
  | _ + 1 => fun _ ↦ 0

/-- Each sample uses the actual initial state of its piece. -/
theorem sample_optimal (n : ℕ) :
    (D.pointwise (level n (clock.tick n))).IsOptimal (decision n) := by
  cases n with
  | zero => simpa [level, tick, decision] using initial_optimal
  | succ => exact boundary_optimal

theorem held : IsHeldExecution clock plant inflow level := by
  refine ⟨fun n ↦ (sample_optimal n).1.1.1, ⟨?_, ?_⟩⟩
  · intro n t _
    cases n with
    | zero =>
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        simp [sub_add_eq_sub_sub]
      simpa [closedLoop, plant, inflow, decision, level] using
        hd.hasDerivWithinAt (s := Icc (clock.tick 0) (clock.tick 1))
    | succ n =>
      simpa [closedLoop, plant, inflow, decision, level] using
        (hasDerivWithinAt_const (x := t)
          (s := Icc (clock.tick (n + 1)) (clock.tick (n + 1 + 1))) (0 : ℝ))
  · intro n
    cases n <;> simp [level, tick]

/-- At a switch the new input applies immediately. -/
theorem actual_dynamics (n : ℕ) :
    IsSolutionOn (plant.closedLoop fun p ↦ clock.hold inflow p.1) (clock.stitch level)
      (Ico (clock.tick n) (clock.tick (n + 1))) :=
  held.solution_hold n

/-- Safety follows from the explicit pieces, independently of the sampled row. -/
theorem safe : ∀ t ≥ 0, 0 ≤ clock.stitch level t := by
  have hc : clock.Covers (Ici 0) := by
    simpa only [tick, Nat.cast_zero] using
      clock.covers_of_tendsto (Schedule.periodic_tendsto 0 1 zero_lt_one)
  refine held.execution.safe_of_step (C := Ici 0) hc ?_ ?_
  · simp [level, tick]
  · intro n _ t ht
    cases n with
    | zero => exact sub_nonneg.mpr (by simpa [tick] using ht.2)
    | succ => exact le_rfl

/-- Even the unique optimizer at the sample need not maintain the row between updates. -/
theorem row_negative {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    plant.cbfValue id id (clock.stitch level t) (clock.hold inflow t) < 0 := by
  have h : t ∈ Ico (clock.tick 0) (clock.tick (0 + 1)) := by
    simpa [tick] using (show t ∈ Ico (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩)
  rw [held.execution.stitch_eq (Ico_subset_Icc_self h), clock.hold_eq inflow h, row]
  simpa [level, inflow, decision, sub_eq_add_neg] using ht.1

/-- The held input and the associated slack are precisely the unique minimizer
at the last sampled state. This does not assert optimality at intermediate states. -/
theorem hold_optimal {n : ℕ} {t : ℝ} (ht : t ∈ Ico (clock.tick n) (clock.tick (n + 1)))
    (w : ℝ × ℝ) :
    (D.pointwise (clock.stitch level (clock.tick n))).IsOptimal w ↔
      w = (clock.hold inflow t, (decision n).2) := by
  have hn : 0 ≤ clock.tick n := by simp [tick]
  have hu := unique _ (safe _ hn)
  have hs : (D.pointwise (clock.stitch level (clock.tick n))).IsOptimal (decision n) := by
    rw [held.execution.stitch_eq (n := n) ⟨le_rfl, (clock.strict n.lt_succ_self).le⟩]
    exact sample_optimal n
  rw [clock.hold_eq inflow ht]
  change _ ↔ w = decision n
  exact ⟨fun hw ↦ ExistsUnique.unique hu hw hs, fun hw ↦ hw.symm ▸ hs⟩

/-- The water level reaches zero exactly when the held inflow changes from 0 to 1. -/
theorem first_update :
    clock.stitch level 0 = P.initial ∧ clock.hold inflow 0 = 0 ∧
    clock.stitch level 1 = 0 ∧ clock.hold inflow 1 = 1 := by
  have h (n : ℕ) : clock.stitch level n = level n n ∧ clock.hold inflow n = inflow n := by
    rw [← tick n]
    exact ⟨held.execution.stitch_eq ⟨le_rfl, (clock.strict n.lt_succ_self).le⟩,
      clock.hold_tick inflow n⟩
  simpa [level, inflow, decision, P, and_assoc] using And.intro (h 0) (h 1)

end Sampled

end

end Tank
