module

public import Examples.RobotCapQP
public import Examples.RobotDiskHold
public import ILeanSafeAutonomyCBF.Learning.Horizon
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety

/-! # Section 5.2.6. Executing the learned braking policy on the sample clock

Join the exact axial holds at their common endpoints. Uniqueness of each
QP decision and of the constant-input solution then fixes every replay
on the closed horizon, including the last sample.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace Examples.RobotDisks.CapRun

public section

/-- The acceleration is -b. The recurrence determines matching pieces for
all indices, while optimality is required only on the requested prefix. -/
theorem stitch (k : ℝ) (x v b : ℕ → ℝ) (n : ℕ)
    (hx0 : x 0 = 1) (hv0 : v 0 = 1.5)
    (hx : ∀ i, x (i + 1) = x i + v i / 10 - b i / 200)
    (hv : ∀ i, v (i + 1) = v i - b i / 10)
    (ho : ∀ i < n, ∀ z, (O.augmented () (cap k) (O.τ.tick i, axis (x i) (v i))).IsOptimal z ↔
      z = decision (v i) (b i)) :
    (∃ r, O.Window () (some (cap k)) good r n) ∧
      ∀ r, O.Window () (some (cap k)) good r n →
        (∀ i ≤ n, r.x (O.τ.tick i) = axis (x i) (v i)) ∧
        (∀ i < n, r.z i = decision (v i) (b i) ∧
          ∀ t ∈ Icc (O.τ.tick i) (O.τ.tick (i + 1)),
            r.x t = axisHold i (x i) (v i) (-(b i)) t) := by
  let pieces := fun i ↦ axisHold i (x i) (v i) (-(b i))
  have start : axis (x 0) (v 0) = good := by rw [hx0, hv0]; rfl
  have last (i : ℕ) : pieces i (O.τ.tick (i + 1)) = axis (x (i + 1)) (v (i + 1)) := by
    rw [hx i, hv i]
    simp only [pieces, axisHold_end, neg_div, sub_eq_add_neg]
  have run : SampledData.IsExecution O.τ (fun i ↦ S.closedLoop fun _ ↦ !₂[0, -(b i)])
      pieces :=
    ⟨fun i ↦ axisHold_ode i (x i) (v i) (-(b i)),
      fun i ↦ (last i).trans (axisHold_start _ _ _ _).symm⟩
  constructor
  · have tick_eq (i : ℕ) : O.τ.stitch pieces (O.τ.tick i) = axis (x i) (v i) :=
      (run.stitch_eq (left_mem_Icc.mpr (O.τ.strict i.lt_succ_self).le)).trans
        (axisHold_start _ _ _ _)
    refine ⟨⟨O.τ.stitch pieces, fun i ↦ decision (v i) (b i)⟩,
      (tick_eq 0).trans start, ?_, fun i _ ↦ run.solution_stitch i⟩
    intro i hi
    change (O.augmented () (cap k) (O.τ.tick i, O.τ.stitch pieces (O.τ.tick i))).IsOptimal _
    rw [tick_eq i]
    exact (ho i hi _).mpr rfl
  intro r hr
  have step (i : ℕ) (hi : i < n) (he : r.x (O.τ.tick i) = axis (x i) (v i)) :
      r.z i = decision (v i) (b i) ∧ EqOn r.x (pieces i) (Icc (O.τ.tick i) (O.τ.tick (i + 1))) := by
    have hopt := hr.optimal i hi
    rw [he] at hopt
    have hz := (ho i hi _).mp hopt
    have hd := hr.ode i hi
    rw [hz] at hd
    exact ⟨hz, ControlAffineSystem.constantInput_unique hd (run.solution i)
      (he.trans (axisHold_start _ _ _ _).symm)⟩
  have samples (i : ℕ) (hi : i ≤ n) : r.x (O.τ.tick i) = axis (x i) (v i) := by
    induction i with
    | zero => exact hr.start.trans start.symm
    | succ i ih =>
      exact ((step i hi (ih (Nat.le_of_succ_le hi))).2
        (right_mem_Icc.mpr (O.τ.strict i.lt_succ_self).le)).trans (last i)
  refine ⟨samples, fun i hi ↦ ?_⟩
  obtain ⟨hz, hs⟩ := step i hi (samples i hi.le)
  exact ⟨hz, fun _ ht ↦ hs ht⟩

end
end Examples.RobotDisks.CapRun
