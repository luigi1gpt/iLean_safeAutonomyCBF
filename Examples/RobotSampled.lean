module

public import Examples.RobotSymmetry
public import Examples.RobotReachability
public import ILeanSafeAutonomyCBF.SampledData.Coverage
public import ILeanSafeAutonomyCBF.SampledData.IntervalSafety
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Section 3.5. Straight motion across sampled robot optimizations

Each decision must actually attain the optimum at its own tick. The row and
effort may vary across ticks. Symmetry uses no assumption of safety within
a hold. The distance bound additionally needs obstacle clearance throughout
the executed pieces, not just at the updates.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

variable {E : Type} {τ : Schedule} {u : ℕ → Input} {I : Set ℝ}
  {soft : ℕ → AffineConstraint Input} {effort : ℕ → Input → ℝ}

/-- The commanded pair comes from a minimizer at the actual sampled state.
Only the slack is existential. No unique minimizer or feedback map is needed. -/
def SampleOptima (τ : Schedule) (qp : ℝ → E → AffineConstraint Input →
    (Input → ℝ) → PointProblem Input) (soft : ℕ → AffineConstraint Input)
    (effort : ℕ → Input → ℝ) (u : ℕ → Input) (x : ℕ → ℝ → E) : Prop :=
  ∀ n, (soft n).linear (1, 0) = 0 ∧ PenalizesSteering (effort n) ∧
    ∃ δ, (qp (τ.tick n) (x n (τ.tick n)) (soft n) (effort n)).IsOptimal (u n, δ)

/-- The command has no angular acceleration and the physical state stays on
the symmetry axis on each closed segment, including its right endpoint. -/
def StraightHolds (τ : Schedule) (read : E → State) (u : ℕ → Input)
    (x : ℕ → ℝ → E) : Prop :=
  ∀ n, (u n).1 = 0 ∧
    ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), Symmetric (read (x n t))

/-- Safety on each continuous path, independent of the tick optimizations. -/
def ClearHolds (τ : Schedule) (read : E → State) (x : ℕ → ℝ → E) : Prop :=
  ∀ n, ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), 0 ≤ margin radiusBound (read (x n t))

variable {read : E → State} {x : ℕ → ℝ → E}

/-- The active command and state at a switch are those of the new segment.
Coverage avoids evaluating either signal beyond the time domain of the run. -/
theorem StraightHolds.on_covered (h : StraightHolds τ read u x) (hc : τ.Covers I) :
    ∀ t ∈ I, (τ.hold u t).1 = 0 ∧ Symmetric (read (τ.stitch x t)) :=
  fun t ht ↦ ⟨(h (τ.index t)).1, (h (τ.index t)).2 t (Ico_subset_Icc_self (hc.mem_active ht))⟩

private theorem ClearHolds.noncentral (hs : ClearHolds τ read x) (n : ℕ) :
    radius (read (x n (τ.tick n))) ≠ 0 := by
  have h := hs n _ ⟨le_rfl, (τ.strict n.lt_succ_self).le⟩
  rw [margin, radiusBound] at h
  linarith

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℕ → ℝ × E → E}

/-- Pass the terminal state, never the old optimality certificate, to the
next tick. This argument works for clocks with finite accumulation as well. -/
private theorem straight_induction (hx : IsExecution τ F x)
    (h₀ : Symmetric (read (x 0 (τ.tick 0))))
    (choose : ∀ n, Symmetric (read (x n (τ.tick n))) → (u n).1 = 0)
    (preserve : ∀ n, Symmetric (read (x n (τ.tick n))) → (u n).1 = 0 →
      ∀ t ∈ Icc (τ.tick n) (τ.tick (n + 1)), Symmetric (read (x n t))) :
    StraightHolds τ read u x := by
  have tick (n : ℕ) : Symmetric (read (x n (τ.tick n))) := by
    induction n with
    | zero => exact h₀
    | succ n ih =>
      rw [← hx.join n]
      exact preserve n ih (choose n ih) _ ⟨(τ.strict n.lt_succ_self).le, le_rfl⟩
  exact fun n ↦ ⟨choose n (tick n), preserve n (tick n) (choose n (tick n))⟩

/-- Every requested instant belongs to a finite continuous prefix. The
requested set itself can be disconnected, but safety must hold in between. -/
theorem StraightHolds.separated (h : StraightHolds τ read u x) (hx : IsExecution τ F x)
    (hr : Continuous read) (h₀ : X (read (x 0 (τ.tick 0))) ≤ -5)
    (hs : ClearHolds τ read x) (hc : τ.Covers I) :
    ∀ t ∈ I, Separated (read (τ.stitch x t)) := by
  intro t ht
  obtain ⟨n, hn⟩ := hc t ht
  have hpre : τ.Covers (Icc (τ.tick 0) (τ.tick (n + 1))) := by
    intro s hmem
    obtain ⟨i, _, hi⟩ := τ.cover_prefix n hmem
    exact ⟨i, hi⟩
  apply target_separation (x := fun s ↦ read (τ.stitch x s))
    (hr.comp_continuousOn (hx.continuousOn_prefix n) |>.fst) _ _
    _ t ⟨(τ.strict.monotone (Nat.zero_le n)).trans hn.1, hn.2⟩
  · rw [hx.stitch_eq (n := 0) ⟨le_rfl, (τ.strict Nat.zero_lt_one).le⟩]
    exact h₀
  · exact fun s hmem ↦ (h.on_covered hpre s hmem).2.1
  · intro s hmem
    obtain ⟨i, hi⟩ := hpre s hmem
    rw [hx.stitch_eq hi]
    exact hs i s hi
end

variable {z : ℕ → ℝ → State} {y : ℕ → ℝ → Aug}

/-- Ordinary QP, holding the physical force. -/
theorem ordinary_straight (hx : IsHeldExecution τ (sys mass) u z)
    (h₀ : Symmetric (z 0 (τ.tick 0))) (hr : ∀ n, radius (z n (τ.tick n)) ≠ 0)
    (ho : SampleOptima τ ordinaryQP soft effort u z) : StraightHolds τ id u z := by
  refine straight_induction hx.execution h₀ ?_ (fun n ↦ ordinary_segment (hx.execution.solution n))
  intro n hz
  obtain ⟨hs, he, δ, hδ⟩ := ho n
  exact Symmetric.ordinary_zero hz (hr n) hs he hδ

/-- Integral QP, holding the force rate. The physical force can vary. -/
theorem integral_straight (hy : IsHeldExecution τ (augmented mass) u y)
    (h₀ : Symmetric (y 0 (τ.tick 0)).1) (hr : ∀ n, radius (y n (τ.tick n)).1 ≠ 0)
    (ho : SampleOptima τ integralQP soft effort u y) : StraightHolds τ Prod.fst u y := by
  refine straight_induction hy.execution h₀ ?_ (fun n ↦ integral_segment (hy.execution.solution n))
  intro n hz
  obtain ⟨hs, he, δ, hδ⟩ := ho n
  exact Symmetric.integral_zero hz (hr n) hs he hδ

/-- From the specified physical start, a safe straight execution remains
at least 30 metres from the target. No stopping conclusion is used. -/
theorem ordinary_unreachable (hx : IsHeldExecution τ (sys mass) u z)
    (h₀ : z 0 (τ.tick 0) = initial) (ho : SampleOptima τ ordinaryQP soft effort u z)
    (hs : ClearHolds τ id z) (hc : τ.Covers I) :
    ∀ t ∈ I, (τ.hold u t).1 = 0 ∧ Symmetric (τ.stitch z t) ∧ Separated (τ.stitch z t) := by
  have h := ordinary_straight hx (h₀.symm ▸ initial_symmetric) hs.noncentral ho
  have hleft : X (z 0 (τ.tick 0)) ≤ -5 := by rw [h₀]; norm_num [X, initial]
  exact fun t ht ↦ ⟨(h.on_covered hc t ht).1, (h.on_covered hc t ht).2,
    h.separated hx.execution continuous_id hleft hs hc t ht⟩

/-- The integral result only fixes the five physical initial coordinates. -/
theorem integral_unreachable (hy : IsHeldExecution τ (augmented mass) u y)
    (h₀ : (y 0 (τ.tick 0)).1 = initial) (ho : SampleOptima τ integralQP soft effort u y)
    (hs : ClearHolds τ Prod.fst y) (hc : τ.Covers I) :
    ∀ t ∈ I, (τ.hold u t).1 = 0 ∧ Symmetric (τ.stitch y t).1 ∧ Separated (τ.stitch y t).1 := by
  have h := integral_straight hy (h₀.symm ▸ initial_symmetric) hs.noncentral ho
  have hleft : X (y 0 (τ.tick 0)).1 ≤ -5 := by rw [h₀]; norm_num [X, initial]
  exact fun t ht ↦ ⟨(h.on_covered hc t ht).1, (h.on_covered hc t ht).2,
    h.separated hy.execution continuous_fst hleft hs hc t ht⟩

end
end Examples.Robot
