module

import all Tests.Counterexamples.RestartConflict
import ILeanSafeAutonomyCBF.EventDriven.RestartProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Regression tests for the restart decision, including open-set nonattainment. -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.RestartConflict

noncomputable section

theorem no_restart : ¬ Q.CanRestart C (field plant) := by
  rintro ⟨u, hu, h⟩
  exact (outside u hu).not_ge (h ()).le

/-- Even a non-strict upper bound fails in counterexample 152. -/
example (G : ℝ → Unit → ℝ) (hc : Q.Certifies C (field plant) G)
    (η : ℝ) (hη : 0 ≤ η) : ¬ (Q.guarded C G η).IsFeasible := by
  intro hf
  obtain ⟨u, hu, h⟩ := (Q.guarded C G η).isFeasible_iff.mp hf
  exact (outside u hu).not_ge
    ((hc u hu ()).trans ((le_add_of_nonneg_right hη).trans (h ())))

example (η : ℝ) (hη : 0 < η) :
    ¬ (Q.guarded C (Q.actualRate C (field plant)) η).HasOptimum := by
  rintro ⟨z, hz⟩
  exact no_restart (Q.guarded_canRestart (fun _ _ _ ↦ le_rfl) hη ⟨z, hz.1⟩)

/-- A loose but certified estimate may reject a perfectly matched plant. -/
example : Q.CanRestart C (field model) ∧
    Q.Certifies C (field model) (fun _ _ ↦ 1) ∧
    ∀ η > 0, ¬ (Q.guarded C (fun _ _ ↦ 1) η).IsFeasible := by
  refine ⟨⟨_, feasible.1, ?_⟩, ?_, ?_⟩
  · simp [Program.actualRate, errorRate, Q, C]
  · intro u hu i
    simp [Program.actualRate, errorRate, Q, C]
  · intro η hη hf
    obtain ⟨u, _, _, h⟩ := Q.guarded_isFeasible_iff.mp hf
    exact (lt_add_of_pos_right (1 : ℝ) hη).not_ge (h ())

/- A different plant with x' = 2u - 2. The exact restart rate is |u - 2|,
so the open strict constraint changes [1,2] to (1,2]. -/
def F (_ v : ℝ) := v + (v - 2)

theorem magnitude (v : ℝ) (i : Unit) : Q.actualRate C F v i = |v - 2| := by
  simp [Program.actualRate, errorRate, Q, C, model, system, field, F]

def strictPoint : PointProblem (Unit → ℝ) :=
  { Q.point with hard := {u | u ∈ Q.point.hard ∧
    ∀ i, Q.actualRate C F (command Q.dir u) i < C.v i} }

theorem interval (u : Unit → ℝ) : u ∈ strictPoint.hard ↔ u () ∈ Ioc (1 : ℝ) 2 := by
  change (u ∈ Q.point.hard ∧ ∀ i, Q.actualRate C F (command Q.dir u) i < C.v i) ↔ _
  rw [hard_iff, physical, mem_Ioc]
  constructor
  · rintro ⟨h, hb⟩
    have ha := hb ()
    rw [magnitude, abs_lt] at ha
    change -(1 : ℝ) < u () - 2 ∧ _ at ha
    exact ⟨by linarith [ha.1], h.2⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨h.le, h'⟩, fun i ↦ ?_⟩
    rw [magnitude, abs_lt]
    change -(1 : ℝ) < u () - 2 ∧ u () - 2 < 1
    constructor <;> linarith

theorem zero_slack (u : Unit → ℝ) : Q.point.residual u ≤ 0 := by
  norm_num [Program.point, Q, C, model, system, clfValue, lieF, lieG, command]

theorem open_failure : strictPoint.IsFeasible ∧ ¬ strictPoint.HasOptimum := by
  refine ⟨⟨(fun _ ↦ 2, 0), (interval _).mpr ⟨by norm_num, le_rfl⟩, zero_slack _⟩, ?_⟩
  rintro ⟨⟨u, δ⟩, hu, hmin⟩
  obtain ⟨hl, hr⟩ := (interval u).mp hu.1
  let v : Unit → ℝ := fun _ ↦ (1 + u ()) / 2
  have hv : v ∈ strictPoint.hard := (interval v).mpr ⟨by dsimp [v]; linarith,
    by dsimp [v]; linarith⟩
  have h := hmin (v, 0) ⟨hv, zero_slack v⟩
  change Q.point.cost (u, δ) ≤ Q.point.cost (v, 0) at h
  rw [cost, cost] at h
  dsimp [v] at h
  nlinarith [sq_nonneg δ, sq_nonneg (u () - 1)]

/-- A zero reserve retains the old optimum exactly on the forbidden boundary. -/
example : (Q.guarded C (Q.actualRate C F) 0).IsOptimal (fun _ ↦ 1, 0) ∧
    (fun _ ↦ (1 : ℝ)) ∉ strictPoint.hard := by
  refine ⟨Q.guarded_optimal_of_optimal optimum (fun i ↦ ?_), ?_⟩
  · rw [physical, magnitude]
    norm_num [C]
  · rw [interval]
    simp

/-- Every fixed reserve in (0,1] attains its new minimum at 1 + η. -/
theorem guarded_min (η : ℝ) (hp : 0 < η) (hle : η ≤ 1) :
    (Q.guarded C (Q.actualRate C F) η).IsOptimal (fun _ ↦ 1 + η, 0) := by
  refine ⟨Q.guarded_feasible_iff.mpr ⟨⟨(hard_iff _).mpr
    ⟨by dsimp; linarith, by dsimp; linarith⟩, zero_slack _⟩, fun i ↦ ?_⟩, ?_⟩
  · rw [physical, magnitude]
    change |1 + η - 2| + η ≤ 1
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rintro ⟨u, δ⟩ hu
    have h := (Q.guarded_feasible_iff.mp hu).2 ()
    rw [physical, magnitude] at h
    change |u () - 2| + η ≤ 1 at h
    have hlow : 1 + η ≤ u () := by linarith [neg_le_abs (u () - 2)]
    change Q.point.cost (fun _ ↦ 1 + η, 0) ≤ Q.point.cost (u, δ)
    rw [cost, cost]
    nlinarith [sq_nonneg δ, sq_nonneg (u () - (1 + η))]

example : Q.CanRestart C F ∧ ∃ η > 0, (Q.guarded C (Q.actualRate C F) η).HasOptimum := by
  have hc : IsCompact {u | command Q.dir u ∈ Q.box.inputs} := by
    have hset : {u | command Q.dir u ∈ Q.box.inputs} =
        Icc (fun _ ↦ (-2 : ℝ)) (fun _ ↦ 2) := by
      ext u
      change command Q.dir u ∈ (InputBox.scalar (-2) 2).inputs ↔ _
      rw [physical, InputBox.mem_scalar, mem_Icc]
      exact ⟨fun h ↦ ⟨fun i ↦ by cases i; exact h.1, fun i ↦ by cases i; exact h.2⟩,
        fun h ↦ ⟨h.1 (), h.2 ()⟩⟩
    rw [hset]
    exact isCompact_Icc
  have hg : ∀ i, Continuous (fun v ↦ Q.actualRate C F v i) := by
    intro i
    simp_rw [magnitude]
    exact (continuous_id.sub continuous_const).abs
  have h : Q.CanRestart C F := by
    obtain ⟨z, hz⟩ := open_failure.1
    exact ⟨z.1, hz.1⟩
  exact ⟨h, (Q.canRestart_iff_hasOptimum hc hg).mp h⟩

end

end Counterexamples.RestartConflict
