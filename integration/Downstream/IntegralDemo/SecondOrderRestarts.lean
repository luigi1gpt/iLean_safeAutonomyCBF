module

import IntegralDemo.PositivePlant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Theorem 5.1 with a genuine second-order classifier and arbitrary horizon

First characterize the physical planning problem using its initial constraint
and a concrete trajectory. The input check is pointwise on the whole plane.
Only then apply the general theorem to arbitrary solutions and construct
nonempty executions. The last proof instead needs only short segments.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning IntegralDemo.PositivePlant

namespace IntegralDemo.SecondOrderRestarts

noncomputable section

def problem (T : ℝ) (hT : 0 < T) : OCP State ℝ Unit where
  sys := S
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  T := T
  T_pos := hT
  initial := 0
  target := (1, 0)
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one
  b := H
  smooth := contDiff_fst

variable (T : ℝ) (hT : 0 < T)

/-- A new plan from z with its own local clock, independent of Theorem 5.1. -/
theorem plan {z : State} (hz : 0 ≤ z.1) :
    ({ problem T hT with initial := z } : OCP State ℝ Unit).Feasible (path z) (fun _ ↦ 0) :=
  ⟨⟨start z, path_on z (Icc 0 T),
    fun _ _ ↦ zero_mem⟩, fun _ ht ↦ nonneg hz ht.1⟩

theorem feasible_iff (z : State) :
    z ∈ (problem T hT).feasibleStarts ↔ 0 ≤ z.1 :=
  ⟨fun hz ↦ OCP.IsFeasible.initial_safe (P := { problem T hT with initial := z }) hz,
    fun hz ↦ ⟨_, _, plan T hT hz⟩⟩

theorem exact_region : C.Exact (problem T hT).feasibleStarts :=
  Set.ext fun z ↦ ⟨fun hz ↦ (feasible_iff T hT z).mpr (hz ()),
    fun hz _ ↦ (feasible_iff T hT z).mp hz⟩

/-- No feasibility assumption at the current time is needed. -/
theorem joint (t : ℝ) (z : State) : k (t, z) ∈ C.jointInputs S z :=
  inputs z (u := 0) ⟨le_rfl, zero_le_one⟩

/-- LEARN-067 itself, using the second-order initial test for every feasible state. -/
theorem invariant :
    IsFeasibilityForwardInvariant (S.closedLoop k) (problem T hT).feasibleStarts :=
  regular.forwardInvariant_of_exact (exact_region T hT) (fun z _ ↦ higher z)
    (fun x _ _ t _ ↦ joint t (x t))

/-- A fresh plan, with its own state and input, at each time of every solution. -/
theorem restarts {x : ℝ → State} (hx : IsSolution (S.closedLoop k) x)
    (hz : 0 ≤ (x 0).1) (t : ℝ) (ht : 0 ≤ t) :
    ∃ y u, ({ problem T hT with initial := x t } : OCP State ℝ Unit).Feasible y u :=
  ((problem T hT).feasibilityForwardInvariant_iff k).mp (invariant T hT) x hx
    ((feasible_iff T hT _).mpr hz) t ht

/-- The witness is the explicit solution. Recover both initial levels from
the core at each restart and check the new plan with the original horizon. -/
theorem along_path (z : State) (hz : 0 ≤ z.1) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (path z t).1 ∧ 0 ≤ S.autonomousPsi H α 1 (path z t) ∧
      ∃ y u, ({ problem T hT with initial := path z t } : OCP State ℝ Unit).Feasible y u := by
  have hr := restarts T hT (solution z) (by rw [start]; exact hz) t ht
  have hc : path z t ∈ C.core S := by
    rw [regular.core_eq_of_exact (exact_region T hT) (fun w _ ↦ higher w)]
    exact hr
  exact ⟨(hc ()).2 0 (by decide), (hc ()).2 1 (by decide), hr⟩

/-- Extract an actual global run, with the levels and the plans on that same run. -/
theorem run (z : State) (hz : 0 ≤ z.1) :
    ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧ ∀ t ≥ 0,
      0 ≤ (x t).1 ∧ 0 ≤ S.autonomousPsi H α 1 (x t) ∧
        ∃ y u, ({ problem T hT with initial := x t } : OCP State ℝ Unit).Feasible y u := by
  obtain ⟨x, hx, he, hr⟩ := regular.exists_restarts_of_exact (P := problem T hT) (k := k)
    (exact_region T hT) (fun w _ ↦ higher w) (fun y _ _ t _ ↦ joint t (y t))
    (complete.onSet _) ((feasible_iff T hT z).mpr hz)
  refine ⟨x, hx, he, ?_⟩
  intro t ht
  obtain ⟨hc, _, plans⟩ := hr t ht
  exact ⟨(hc ()).2 0 (by decide), (hc ()).2 1 (by decide), plans⟩

/-- Include the boundary and every initial velocity. -/
example (v : ℝ) :
    ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = (0, v) ∧ ∀ t ≥ 0,
      0 ≤ (x t).1 ∧ 0 ≤ S.autonomousPsi H α 1 (x t) ∧
        ∃ y u, ({ problem T hT with initial := x t } : OCP State ℝ Unit).Feasible y u :=
  run T hT (0, v) le_rfl

/-- Restart the physical clock at a. The short time δ need not equal the
planning horizon T. No hypothesis about the terminal state is used. -/
theorem segment (z : State) (a δ : ℝ) :
    IsSolutionOn (S.closedLoop k) (fun t ↦ path z (t - a)) (Icc a (a + δ)) := by
  have hm : MapsTo (fun t ↦ t - a) (Icc a (a + δ)) (Icc 0 δ) :=
    fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  intro t ht
  have hd : HasDerivWithinAt (fun r ↦ r - a) 1 (Icc a (a + δ)) t :=
    ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
  simpa only [one_smul, Function.comp_def, k, ControlAffineSystem.closedLoop] using
    (path_on z (Icc 0 δ) _ (hm ht)).scomp t hd hm

theorem run_from_segments (z : State) (hz : 0 ≤ z.1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, IsSolution (S.closedLoop k) x ∧ x 0 = z ∧
      ∀ t ≥ 0, x t ∈ C.core S ∧ k (t, x t) ∈ C.jointInputs S (x t) ∧
        ∃ y u, ({ problem T hT with initial := x t } : OCP State ℝ Unit).Feasible y u := by
  have hc : z ∈ C.core S := by
    rw [regular.core_eq_of_exact (exact_region T hT) (fun w _ ↦ higher w)]
    exact (feasible_iff T hT z).mpr hz
  refine regular.exists_restarts_of_uniform_step (P := problem T hT) (k := k)
    ((C.exact_iff _).mp (exact_region T hT)).1 hδ ?_ hc
  intro a _ w _
  exact ⟨_, segment w a δ, by simp [start], fun t _ ↦ joint t _⟩

end
end IntegralDemo.SecondOrderRestarts
