module

public import Examples.PACBFSampledModel
public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveFeasibility
import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Two policies from one physical initial state in counterexample 130

The zero command is held over successive sampling intervals. Its row
vanishes before the first sampled equality. A different constant input
can hold any prescribed nonnegative safety margin, including zero.
-/

open Set MeasureTheory SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.PACBF

namespace Examples.PACBFSampled

@[expose] public noncomputable section

private theorem joint_eval (y : State) (t : ℝ) (u : U) :
    (joint S A).closedLoop (fun _ ↦ (u, 0)) (t, y) =
      ((-3 * y.1.2 ^ 2 + u 0 - 3 * y.1.2 ^ 2 * (1 + y.1.1) * u 1, 1), 0) := by
  apply Prod.ext _ (Subsingleton.elim _ _)
  change S.f y.1 + S.g y.1 0 + S.g y.1 u = _
  rw [map_zero, add_zero, dynamics]

def path (t : ℝ) : State := (((1 - t) ^ 3, t - 1), 0)

theorem held_solution :
    IsSolution ((joint S A).closedLoop (fun _ ↦ (0, 0))) path := by
  intro t _
  have ht := hasDerivAt_id' t
  have hx := (ht.const_sub 1).pow 3
  have hd := (hx.prodMk (ht.sub_const 1)).prodMk (hasDerivAt_const t (0 : Z))
  convert! hd.hasDerivWithinAt using 1
  rw [joint_eval]
  norm_num [path]
  ring

/-- This branch is forced by the held command over every closed subinterval. -/
theorem held_unique {a d : ℝ} {y : ℝ → State} (ha : 0 ≤ a)
    (hy : IsSolutionOn ((joint S A).closedLoop (fun _ ↦ (0, 0))) y (Icc a d))
    (hi : y a = path a) : EqOn y path (Icc a d) :=
  constantInput_unique hy
    (IsSolutionOn.mono (T := Ici 0) held_solution (fun _ ht ↦ ha.trans ht.1)) hi

theorem interior_start : (path 0).1 ∈ interior {x | 0 ≤ D.b x} := by
  have ho : IsOpen {x : E | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have hs : {x : E | 0 < x.1} ⊆ {x | 0 ≤ D.b x} :=
    fun x h ↦ (show 0 < x.1 from h).le
  apply interior_maximal hs ho
  norm_num [path]

theorem path_safe_iff (t : ℝ) : path t ∈ safe S A D t ↔ t ≤ 1 := by
  have hc : 0 ≤ (1 - t) ^ 3 ↔ t ≤ 1 := by
    rw [(show Odd 3 from ⟨1, rfl⟩).pow_nonneg_iff, sub_nonneg]
  refine ⟨fun h ↦ hc.mp (h.1 0 (by decide)), fun h ↦ ⟨?_, ?_⟩⟩
  · intro j hj
    change j < 1 at hj
    obtain rfl : j = 0 := by omega
    exact hc.mpr h
  · intro j hj
    change j + 1 < 1 at hj
    omega

theorem initial : path 0 ∈ safe S A D 0 := (path_safe_iff 0).mpr zero_le_one

theorem unsafe_after {t : ℝ} (ht : 1 < t) : D.b (path t).1 < 0 := by
  change (1 - t) ^ 3 < 0
  rw [(show Odd 3 from ⟨1, rfl⟩).pow_neg_iff, sub_neg]
  exact ht

/-- Holding the safety coordinate fixed leaves the clock free to run. -/
def stationary (c t : ℝ) : State := ((c, t - 1), 0)

def holdInput (c : ℝ) : U := vec 0 (-(1 + c)⁻¹)

theorem holdInput_mem {c : ℝ} (hc : 0 ≤ c) : holdInput c ∈ box := by
  have h : 1 ≤ 1 + c := le_add_of_nonneg_right hc
  have hp := zero_lt_one.trans_le h
  intro i
  fin_cases i
  · exact ⟨by change (-1 : ℝ) ≤ 0; norm_num, le_rfl⟩
  · exact ⟨neg_le_neg (inv_le_one_of_one_le₀ h), neg_nonpos.mpr (inv_pos.mpr hp).le⟩

private theorem cancel_drift {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    -3 * s ^ 2 + holdInput c 0 - 3 * s ^ 2 * (1 + c) * holdInput c 1 = 0 := by
  have h : 1 + c ≠ 0 := by linarith
  rw [holdInput, vec_zero, vec_one, mul_neg, mul_assoc (3 * s ^ 2), mul_inv_cancel₀ h]
  ring

theorem stationary_solution {c : ℝ} (hc : 0 ≤ c) :
    IsSolution ((joint S A).closedLoop (fun _ ↦ (holdInput c, 0))) (stationary c) := by
  intro t _
  have hx := (hasDerivAt_const t c).prodMk ((hasDerivAt_id' t).sub_const 1)
  convert! (hx.prodMk (hasDerivAt_const t (0 : Z))).hasDerivWithinAt using 1
  rw [joint_eval]
  dsimp only [stationary]
  rw [cancel_drift hc]

/-- Original constraints for a fixed physical experiment with zero auxiliary blocks. -/
def physicalProblem (T : ℝ) (hT : 0 < T) : TimedProblem E Z U (Fin 2) 0 where
  S := S
  A := A
  box := {
    coord := EuclideanSpace.proj
    lower := fun _ _ ↦ -1
    upper := fun _ _ ↦ 0
    lower_lip := fun _ ↦ ⟨_, LipschitzWith.const _⟩
    upper_lip := fun _ ↦ ⟨_, LipschitzWith.const _⟩ }
  T := T
  T_pos := hT
  initial := path 0
  b := D.b
  hard := fun t y w ↦ w.1 ∈ PACBF.inputs S A D (value S A D) t y w.2.1

/-- Physical feasibility includes the whole prefix, even at duration zero. -/
def physical (t : ℝ) : Prop :=
  0 ≤ t ∧ ∃ (x : ℝ → E) (u : ℝ → U), x 0 = (path 0).1 ∧
    IsSolutionOn (S.closedLoop fun p ↦ u p.1) x (Icc 0 t) ∧
    (∀ s ∈ Icc 0 t, u s ∈ box) ∧ (∀ s ∈ Icc 0 t, 0 ≤ D.b (x s)) ∧
    IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 t

theorem physical_iff {t : ℝ} (ht : 0 < t) :
    physical t ↔ ∃ x u, (physicalProblem t ht).OriginalFeasible x u ∧
      IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume 0 t := by
  constructor
  · rintro ⟨_, x, u, hx, hs, hu, hb, hi⟩
    exact ⟨x, u, ⟨⟨hx, hs, fun s h ↦ ⟨hu s h, hu s h⟩⟩, hb⟩, hi⟩
  · rintro ⟨x, u, h, hi⟩
    exact ⟨ht.le, x, u, h.start, h.solution, fun s hs ↦ (h.inputs s hs).1, h.safe, hi⟩

theorem hold_one : holdInput 1 = vec 0 (-1 / 2) := by
  norm_num [holdInput, div_eq_mul_inv]

theorem physical_of_nonneg {t : ℝ} (ht : 0 ≤ t) : physical t := by
  refine ⟨ht, fun s ↦ (stationary 1 s).1, fun _ ↦ holdInput 1,
    by norm_num [stationary, path], ?_, fun _ _ ↦ holdInput_mem zero_le_one,
    fun _ _ ↦ zero_le_one, intervalIntegrable_const⟩
  intro s hs
  have hx := (hasDerivAt_const s (1 : ℝ)).prodMk ((hasDerivAt_id' s).sub_const 1)
  convert! hx.hasDerivWithinAt using 1
  rw [closedLoop, dynamics]
  dsimp only [stationary]
  rw [cancel_drift zero_le_one]

theorem last_three : LastPrefix physical 3 3 :=
  ⟨⟨right_mem_Icc.mpr (by norm_num), physical_of_nonneg (by norm_num)⟩, fun _ ht ↦ ht.1.2⟩

/-- The actual row vanishes at 1/4 and at 1, with opposite implications
for the first continuous hit and the first hit on the unit grid. -/
theorem held_value (t : ℝ) :
    value S A D (path t) 4 (0, 0) = (1 - t) ^ 2 * (1 - 4 * t) := by
  rw [exact_value]
  simp [path]
  ring

theorem first_row_zero :
    FirstActive (fun t ↦ value S A D (path t) 4 (0, 0) = 0) (1 / 4) := by
  refine ⟨⟨by norm_num, by norm_num [held_value]⟩, ?_⟩
  rintro t ⟨_, ht⟩
  rw [held_value, mul_eq_zero] at ht
  rcases ht with h | h
  · linarith [sq_eq_zero_iff.mp h]
  · linarith

theorem held_row_negative {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) 1) :
    value S A D (path t) 4 (0, 0) < 0 := by
  rw [held_value]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr ht.2)) (by linarith [ht.1])

theorem stationary_inputs {c : ℝ} (hc : 0 ≤ c) (t r : ℝ) (hr : 0 ≤ r) :
    (holdInput c, 0) ∈ PACBF.inputs S A D (value S A D) t (stationary c t) r := by
  refine ⟨(decisions_iff _ _ _).mpr (holdInput_mem hc), ?_⟩
  rw [exact_value]
  dsimp only [stationary]
  rw [cancel_drift hc, zero_add]
  exact mul_nonneg hr hc

/-- There is a feasible continuation even at the very state where the
optimizer chooses the failing input. Its physical command is (0,−1). -/
theorem boundary_continuation :
    stationary 0 1 = path 1 ∧ holdInput 0 = vec 0 (-1) ∧
    IsSolutionFrom ((joint S A).closedLoop (fun _ ↦ (holdInput 0, 0))) (stationary 0) 1 ∧
    ∀ t ≥ 1, D.b (stationary 0 t).1 = 0 ∧
      (holdInput 0, 0) ∈ PACBF.inputs S A D (value S A D) t (stationary 0 t) 4 :=
  ⟨by norm_num [stationary, path], by norm_num [holdInput],
    (stationary_solution (c := 0) le_rfl).fromTime zero_le_one,
    fun t _ ↦ ⟨rfl, stationary_inputs le_rfl t 4 (by norm_num)⟩⟩

end

end Examples.PACBFSampled
