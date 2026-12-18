module

import all Tests.Counterexamples.Penalty
import Examples.DoubleIntegrator
import ILeanSafeAutonomyCBF.Feasibility.Positive
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict positive weights for the same double integrator as in §4.1

With acceleration in [0,1], u = 1 supplies a strict zero-weight witness.
The all-state claim still fails on the unbounded high-order region.
Here two different restrictions on the domain suffice.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.DoubleIntegrator Counterexamples.Penalty

namespace PositivePenaltyTests

noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def box : Set Point := Icc (0, 0, -1) (1, 2, 1)

theorem firstLevel (p : ℕ → ℝ) (y : Point) :
    (S 0 1).hocbfPsi b (penaltyGain p (fun _ ↦ id)) 1 y = y.2.2 + p 0 * y.2.1 := by
  rw [b, hocbfPsi_autonomous]
  change integrator.lieF Prod.fst y.2 + p 0 * y.2.1 = _
  rw [lieF_position]

theorem regular : (S 0 1).PenaltyContinuousAtZero b (fun _ ↦ id) 2 box := by
  constructor
  · intro z _ i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · change ContinuousAt (fun w : (ℕ → ℝ) × Point ↦ w.2.2.1) (0, z)
      fun_prop
    · simp only [firstLevel]
      fun_prop
  · intro z _ u _
    have he (p : ℕ → ℝ) (y : Point) :
        (S 0 1).hocbfValue b (penaltyGain p (fun _ ↦ id)) 2 y u =
          u + (p 0 + p 1) * y.2.2 + p 0 * p 1 * y.2.1 :=
      row 0 1 y.1 p y.2.1 y.2.2 u
    simp only [he]
    fun_prop

theorem strict (z : Point) :
    ∃ u ∈ (S 0 1).inputs, 0 < (S 0 1).hocbfValue b (gains 0) 2 z u := by
  refine ⟨1, InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [row]
  norm_num

theorem initial (i : ℕ) (hi : i < 2) :
    0 < (S 0 1).hocbfPsi b (gains 0) i (0, 1, 1) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact one_pos
  · rw [gains, firstLevel]
    norm_num

/-- The two weights can vary independently in a neighborhood of zero. -/
theorem independent :
    ∀ᶠ p in 𝓝 (0 : ℕ → ℝ), (1, 1) ∈ (S 0 1).hocbfRegion b (gains p) 2 0 ∧
      ∀ z ∈ box, z.2 ∈ (S 0 1).hocbfRegion b (gains p) 2 z.1 →
        ((S 0 1).hocbfInputs b (gains p) 2 z).Nonempty := by
  have hz : (0, 1, 1) ∈ box := by norm_num [box, Prod.le_def]
  refine Eventually.and (eventually_mem_penalty_region ?_ initial)
    (eventually_penalty_feasible isCompact_Icc regular (fun z _ _ ↦ strict z))
  intro i hi
  exact (regular.level _ hz i hi).comp (f := fun p ↦ (p, (0, 1, 1)))
    (continuousAt_id.prodMk continuousAt_const)

/-- A prescribed initial point and the moving admissible domain share ε. -/
theorem common {cap : ℝ} (hcap : 0 < cap) :
    ∃ ε ∈ Ioo 0 cap, (1, 1) ∈ (S 0 1).hocbfRegion b (gains (fun _ ↦ ε)) 2 0 ∧
      ∀ z ∈ box, z.2 ∈ (S 0 1).hocbfRegion b (gains (fun _ ↦ ε)) 2 z.1 →
        ((S 0 1).hocbfInputs b (gains (fun _ ↦ ε)) 2 z).Nonempty := by
  exact exists_positive_penalty isCompact_Icc regular (fun z _ _ ↦ strict z)
    (by norm_num [box, Prod.le_def]) initial hcap

/-- On q ≥ 0, v ≥ −1 the loss at u = 1 is at most 2ε. The quantitative
estimate still applies at ε = 1/2, without any time or position ceiling. -/
theorem unbounded {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 2)) :
    ∀ z ∈ (univ ×ˢ Ici 0 ×ˢ Ici (-1) : Set Point),
      ((S 0 1).hocbfInputs b (gains (fun _ ↦ ε)) 2 z).Nonempty := by
  refine penalty_feasible_of_error_bound (δ := 1) (η := 1) (α := fun _ ↦ id)
    (show (0 : ℝ) < 2 by norm_num) ?_ ⟨hε.1, le_min (hε.2.trans (by norm_num)) hε.2⟩
  rintro ⟨t, q, v⟩ ⟨_, hq, hv⟩
  refine ⟨1, InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
  · change 1 ≤ (S 0 1).hocbfValue b (gains 0) 2 (t, q, v) 1
    rw [row]
    norm_num
  · intro r hr
    change (S 0 1).hocbfValue b (gains 0) 2 (t, q, v) 1 -
      (S 0 1).hocbfValue b (gains (fun _ ↦ r)) 2 (t, q, v) 1 ≤ r * 2
    rw [row, row]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    linarith [mul_nonneg (mul_self_nonneg r) (mem_Ici.mp hq),
      mul_le_mul_of_nonneg_left (mem_Ici.mp hv) hr.1.le]

end

end PositivePenaltyTests
