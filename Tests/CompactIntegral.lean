module

import Examples.CompactIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Concrete tests of joint attainment and compatible solution lifts

At (q,p,z) = (0,1,1/2) the maximizing direct input and auxiliary rate
are both nonzero. For the plant feedback (0,c) a global solution exists
from every initial state, including the entire boundary q = 0.
-/

open Set SafeAutonomyCBF Examples.CompactIntegral

namespace CompactIntegralTests

noncomputable section

def sample : State := ((0, 1), 1 / 2)

theorem sample_start : sample ∈ W.jointRegion Prod.fst gains 2 0 :=
  initial (x := fun _ ↦ (0, 1)) (c := 1 / 2) (by norm_num) (show (0 : ℝ) ≤ 0 from le_rfl)

theorem identify {u : Plane} (hu : u ∈ W.domain (0, sample))
    (hm : IsMaxOn (W.system.hocbfValue out gains 2 (0, sample)) (W.domain (0, sample)) u) :
    u = (1, 1 / 2) := by
  have hv : ((1, 1 / 2) : Plane) ∈ W.domain (0, sample) := by
    norm_num [domain, sample]
  have h := isMaxOn_iff.mp hm _ hv
  rw [value, value] at h
  rw [domain] at hu
  have hn := hu.1.2
  have hν := hu.2.2
  dsimp [sample] at h hν
  exact Prod.ext (by linarith) (by linarith)

/-- IHOCBF-008 supplies the witness. Its joint feasibility and the order
comparison force the maximizing pair, which attains the value four. -/
theorem maximum :
    ((1, 1 / 2) : Plane) ∈ W.inputs Prod.fst gains 2 (0, sample) ∧
    IsMaxOn (W.system.hocbfValue out gains 2 (0, sample)) (W.domain (0, sample)) (1, 1 / 2) ∧
    W.system.hocbfValue out gains 2 (0, sample) (1, 1 / 2) = 4 := by
  obtain ⟨u, hm, hu⟩ := attained le_rfl sample_start.1
  have hf := (inputs (0, sample) u).mpr hu
  obtain rfl := identify hf.1 hm
  refine ⟨hf, hm, ?_⟩
  norm_num [value, sample]

/-- The domain of the supremum is still compact and nonempty when only
the main levels are initialized. This state cannot initialize the auxiliary box. -/
theorem outside_auxiliary_box :
    let y : State := ((0, 1), -1)
    y ∈ W.region Prod.fst gains 2 0 ∧ y ∉ W.jointRegion Prod.fst gains 2 0 ∧
    ∃ u ∈ W.inputs Prod.fst gains 2 (0, y),
      IsMaxOn (W.system.hocbfValue out gains 2 (0, y)) (W.domain (0, y)) u := by
  intro y
  have hy : y ∈ W.region Prod.fst gains 2 0 := by
    intro i hi
    change 0 ≤ W.system.hocbfPsi out gains i (0, y)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact le_rfl
    · norm_num [first, y]
  obtain ⟨u, hm, hu⟩ := attained le_rfl hy
  refine ⟨hy, ?_, u, (inputs _ _).mpr hu, hm⟩
  intro hj
  have hb := AuxiliaryBounds.region_subset_box (fun _ ↦ Nat.one_pos) hj.2
  change (-1 : ℝ) ∈ (Examples.IntegralBounds.bounds 0 1).box at hb
  norm_num [Examples.IntegralBounds.box] at hb

def path (a c : ℝ) (x₀ : Plane) (t : ℝ) : Plane :=
  (x₀.2 ^ 2 + c + (x₀.1 - (x₀.2 ^ 2 + c)) * Real.exp (a - t), x₀.2)

theorem start (a c : ℝ) (x₀ : Plane) : path a c x₀ a = x₀ := by
  simp [path]

theorem solution (a c : ℝ) (x₀ : Plane) :
    IsSolutionFrom (plant.closedLoop (control c)) (path a c x₀) a := by
  intro t _
  have he := ((hasDerivAt_id' t).const_sub a).exp
  have hq := (he.const_mul (x₀.1 - (x₀.2 ^ 2 + c))).const_add (x₀.2 ^ 2 + c)
  convert (hq.prodMk (hasDerivAt_const t x₀.2)).hasDerivWithinAt using 1
  · rfl
  · ext <;> simp [ControlAffineSystem.closedLoop, plant, Examples.CompactIntegral.control, path]
    ring

/-- Apply both conclusions of IHOCBF-014 to an actual solution for
every safe initial state and every c in the closed actuator interval. -/
theorem exists_safe (a : ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (x₀ : Plane) (h₀ : x₀ ∈ safeSet Prod.fst) :
    ∃ x, IsSolutionFrom (plant.closedLoop (control c)) x a ∧ x a = x₀ ∧
      ∀ t ≥ a, x t ∈ safeSet Prod.fst ∧ control c (t, x t) ∈ plant.inputs := by
  obtain ⟨hs, hu⟩ := invariant a hc
  have hx := solution a c x₀
  have ha : path a c x₀ a ∈ safeSet Prod.fst := (start a c x₀).symm ▸ h₀
  exact ⟨_, hx, start a c x₀, fun t ht ↦ ⟨hs _ hx ha t ht, hu _ hx ha t ht⟩⟩

end

end CompactIntegralTests
