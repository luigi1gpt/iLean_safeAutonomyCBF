module

public import Examples.RobotDisks
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical disks and inflated exclusion disks (Figure 5.6)

The physical radius 6 and required clearance radius 7 are inherited from
§5.1.5. Classify boundaries separately: the unsafe set uses strict inequality.
-/

open Set
namespace Examples.RobotDisks

@[expose] public noncomputable section

def distSq (j : Bool) (z : State) : ℝ :=
  (z.1 - (center j).1) ^ 2 + (z.2.1 - (center j).2) ^ 2

def physical (j : Bool) : Set State := {z | distSq j z ≤ 36}
def excluded (j : Bool) : Set State := {z | distSq j z < 49}

theorem separation :
    12 < Real.sqrt (((center true).1 - (center false).1) ^ 2 +
      ((center true).2 - (center false).2) ^ 2) ∧
    Real.sqrt (((center true).1 - (center false).1) ^ 2 +
      ((center true).2 - (center false).2) ^ 2) < 14 := by
  have he := Real.sq_sqrt (show (0 : ℝ) ≤ 162 by norm_num)
  norm_num [center]
  constructor <;> nlinarith [Real.sqrt_nonneg 162]

theorem disjoint_physical : Disjoint (physical false) (physical true) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  change distSq false z ≤ 36 at hx
  change distSq true z ≤ 36 at hy
  norm_num [distSq, center] at hx hy
  nlinarith [sq_nonneg (2 * z.1 - 53), sq_nonneg (2 * z.2.1 - 47)]

theorem overlap_excluded :
    ∃ z, z ∈ excluded false ∩ excluded true ∧ z ∉ physical false ∪ physical true := by
  refine ⟨(26.5, 23.5, 0, 0), ?_⟩
  norm_num [excluded, distSq, center, physical]

theorem margin_nonneg (j : Bool) (z : State) : 0 ≤ b j z ↔ 49 ≤ distSq j z := by
  have he : b j z = Real.sqrt (distSq j z) - 7 := by
    simp only [b, Unicycle.margin, geo, Unicycle.radius, Unicycle.X, Unicycle.Y, distSq, sq]
  rw [he, sub_nonneg]
  have hd : 0 ≤ distSq j z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Real.le_sqrt (by norm_num) hd]
  norm_num

theorem safety_iff (z : State) :
    Safe z ↔ z ∉ excluded false ∪ excluded true ∧ z.2.2.2 ∈ Icc 0 2 := by
  simp only [Safe, margin_nonneg, excluded, mem_union, mem_ofPred, not_or, not_lt]
  exact and_congr_left' ⟨fun h ↦ ⟨h false, h true⟩, fun h j ↦ by cases j <;> tauto⟩

theorem safe_cruise : ∀ t ∈ Icc (0 : ℝ) 6, Safe (cruise.x t) := by
  intro t ht
  exact safe_axis _ _ (by linarith [ht.2]) (by norm_num)

theorem covered : O.Safe cruise := by
  intro t ht j
  rw [tick, tick, show O.steps = 60 from rfl] at ht
  norm_num at ht
  exact (safe_cruise t ht).1 j

end

end Examples.RobotDisks
