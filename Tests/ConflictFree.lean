module

import ILeanSafeAutonomyCBF.Constraints.ConflictFree
import ILeanSafeAutonomyCBF.Constraints.SymmetricBox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # State quantifiers, box relaxation, and signed projections -/

open Set SafeAutonomyCBF

namespace ConflictFreeTests

noncomputable section

def faces (x : ℝ) (i : Bool) : Set ℝ := if i then Ici x else Iic x

/-- Both faces require u = x. No one constant input works for every state. -/
theorem common_at_each_state :
    IsConflictFreeOn (Icc 0 1) (fun _ ↦ Icc 0 1) faces ∧
      ¬ ∃ u, ∀ x ∈ Icc (0 : ℝ) 1, ∀ i, u ∈ faces x i := by
  refine ⟨isConflictFreeOn_iff.mpr fun x hx ↦ ⟨x, hx, ?_⟩, ?_⟩
  · intro i
    cases i <;> simp [faces]
  · rintro ⟨u, hu⟩
    have hl : 1 ≤ u := hu 1 (right_mem_Icc.mpr zero_le_one) true
    have hh : u ≤ 0 := hu 0 (left_mem_Icc.mpr zero_le_one) false
    exact one_pos.not_ge (hl.trans hh)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def row : AffineConstraint Plane := ⟨EuclideanSpace.proj 0 + EuclideanSpace.proj 1, 0⟩

def square : Set Plane := (InputBox.euclidean 0 1).inputs

/-- The slab admits extra controls. Lemma 4.1 transfers existence, not
the actual witness (-1, 1). At the lower corner the row is tight. -/
theorem slab_witness :
    let z : Plane := !₂[-1, 1]
    z ∈ row.boxSlab 0 1 ∩ row.inputs ∧ z ∉ square ∧ (square ∩ row.inputs).Nonempty := by
  intro z
  have hs (i : Fin 2) : 0 ≤ row.linear (EuclideanSpace.basisFun _ ℝ i) := by
    fin_cases i <;> norm_num [row, PiLp.single_apply]
  have hz : z ∈ row.boxSlab 0 1 ∩ row.inputs := by
    rw [row.boxSlab_of_nonneg hs]
    norm_num [row, z, AffineConstraint.inputs]
  refine ⟨hz, ?_, (row.boxSlab_feasible_iff zero_le_one).mp ⟨z, hz⟩⟩
  intro h
  have h₀ : (0 : ℝ) ≤ -1 := (h 0).1
  exact (neg_lt_zero.mpr one_pos).not_ge h₀

/-- In the mixed-sign case the best corner combines opposite endpoints.
Even the slab cannot realize x − y ≤ −2 on this unit square. -/
theorem mixed_sign :
    let r : AffineConstraint Plane := ⟨EuclideanSpace.proj 0 - EuclideanSpace.proj 1, -2⟩
    ¬ (r.boxSlab 0 1 ∩ r.inputs).Nonempty := by
  intro r
  rw [r.boxSlab_feasible_iff zero_le_one, r.feasible_euclidean_iff]
  norm_num [r, AffineConstraint.slack, AffineConstraint.minCorner, PiLp.single_apply]

/-- Inner symmetric limits need not preserve all feasible choices. -/
theorem shrink :
    let l : Fin 2 → ℝ := fun _ ↦ -1
    let h : Fin 2 → ℝ := fun _ ↦ 2
    let r := fun i ↦ InputBox.symmetricRadius (l i) (h i)
    (InputBox.euclidean (-r) r).inputs ⊂ (InputBox.euclidean l h).inputs := by
  intro l h r
  refine ⟨InputBox.euclidean_symmetric_subset (fun _ ↦ neg_one_lt_zero.le)
    (fun _ ↦ zero_le_two), ?_⟩
  intro hsub
  have hout : (!₂[2, 2] : Plane) ∈ (InputBox.euclidean l h).inputs := by
    intro i
    fin_cases i <;> norm_num [InputBox.euclidean, l, h]
  have hbad : 2 ≤ r 0 := (hsub hout 0).2
  norm_num [r, l, h, InputBox.symmetricRadius] at hbad

/-- Apply (4.21) before recovering (4.18), including the zero coefficient. -/
theorem projection {a u l h : ℝ} (hl : l ≤ 0) (hh : 0 ≤ h) (ha : a ≤ 0)
    (hu : |u| ≤ InputBox.symmetricRadius l h) : -a * u ∈ Icc (-a * l) (-a * h) := by
  apply InputBox.symmetric_projection_subset hl hh ha
  have hmul := InputBox.neg_mul_mem_symmetric a (u := u) (abs_le.mp hu)
  rwa [abs_of_nonpos ha, neg_mul, neg_neg, ← neg_mul] at hmul

end

end ConflictFreeTests
