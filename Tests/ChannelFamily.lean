module

import ILeanSafeAutonomyCBF.Dynamics.ChannelDegree
import all Tests.ChannelDegree

/-! # Empty and inhabited index types in Definition 3.4

Channel certificates quantify over the chosen labels. A minimum or maximum
also requires a witness. The two coordinate axes below provide both witnesses.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem ChannelDegreeTests

namespace ChannelFamilyTests

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem empty_family [IsEmpty ι] (S : ControlAffineSystem E U) (b : E → ℝ)
    (D : Set E) (dirs : ι → U) (orders : ι → ℕ) :
    S.HasRelativeDegreeSetOn b D dirs orders :=
  HasRelativeDegreeSetOn.of_isEmpty

/-- RD-021 still gives equality of empty functions, even on the empty region. -/
theorem empty_unique [IsEmpty ι] (r s : ι → ℕ) : r = s :=
  (empty_family plant Prod.fst ∅ (fun _ ↦ (0, 0)) r).unique
    (empty_family plant Prod.fst ∅ (fun _ ↦ (0, 0)) s)

theorem empty_orders [IsEmpty ι] (r : ι → ℕ) :
    range r = ∅ ∧ (¬ ∃ m, IsLeast (range r) m) ∧ (¬ ∃ m, IsGreatest (range r) m) := by
  refine ⟨range_eq_empty r, ?_, ?_⟩
  · rintro ⟨_, ⟨j, _⟩, _⟩
    exact isEmptyElim j
  · rintro ⟨_, ⟨j, _⟩, _⟩
    exact isEmptyElim j

theorem empty_not_spanning [IsEmpty ι] [Nontrivial U] (dirs : ι → U) :
    Submodule.span ℝ (range dirs) ≠ ⊤ := by
  rw [range_eq_empty, Submodule.span_empty]
  exact bot_ne_top

/-- For a trivial input space the empty family spans. Both sides of RD-022
are false for every proposed order. -/
theorem empty_trivial [IsEmpty ι] [Subsingleton U] (S : ControlAffineSystem E U)
    (b : E → ℝ) (D : Set E) (dirs : ι → U) :
    Submodule.span ℝ (range dirs) = ⊤ ∧ ¬ ∃ m, S.HasRelativeDegreeOn b D m := by
  have hs : Submodule.span ℝ (range dirs) = ⊤ := by
    apply top_unique
    intro u _
    rw [Subsingleton.elim u 0]
    exact Submodule.zero_mem _
  refine ⟨hs, ?_⟩
  rintro ⟨m, hm⟩
  let r : ι → ℕ := isEmptyElim
  have h := empty_family S b D dirs r
  exact (empty_orders r).2.1 ⟨m, (h.hasRelativeDegreeOn_iff_isLeast hs).mp hm⟩

theorem family_facts [Nonempty ι] {S : ControlAffineSystem E U} {b : E → ℝ}
    {D : Set E} {dirs : ι → U} {r : ι → ℕ} (h : S.HasRelativeDegreeSetOn b D dirs r) :
    D.Nonempty ∧ ∀ j, 0 < r j :=
  ⟨h.region_nonempty, fun j ↦ h.order_pos (mem_range_self j)⟩

theorem empty_region_iff (S : ControlAffineSystem E U) (b : E → ℝ)
    (dirs : ι → U) (r : ι → ℕ) :
    S.HasRelativeDegreeSetOn b ∅ dirs r ↔ IsEmpty ι := by
  constructor
  · intro h
    refine ⟨fun j ↦ ?_⟩
    have : Nonempty ι := ⟨j⟩
    exact not_nonempty_empty h.region_nonempty
  · intro h
    exact empty_family S b ∅ dirs r

theorem pair_unique {r : Fin 2 → ℕ} (h : plant.HasRelativeDegreeSetOn Prod.fst univ axis r) :
    r = order :=
  h.unique pair_order

theorem axes_span : Submodule.span ℝ (range axis) = ⊤ := by
  apply top_unique
  intro u _
  have h₁ := Submodule.subset_span (R := ℝ) (mem_range_self (f := axis) 0)
  have h₂ := Submodule.subset_span (R := ℝ) (mem_range_self (f := axis) 1)
  have he : u = u.1 • axis 0 + u.2 • axis 1 := by ext <;> simp [axis]
  exact he.symm ▸ (Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂))

theorem pair_extrema :
    IsLeast (range order) 1 ∧ IsGreatest (range order) 2 ∧
      plant.HasRelativeDegreeOn Prod.fst univ 1 := by
  obtain ⟨l, r, _, hl, hr⟩ := pair_order.extrema axes_span
  have he : order l = 1 :=
    le_antisymm (hl.2 (mem_range_self (f := order) 0)) (pair_order.order_pos hl.1)
  have hf : order r = 2 := by
    refine le_antisymm ?_ (hr.2 (mem_range_self (f := order) 1))
    unfold order
    split <;> decide
  rw [he] at hl
  rw [hf] at hr
  exact ⟨hl, hr, (pair_order.hasRelativeDegreeOn_iff_isLeast axes_span).mpr hl⟩

theorem pair_depth (j : Fin 2) :
    order j + (2 - order j) = 2 ∧ 2 - order j < 2 ∧ (0 < 2 - order j ↔ order j < 2) :=
  pair_order.auxiliary_depth pair_extrema.2.1 j

/-- The second axis alone has a minimum of two, above the full row order. -/
theorem second_only :
    Submodule.span ℝ (range (fun _ : Unit ↦ ((0, 1) : Pair))) ≠ ⊤ := by
  intro hs
  apply restricted_inputs.2
  apply (restricted_inputs.1.hasRelativeDegreeOn_iff_isLeast hs).mpr
  refine ⟨⟨(), rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact le_rfl

end ChannelFamilyTests
