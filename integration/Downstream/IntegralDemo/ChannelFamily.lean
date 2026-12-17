module

public import IntegralDemo.Model

/-! # Empty and singleton families for the downstream integrator

For x' = u and b(x) = x the direction 1 has order one. The order-two
certificate for x' = z, z' = ν lives on a fixed extension. It does not
produce a maximal-order direct label in an all-integrated family.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.ChannelFamily

@[expose] public noncomputable section

/-- No individual channel needs to be certified, even on the empty region. -/
theorem empty_family (dirs : Empty → ℝ) (orders : Empty → ℕ) :
    plant.HasRelativeDegreeSetOn id ∅ dirs orders :=
  HasRelativeDegreeSetOn.of_isEmpty

theorem empty_orders (orders : Empty → ℕ) :
    range orders = ∅ ∧ ∀ m, ¬ IsLeast (range orders) m ∧ ¬ IsGreatest (range orders) m := by
  have absent (m : ℕ) : m ∉ range orders := by
    rintro ⟨j, _⟩
    exact j.elim
  exact ⟨eq_empty_iff_forall_notMem.mpr absent, fun m ↦
    ⟨fun h ↦ absent m h.1, fun h ↦ absent m h.1⟩⟩

def axis (_ : Unit) : ℝ := 1
def order (_ : Unit) : ℕ := 1

/-- The derivative of the output in the sole control direction is 1 everywhere. -/
theorem unit_family : plant.HasRelativeDegreeSetOn id univ axis order := by
  intro j
  change plant.HasChannelDegreeOn id univ 1 1
  refine ⟨univ_nonempty, Nat.one_pos, ?_, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_id
  · intro i hi
    omega
  · intro z _
    change fderiv ℝ (id : ℝ → ℝ) z 1 ≠ 0
    rw [(hasFDerivAt_id (𝕜 := ℝ) z).fderiv]
    exact one_ne_zero

theorem unit_region :
    (univ : Set ℝ).Nonempty ∧ ¬ plant.HasRelativeDegreeSetOn id ∅ axis order :=
  ⟨unit_family.region_nonempty, fun h ↦ not_nonempty_empty h.region_nonempty⟩

theorem unit_positive {m : ℕ} (hm : m ∈ range order) : 0 < m :=
  unit_family.order_pos hm

theorem axis_span : Submodule.span ℝ (range axis) = ⊤ := by
  apply top_unique
  intro u _
  have h := Submodule.subset_span (R := ℝ) (mem_range_self (f := axis) ())
  simpa only [axis, smul_eq_mul, mul_one] using Submodule.smul_mem _ u h

theorem unit_extrema : IsLeast (range order) 1 ∧ IsGreatest (range order) 1 := by
  obtain ⟨_, _, _, hmin, hmax⟩ := unit_family.extrema axis_span
  exact ⟨hmin, hmax⟩

theorem full_row : plant.HasRelativeDegreeOn id univ 1 :=
  (unit_family.hasRelativeDegreeOn_iff_isLeast axis_span).mpr unit_extrema.1

/-- An integrated label exists but the required direct label cannot exist. -/
theorem no_direct (dirs : Empty ⊕ Unit → ℝ) (a : ℝ) :
    ¬ plant.IsIHOCBF ℝ ℝ ℝ id univ dirs 2 a := by
  intro h
  obtain ⟨j, _⟩ := h.exists_direct_channel
  exact j.elim

theorem extension_only (dirs : Empty ⊕ Unit → ℝ) (a : ℝ) :
    W.IsIHOCBFWith id gains 2 a ∧
      ¬ plant.IsIHOCBF ℝ ℝ ℝ id univ dirs 2 a ∧
      ¬ plant.IsChannelPreservingIHOCBF ℝ ℝ ℝ id univ dirs 2 a :=
  ⟨certificate a, no_direct dirs a, fun h ↦ no_direct dirs a h.toIsIHOCBF⟩

end

end IntegralDemo.ChannelFamily
