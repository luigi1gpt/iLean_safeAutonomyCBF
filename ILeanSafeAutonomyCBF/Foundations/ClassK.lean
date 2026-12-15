module

public import Mathlib.Topology.MetricSpace.Lipschitz

set_option linter.style.header false

/-! # Class K and extended class K functions (Definition 2.1) -/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

/-- Class K on `D` depends only on `D ∪ {0}`. We require `α 0 = 0` even when `0 ∉ D`. -/
structure ClassKOn (α : ℝ → ℝ) (D : Set ℝ) : Prop where
  lipschitz : ∃ L, LipschitzOnWith L α D
  increasing : StrictMonoOn α D
  zero : α 0 = 0

/-- Definition 2.1, class K on [0,a). The nonnegative range follows from monotonicity. -/
def IsClassK (α : ℝ → ℝ) (a : ℝ) : Prop :=
  0 < a ∧ ClassKOn α (Ico 0 a)

/-- Definition 2.1, second sentence: strict increase and zero normalization on [-b,a).
The Lipschitz hypothesis for restricting this to an ordinary class K is separate. -/
def IsExtendedClassK (α : ℝ → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ StrictMonoOn α (Ico (-b) a) ∧ α 0 = 0

theorem IsExtendedClassK.restrict {α : ℝ → ℝ} {a b : ℝ} (h : IsExtendedClassK α a b)
    {L : NNReal} (hlip : LipschitzOnWith L α (Ico (-b) a)) : IsClassK α a := by
  have hsub : Ico 0 a ⊆ Ico (-b) a := Ico_subset_Ico (neg_nonpos.mpr h.2.1.le) le_rfl
  exact ⟨h.1, ⟨L, hlip.mono hsub⟩, h.2.2.1.mono hsub, h.2.2.2⟩

theorem IsClassK.mapsTo {α : ℝ → ℝ} {a : ℝ} (h : IsClassK α a) :
    MapsTo α (Ico 0 a) (Ici 0) := by
  intro r hr
  exact h.2.zero ▸ h.2.increasing.monotoneOn (left_mem_Ico.mpr h.1) hr hr.1

end SafeAutonomyCBF
