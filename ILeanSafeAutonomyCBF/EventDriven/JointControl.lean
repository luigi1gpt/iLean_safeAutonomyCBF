module

public import ILeanSafeAutonomyCBF.EventDriven.PairDomain
public import ILeanSafeAutonomyCBF.EventDriven.RobustRow
public import ILeanSafeAutonomyCBF.Constraints.JointFeasibility

set_option linter.style.header false

/-!
# Common robust inputs for the pair domains in §7.2.3

All rows use a single decision vector, with separate linear auxiliary
variables per neighbor. For one bounded scalar actuator, feasibility can
be checked using only endpoints and comparisons between lower and upper cuts.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

variable {I κ : Type*}

section VectorInput

variable [Fintype κ] {j : I → ℝ} {R : I → Envelope κ} {D : Set (κ → ℝ)}

/-- The hard robust input set for one pair, allowing either joint or
separate lower bounds on its control-independent term. -/
def pairInputs (j : ℝ) (R : Envelope κ) : Set (κ → ℝ) :=
  {u | 0 ≤ Robust.robustRow j R.lo R.hi u}

/-- Only the auxiliary vector may depend on the neighbor. No coefficient
sign is prescribed and zero coefficients are allowed. -/
theorem joint_rows_lift_iff (ho : ∀ i k, (R i).lo k ≤ (R i).hi k) :
    IsJointlyFeasible D (fun i ↦ pairInputs (j i) (R i)) ↔
      ∃ u ∈ D, ∃ r : I → κ → ℝ, ∀ i, Robust.lift (j i) (R i).lo (R i).hi u (r i) := by
  rw [isJointlyFeasible_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    choose r hr using fun i ↦ (Robust.robustRow_nonneg_iff (ho i)).mp (h i)
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩ i
    exact (Robust.robustRow_nonneg_iff (ho i)).mpr ⟨r i, hr i⟩

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {A : AgentBox E ι} {B : I → AgentBox E ι} {b : I → E × E → ℝ}
  {M : I → ControlAffineSystem (E × E) U} {α : I → ℝ → ℝ} {dir : κ → U}
  {p : (E × E × E) × (I → E × E × E)} {u : κ → ℝ}

/-- At every joint search point the same physical command certifies all
pair inequalities. The claim is pointwise and needs no sign event. -/
theorem Bound.joint_value
    (h : ∀ i, Bound (pairCell A (B i) (b i)) (M i) (α i) dir (R i) (j i))
    (hp : p ∈ jointPoints A B b)
    (hu : u ∈ jointInputs D (fun i ↦ pairInputs (j i) (R i))) (i : I) :
    0 ≤ modelCBFValue (M i) (b i) (α i)
      (p.1.1, (p.2 i).1) (p.1.2.1, (p.2 i).2.1) (p.1.2.2, (p.2 i).2.2)
      (command dir u) :=
  le_trans ((mem_jointInputs.mp hu).2 i) ((h i).row_le (packPair_mem_iff.mpr (hp.2 i)) u)

end VectorInput

section ScalarInput

/-- The scalar input is written directly as a real number. -/
def scalarInputs (j : ℝ) (R : Envelope Unit) : Set ℝ :=
  {u | (fun _ ↦ u) ∈ pairInputs j R}

variable {j : I → ℝ} {R : I → Envelope Unit} {a z : ℝ}

/-- The lower actuator limit and the lower cuts from both endpoints of
every interval. Only strictly positive slopes induce a lower cut. -/
def lowerCuts (a : ℝ) (j : I → ℝ) (R : I → Envelope Unit) : Set ℝ :=
  insert a {r | ∃ i c, (c = (R i).lo () ∨ c = (R i).hi ()) ∧ 0 < c ∧ r = -j i / c}

/-- The upper actuator limit and the upper cuts from strictly negative slopes. -/
def upperCuts (z : ℝ) (j : I → ℝ) (R : I → Envelope Unit) : Set ℝ :=
  insert z {r | ∃ i c, (c = (R i).lo () ∨ c = (R i).hi ()) ∧ c < 0 ∧ r = -j i / c}

/-- If a coefficient endpoint is zero, that affine inequality constrains
the constant alone. This test avoids dividing by zero. -/
def ZeroCuts (j : I → ℝ) (R : I → Envelope Unit) : Prop :=
  ∀ i, (R i).lo () = 0 ∨ (R i).hi () = 0 → 0 ≤ j i

private theorem scalar_mem {u t : ℝ} {r : Envelope Unit} (ho : r.lo () ≤ r.hi ()) :
    u ∈ scalarInputs t r ↔ ∀ c, c = r.lo () ∨ c = r.hi () → -t ≤ u * c := by
  change 0 ≤ Robust.robustRow t r.lo r.hi (fun _ ↦ u) ↔ _
  rw [Robust.robustRow, Fintype.sum_unique, Robust.signedTerm_eq_min ho, ← neg_le_iff_add_nonneg',
    le_min_iff, mul_comm (r.lo ()), mul_comm (r.hi ())]
  exact ⟨fun h _ he ↦ he.elim (fun e ↦ e.symm ▸ h.1) (fun e ↦ e.symm ▸ h.2),
    fun h ↦ ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩⟩

/-- Fixed-input characterization including sign-changing coefficients,
zero endpoints, reversed actuator limits and an empty neighbor family. -/
theorem mem_scalar_rows_iff (ho : ∀ i, (R i).lo () ≤ (R i).hi ()) {u : ℝ} :
    u ∈ jointInputs (Icc a z) (fun i ↦ scalarInputs (j i) (R i)) ↔
      ZeroCuts j R ∧ (∀ l ∈ lowerCuts a j R, l ≤ u) ∧ ∀ h ∈ upperCuts z j R, u ≤ h := by
  rw [mem_jointInputs]
  constructor
  · rintro ⟨⟨ha, hz⟩, h⟩
    have hall := fun i ↦ (scalar_mem (ho i)).mp (h i)
    refine ⟨fun i hzero ↦ ?_, ?_, ?_⟩
    · have e := hall i 0 (hzero.imp Eq.symm Eq.symm)
      simpa using e
    · rintro _ (rfl | ⟨i, c, hc, hp, rfl⟩)
      · exact ha
      · exact (div_le_iff₀ hp).mpr (hall i c hc)
    · rintro _ (rfl | ⟨i, c, hc, hn, rfl⟩)
      · exact hz
      · exact (le_div_iff_of_neg hn).mpr (hall i c hc)
  · rintro ⟨hz, hl, hh⟩
    refine ⟨⟨hl _ (Or.inl rfl), hh _ (Or.inl rfl)⟩, fun i ↦ (scalar_mem (ho i)).mpr ?_⟩
    intro c hc
    rcases lt_trichotomy c 0 with hn | rfl | hp
    · exact (le_div_iff_of_neg hn).mp (hh _ (Or.inr ⟨i, c, hc, hn, rfl⟩))
    · simpa using hz i (hc.imp Eq.symm Eq.symm)
    · exact (div_le_iff₀ hp).mp (hl _ (Or.inr ⟨i, c, hc, hp, rfl⟩))

/-- Exact common-input criterion. A witness is the supremum of lower cuts,
which must be bounded by the upper actuator limit. -/
theorem scalar_rows_feasible_iff (ho : ∀ i, (R i).lo () ≤ (R i).hi ()) :
    IsJointlyFeasible (Icc a z) (fun i ↦ scalarInputs (j i) (R i)) ↔
      ZeroCuts j R ∧ ∀ l ∈ lowerCuts a j R, ∀ h ∈ upperCuts z j R, l ≤ h := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hz, hl, hh⟩ := (mem_scalar_rows_iff ho).mp hu
    exact ⟨hz, fun l h₁ h h₂ ↦ (hl l h₁).trans (hh h h₂)⟩
  · rintro ⟨hz, hc⟩
    refine ⟨sSup (lowerCuts a j R), (mem_scalar_rows_iff ho).mpr ⟨hz, ?_, ?_⟩⟩
    · exact fun _ hl ↦ le_csSup ⟨z, fun l h ↦ hc l h z (Or.inl rfl)⟩ hl
    · exact fun h hh ↦ csSup_le ⟨a, Or.inl rfl⟩ (fun l hl ↦ hc l hl h hh)

end ScalarInput

end SafeAutonomyCBF.EventDriven
