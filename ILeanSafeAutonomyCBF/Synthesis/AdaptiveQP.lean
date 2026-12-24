module

public import ILeanSafeAutonomyCBF.Adaptive.Objective
public import ILeanSafeAutonomyCBF.Adaptive.PACBF
public import ILeanSafeAutonomyCBF.Adaptive.Tracking
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Tauto

set_option linter.style.header false

/-! # Frozen-state adaptive program (6.22)

X collects the physical and auxiliary commands. There is one free slack for
each auxiliary tracking row. Reference scales in the objective impose no caps.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.PACBF

abbrev Choice (X : Type*) (n : ℕ) := X × ℝ × (Fin n → ℝ)

/-- The main inequality is offset w + r * slope ≥ 0. -/
structure Program (X : Type*) (n : ℕ) where
  domain : Set X
  offset : X → ℝ
  slope : ℝ
  soft : X → Fin n → ℝ
  cost : Choice X n → ℝ

namespace Program

variable {X : Type*} {n : ℕ} (P : Program X n)

def Feasible (z : Choice X n) : Prop :=
  z.1 ∈ P.domain ∧ 0 ≤ z.2.1 ∧ 0 ≤ P.offset z.1 + z.2.1 * P.slope ∧
    ∀ i, P.soft z.1 i ≤ z.2.2 i

def IsFeasible : Prop := ∃ z, P.Feasible z

def IsOptimal (z : Choice X n) : Prop :=
  P.Feasible z ∧ ∀ w, P.Feasible w → P.cost z ≤ P.cost w

/-- Executed-row reading of activation. Supply the simultaneous auxiliary
equalities, indexed by the same blocks as the slacks. -/
def Active (aux : X → Fin n → ℝ) (z : Choice X n) : Prop :=
  P.Feasible z ∧ P.offset z.1 + z.2.1 * P.slope = 0 ∧ ∀ i, aux z.1 i = 0

/-- A hard witness, independent of slack penalties and optimizer existence. -/
def HardWitness : Prop := ∃ w ∈ P.domain, 0 ≤ P.offset w ∨ 0 < P.slope

/-- Exact elimination of both free slacks and the nonnegative last gain. -/
theorem isFeasible_iff : P.IsFeasible ↔ P.HardWitness := by
  constructor
  · rintro ⟨⟨w, r, δ⟩, hw, hr, h, _⟩
    refine ⟨w, hw, or_iff_not_imp_left.mpr fun ho ↦ ?_⟩
    by_contra! hs
    exact ho (le_trans h (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr hs)))
  · rintro ⟨w, hw, h | h⟩
    · exact ⟨(w, 0, P.soft w), hw, le_rfl, by simpa using h, fun _ ↦ le_rfl⟩
    · refine ⟨(w, max 0 (-P.offset w / P.slope), P.soft w), hw, le_max_left _ _, ?_,
        fun _ ↦ le_rfl⟩
      rw [add_comm]
      exact neg_le_iff_add_nonneg.mp ((div_le_iff₀ h).mp (le_max_right _ _))

/-- Changing tracking targets or penalties leaves instantaneous feasibility
unchanged when the hard rows are identical. -/
theorem retarget_iff (soft : X → Fin n → ℝ) (cost : Choice X n → ℝ) :
    { P with soft, cost }.IsFeasible ↔ P.IsFeasible := by
  rw [isFeasible_iff, isFeasible_iff]
  rfl

/-- Only a feasible sublevel needs to be compact, even with unbounded slacks. -/
theorem exists_optimal [TopologicalSpace X] {z : Choice X n} (hz : P.Feasible z)
    (hc : IsCompact {w | P.Feasible w ∧ P.cost w ≤ P.cost z})
    (hf : ContinuousOn P.cost {w | P.Feasible w ∧ P.cost w ≤ P.cost z}) :
    ∃ w, P.IsOptimal w := by
  obtain ⟨w, hw, hmin⟩ := hc.exists_isMinOn (show ∃ v, P.Feasible v ∧ P.cost v ≤ P.cost z
    from ⟨z, hz, le_rfl⟩) hf
  refine ⟨w, hw.1, fun v hv ↦ ?_⟩
  rcases le_total (P.cost v) (P.cost z) with h | h
  · exact hmin (show P.Feasible v ∧ P.cost v ≤ P.cost z from ⟨hv, h⟩)
  · exact hw.2.trans h

/-- Remark 6.3. One common decision must tolerate *all* additive errors. -/
theorem robust_iff (ρ : ℝ) (hρ : 0 ≤ ρ) (z : Choice X n) :
    (∀ e ∈ Icc (-ρ) ρ, { P with offset := fun w ↦ P.offset w + e }.Feasible z) ↔
    { P with offset := fun w ↦ P.offset w - ρ }.Feasible z := by
  constructor
  · intro h
    simpa only [sub_eq_add_neg] using h (-ρ) (left_mem_Icc.mpr (neg_le_self hρ))
  · rintro ⟨hw, hr, hm, hs⟩ e he
    refine ⟨hw, hr, hm.trans ?_, hs⟩
    simp only [sub_eq_add_neg]
    exact add_le_add_left (add_le_add_right he.1 _) _

end Program

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V) (D : Data E Z)
  (t : ℝ) (y : E × Z) (box : Set U) (soft : V → Fin (D.m - 1) → ℝ)
  (cost : Choice (U × V) (D.m - 1) → ℝ)

/-- Intersect the fixed input set with the physical box at the current time. -/
def atPoint : Program (U × V) (D.m - 1) where
  domain := {w ∈ decisions S A D t y.2 | w.1 ∈ box}
  offset := value S A D y 0
  slope := D.α (D.m - 1) (psi S A D (D.m - 1) y)
  soft := fun w ↦ soft w.2
  cost := cost

theorem atPoint_feasible_iff (z : Choice (U × V) (D.m - 1)) :
    (atPoint S A D t y box soft cost).Feasible z ↔
    z.1 ∈ inputs S A D (value S A D) t y z.2.1 ∧ z.1.1 ∈ box ∧ 0 ≤ z.2.1 ∧
      ∀ i, soft z.1.2 i ≤ z.2.2 i := by
  simp only [Program.Feasible, atPoint, inputs, mem_ofPred_eq, value, zero_mul, add_zero]
  tauto

/-- A certificate on the original decision set is usable if the maximizer
is retained by the current box. Compactness is only one way to obtain it. -/
theorem IsPACBFWith.hardWitness {a : ℝ} (h : IsPACBFWith S A D (value S A D) a)
    (ht : a ≤ t) (hy : y ∈ region S A D)
    (hc : IsCompact (decisions S A D t y.2)) (hb : S.inputs ⊆ box) :
    (atPoint S A D t y box soft cost).HardWitness := by
  have hs := h.sup_nonneg t ht y hy 0 le_rfl
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hf : Continuous (value S A D y 0) :=
    (continuous_const.add ((joint S A).lieG _ y).continuous).add continuous_const
  obtain ⟨v, hv, hm⟩ := hc.exists_isMaxOn ⟨w, w.property⟩ hf.continuousOn
  refine ⟨v, ⟨hv, hb hv.1⟩, Or.inl ?_⟩
  exact EReal.coe_nonneg.mp (hs.trans (iSup_le fun u ↦
    EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm u u.property)))

section Design

/-- Freeze (6.22) with m−1 auxiliary controls and tracking errors. -/
structure Design (E Z U ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (D : Data E Z) where
  order : 0 < D.m
  plant : ControlAffineSystem E U
  aux : ControlAffineSystem Z (Fin (D.m - 1) → ℝ)
  bounds : TimedBox U ι
  error : Fin (D.m - 1) → Z → ℝ
  rate : Fin (D.m - 1) → ℝ
  rate_pos : ∀ i, 0 < rate i
  objective : Objective (D.m - 1)

namespace Design

variable {D} {ι : Type*} (B : Design E Z U ι D)

def point (t : ℝ) (y : E × Z) : Program (U × (Fin (D.m - 1) → ℝ)) (D.m - 1) :=
  atPoint B.plant B.aux D t y (B.bounds.atTime t).inputs
    (fun ν i ↦ B.aux.clfValue (trackingCLF (B.error i)) (B.rate i) y.2 ν)
    (fun z ↦ B.objective.normalized z.1.1 z.1.2 z.2.2 z.2.1)

/-- Use the same hard and relaxed rows for the two trajectory objectives. -/
def horizon (x : E × Z) (T : ℝ) (hT : 0 < T) : TimedProblem E Z U ι (D.m - 1) :=
  ⟨B.plant, B.aux, B.bounds, T, hT, x, D.b, fun t y ↦ (B.point t y).Feasible⟩

/-- (6.21)–(6.22) need a feasible decision at every point of an actual
augmented trajectory. This projection makes no optimality assertion. -/
theorem point_of_augmented {x : E × Z} {T t : ℝ} {hT : 0 < T} {y : ℝ → E × Z}
    {w : ℝ → Choice (U × (Fin (D.m - 1) → ℝ)) (D.m - 1)}
    (h : (B.horizon x T hT).AugmentedFeasible y w) (ht : t ∈ Icc 0 T) :
    (B.point t (y t)).Feasible (w t) :=
  h.rows t ht

/-- Quadraticity of the actual frozen objective requires the physical
effort hypothesis. Affine representability of the input sets is separate. -/
theorem quadratic_cost (he : IsQuadraticObjective (fun u : U ↦ B.objective.C ‖u‖)) :
    IsQuadraticObjective (B.point t y).cost :=
  B.objective.quadratic_normalized he

end Design

end Design

end SafeAutonomyCBF.PACBF
