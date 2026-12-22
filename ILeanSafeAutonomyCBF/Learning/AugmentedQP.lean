module

public import ILeanSafeAutonomyCBF.Learning.CertifiedRegion

set_option linter.style.header false

/-!
# Adding the learned rows to the physical rows (5.22)

The two orders are parameters of their respective outputs. The literal
common-order case is obtained by choosing equal orders. The model acts on
the physical state through the feature map of each obstacle instance.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Learning

variable {P E U J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Affine upper-bound form of the printed autonomous expansion in (5.21). -/
def StateClassifier.row (C : StateClassifier E J) (S : ControlAffineSystem E U)
    (j : J) (x : E) : AffineConstraint U :=
  ⟨-S.lieG (S.iteratedLieF (C.H j) (C.order j - 1)) x,
    S.autonomousValue (C.H j) (C.gain j) (C.order j) x 0⟩

/-- The learned row and the physical input set give exactly (5.21). -/
theorem StateClassifier.mem_inputs_iff {C : StateClassifier E J}
    {S : ControlAffineSystem E U} {j : J} {x : E} {u : U} :
    u ∈ C.inputs S j x ↔ u ∈ S.inputs ∧ u ∈ (C.row S j x).inputs := by
  apply and_congr_right'
  change 0 ≤ S.autonomousValue (C.H j) (C.gain j) (C.order j) x u ↔
    -S.lieG (S.iteratedLieF (C.H j) (C.order j - 1)) x u ≤
      S.autonomousValue (C.H j) (C.gain j) (C.order j) x 0
  rw [neg_le_iff_add_nonneg]
  simp only [ControlAffineSystem.autonomousValue, map_zero, add_zero]
  constructor <;> intro h <;> linarith

namespace Online

variable (O : Online P E U J)

/-- Share scores and gains by type, retaining an individual feature map per
instance. The derivative acts on the composite function. -/
def byFamily {Z : Type*} (feature : J → E → Z) (score : O.Family → Z → ℝ)
    (order : O.Family → ℕ) (gain : O.Family → ℕ → ℝ → ℝ) : StateClassifier E J where
  H j := score (O.kind j) ∘ feature j
  order := order ∘ O.kind
  gain := gain ∘ O.kind

/-- Equation (5.22). Both families are hard. Only the original CLF has slack. -/
def augmented (θ : P) (C : StateClassifier E J) (y : ℝ × E) : PointProblem U :=
  BarrierQP.problem O.S.inputs
    (Sum.elim (fun j ↦ O.S.hocbfRow (O.b j) (O.gain θ j) (O.order (O.kind j)) y)
      (fun j ↦ C.row O.S j y.2))
    (O.S.relaxedCLFRow O.V O.rate y.2 0) (fun u ↦ O.C ‖u‖) O.weight O.weight_nonneg

variable {O} {θ : P} {C : StateClassifier E J} {y : ℝ × E} {z w : U × ℝ}

/-- Each physical instance contributes two hard rows to the finite QP. -/
theorem augmented_isQP_box {ι : Type*} [FiniteDimensional ℝ U] [Finite J] [Finite ι]
    (box : InputBox U ι) (hd : O.S.inputs = box.inputs)
    (hc : IsQuadraticObjective (fun u : U ↦ O.C ‖u‖)) :
    (O.augmented θ C y).IsQuadraticProgram ((ι × Bool) ⊕ Option (J ⊕ J)) :=
  BarrierQP.isQP_box box hd hc

/-- A decision passes (5.22) exactly when it passes (5.3) and all learned rows. -/
theorem augmented_feasible_iff :
    (O.augmented θ C y).Feasible z ↔
      (O.problem θ y).Feasible z ∧ z.1 ∈ C.jointInputs O.S y.2 := by
  rw [augmented, BarrierQP.feasible_iff, problem, BarrierQP.feasible_iff]
  constructor
  · rintro ⟨hu, hr, hδ⟩
    exact ⟨⟨hu, fun j ↦ hr (.inl j), hδ⟩, hu,
      fun j ↦ StateClassifier.mem_inputs_iff.mpr ⟨hu, hr (.inr j)⟩⟩
  · rintro ⟨⟨hu, hr, hδ⟩, _, he⟩
    refine ⟨hu, ?_, hδ⟩
    rintro (j | j)
    · exact hr j
    · exact (StateClassifier.mem_inputs_iff.mp (he j)).2

/-- For autonomous physical outputs with regular Lie expansions, both families
have exactly the form printed in (5.22). In particular the two orders can agree. -/
theorem augmented_feasible_iff_autonomous {b : J → E → ℝ}
    (hb : ∀ j, O.b j = b j ∘ Prod.snd)
    (hr : (StateClassifier.mk b (O.order ∘ O.kind) (O.gain θ)).Regular O.S)
    (ht : 0 ≤ y.1) :
    (O.augmented θ C y).Feasible z ↔
      z.1 ∈ O.S.inputs ∧
      (∀ j, 0 ≤ O.S.autonomousValue (b j) (O.gain θ j) (O.order (O.kind j)) y.2 z.1) ∧
      (∀ j, 0 ≤ O.S.autonomousValue (C.H j) (C.gain j) (C.order j) y.2 z.1) ∧
      O.S.clfValue O.V O.rate y.2 z.1 ≤ z.2 := by
  let B := StateClassifier.mk b (O.order ∘ O.kind) (O.gain θ)
  have eq (j : J) : z.1 ∈ B.inputs O.S j y.2 ↔
      z.1 ∈ O.S.inputs ∧ 0 ≤ O.value θ j y z.1 := by
    rw [hr.inputs_eq_hocbfInputs j ht, value, hb]
    rfl
  rw [augmented_feasible_iff, feasible_iff]
  constructor
  · rintro ⟨⟨hu, hv, hs⟩, _, hc⟩
    exact ⟨hu, fun j ↦ ((eq j).mpr ⟨hu, hv j⟩).2, fun j ↦ (hc j).2, hs⟩
  · rintro ⟨hu, hv, hc, hs⟩
    exact ⟨⟨hu, fun j ↦ ((eq j).mp ⟨hu, hv j⟩).2, hs⟩, hu, fun j ↦ ⟨hu, hc j⟩⟩

/-- Eliminating the slack leaves one common witness for *both* row families. -/
theorem augmented_isFeasible_iff :
    (O.augmented θ C y).IsFeasible ↔
      ∃ u ∈ C.jointInputs O.S y.2, ∀ j, 0 ≤ O.value θ j y u := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hf, hu⟩ := augmented_feasible_iff.mp hz
    exact ⟨z.1, hu, (feasible_iff.mp hf).2.1⟩
  · rintro ⟨u, hu, hr⟩
    exact ⟨(u, O.S.clfValue O.V O.rate y.2 u),
      augmented_feasible_iff.mpr ⟨feasible_iff.mpr ⟨hu.1, hr, le_rfl⟩, hu⟩⟩

/-- A compact actuator set and continuous effort suffice for attainment. -/
theorem augmented_hasOptimum_iff (hd : IsCompact O.S.inputs) (hc : Continuous O.C) :
    (O.augmented θ C y).HasOptimum ↔
      ∃ u ∈ C.jointInputs O.S y.2, ∀ j, 0 ≤ O.value θ j y u := by
  rw [← augmented_isFeasible_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.1⟩, fun hf ↦
    BarrierQP.hasOptimum hd hf (hc.comp continuous_norm)⟩

/-- At a fixed sample adding learned rows only restricts the feasible set. -/
theorem augmented_subset :
    (O.augmented θ C y).feasibleSet ⊆ (O.problem θ y).feasibleSet :=
  fun _ h ↦ (augmented_feasible_iff.mp h).1

/-- The cost is unchanged at a fixed decision. -/
theorem augmented_cost :
    (O.augmented θ C y).cost z = (O.problem θ y).cost z := rfl

/-- Comparing attained optimal values at the same time, state and parameters. -/
theorem cost_le_augmented (hz : (O.problem θ y).IsOptimal z)
    (hw : (O.augmented θ C y).IsOptimal w) :
    (O.problem θ y).cost z ≤ (O.augmented θ C y).cost w :=
  hz.2 w (augmented_subset hw.1)

/-- An old optimizer survives precisely when its input passes the learned rows. -/
theorem optimal_augmented_iff (hz : (O.problem θ y).IsOptimal z) :
    (O.augmented θ C y).IsOptimal z ↔ z.1 ∈ C.jointInputs O.S y.2 :=
  ⟨fun h ↦ (augmented_feasible_iff.mp h.1).2,
    fun h ↦ ⟨augmented_feasible_iff.mpr ⟨hz.1, h⟩, fun w hw ↦ hz.2 w (augmented_subset hw)⟩⟩

/-- Equality of minima allows any surviving optimizer, including in a tie. -/
theorem cost_eq_augmented_iff (hz : (O.problem θ y).IsOptimal z)
    (hw : (O.augmented θ C y).IsOptimal w) :
    (O.problem θ y).cost z = (O.augmented θ C y).cost w ↔
      ∃ v, (O.problem θ y).IsOptimal v ∧ v.1 ∈ C.jointInputs O.S y.2 := by
  constructor
  · intro he
    obtain ⟨hf, hu⟩ := augmented_feasible_iff.mp hw.1
    exact ⟨w, ⟨hf, fun v hv ↦ he.ge.trans (hz.2 v hv)⟩, hu⟩
  · rintro ⟨v, hv, hu⟩
    exact (cost_le_augmented hz hw).antisymm
      ((hw.2 v ((optimal_augmented_iff hv).mpr hu).1).trans (hv.2 z hz.1))

/-- A one-hold induction step. Check the learned rows along the actual hold.
At the next tick the core must imply a common witness for both families.
The next control need not equal the one used during the hold. -/
theorem augmented_next {a d : ℝ} {x : ℝ → E} {u : U} (hr : C.Regular O.S)
    (ha : 0 ≤ a) (had : a ≤ d) (h0 : x a ∈ C.core O.S)
    (hx : IsSolutionOn (O.S.closedLoop fun _ ↦ u) x (Icc a d))
    (hu : ∀ t ∈ Icc a d, u ∈ C.jointInputs O.S (x t))
    (hj : ∀ v ∈ C.core O.S, ∃ w ∈ C.jointInputs O.S v, ∀ j, 0 ≤ O.value θ j (d, v) w) :
    x d ∈ C.core O.S ∧ (O.augmented θ C (d, x d)).IsFeasible := by
  have hd := hr.core_on ha hx h0 hu d ⟨had, le_rfl⟩
  exact ⟨hd, augmented_isFeasible_iff.mpr (hj _ hd)⟩

end Online

end SafeAutonomyCBF.Learning
