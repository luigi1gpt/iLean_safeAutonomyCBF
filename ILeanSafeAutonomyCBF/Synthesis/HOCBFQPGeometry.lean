module

public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQP
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Geometry and optimizers for the point problems of §3.5

The constructors in `HOCBFQP` share the same hard and soft row interface.
Being a finite quadratic program, having convex constraints and attaining a
unique optimum are separate properties, with separate hypotheses.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.BarrierQP

variable {U κ ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Only the soft row uses the slack coordinate. -/
def decisionRow (rows : κ → AffineConstraint U) (soft : AffineConstraint U) :
    Option κ → AffineConstraint (U × ℝ)
  | none =>
      ⟨soft.linear.comp (ContinuousLinearMap.fst ℝ U ℝ) - ContinuousLinearMap.snd ℝ U ℝ,
        soft.bound⟩
  | some i => ⟨(rows i).linear.comp (ContinuousLinearMap.fst ℝ U ℝ), (rows i).bound⟩

variable {D : Set U} {rows : κ → AffineConstraint U} {soft : AffineConstraint U}
  {effort : U → ℝ} {w : ℝ} {hw : 0 ≤ w}

/-- The domain is imposed on the input only, even for unbounded slack. -/
theorem feasibleSet_eq :
    (problem D rows soft effort w hw).feasibleSet =
      jointInputs (Prod.fst ⁻¹' D) fun i ↦ (decisionRow rows soft i).inputs := by
  ext z
  change (problem D rows soft effort w hw).Feasible z ↔ _
  rw [feasible_iff, mem_jointInputs]
  have hsoft : soft.linear z.1 - soft.bound ≤ z.2 ↔ z ∈ (decisionRow rows soft none).inputs := by
    change _ ↔ soft.linear z.1 - z.2 ≤ soft.bound
    rw [sub_le_iff_le_add, sub_le_iff_le_add, add_comm]
  constructor
  · rintro ⟨hu, h, hδ⟩
    refine ⟨hu, ?_⟩
    rintro (_ | i)
    · exact hsoft.mp hδ
    · exact h i
  · rintro ⟨hu, h⟩
    exact ⟨hu, fun i ↦ h (some i), hsoft.mpr (h none)⟩

/-- A convex fixed domain suffices, even for infinitely many rows. -/
theorem convex (hd : Convex ℝ D) : Convex ℝ (problem D rows soft effort w hw).feasibleSet := by
  rw [feasibleSet_eq, jointInputs]
  exact (hd.linear_preimage (ContinuousLinearMap.fst ℝ U ℝ).toLinearMap).inter
    (convex_iInter fun i ↦ (decisionRow rows soft i).convex_inputs)

/-- Finite affine descriptions of the domain and hard constraints give
a quadratic program when the effort is quadratic. -/
theorem isQP [FiniteDimensional ℝ U] [Finite κ] [Finite ι]
    (base : ι → AffineConstraint U) (hd : D = jointInputs univ (fun j ↦ (base j).inputs))
    (he : IsQuadraticObjective effort) :
    (problem D rows soft effort w hw).IsQuadraticProgram (ι ⊕ Option κ) := by
  let lift : ι → AffineConstraint (U × ℝ) := fun j ↦
    ⟨(base j).linear.comp (ContinuousLinearMap.fst ℝ U ℝ), (base j).bound⟩
  refine ⟨inferInstance, inferInstance, (problem D rows soft effort w hw).quadratic_cost he,
    Sum.elim lift (decisionRow rows soft), ?_⟩
  rw [feasibleSet_eq, hd]
  ext z
  rw [mem_jointInputs, mem_preimage, mem_jointInputs, mem_jointInputs]
  constructor
  · rintro ⟨⟨_, h⟩, hz⟩
    refine ⟨mem_univ _, ?_⟩
    rintro (j | i)
    · exact h j
    · exact hz i
  · rintro ⟨_, h⟩
    exact ⟨⟨mem_univ _, fun j ↦ h (.inl j)⟩, fun i ↦ h (.inr i)⟩

/-- When the fixed domain is unrestricted, all limits can be encoded in
the explicit hard rows, including state-dependent auxiliary bounds. -/
theorem isQP_univ [FiniteDimensional ℝ U] [Finite κ] (hd : D = univ)
    (he : IsQuadraticObjective effort) :
    (problem D rows soft effort w hw).IsQuadraticProgram (Option κ) := by
  refine ⟨inferInstance, inferInstance, (problem D rows soft effort w hw).quadratic_cost he,
    decisionRow rows soft, ?_⟩
  rw [feasibleSet_eq, hd, preimage_univ]

/-- Each coordinate of a fixed box contributes two affine rows. -/
theorem isQP_box [FiniteDimensional ℝ U] [Finite κ] [Finite ι] (B : InputBox U ι)
    (hd : D = B.inputs) (he : IsQuadraticObjective effort) :
    (problem D rows soft effort w hw).IsQuadraticProgram ((ι × Bool) ⊕ Option κ) := by
  let base : ι × Bool → AffineConstraint U
    | (j, false) => ⟨-B.coord j, -B.lower j⟩
    | (j, true) => ⟨B.coord j, B.upper j⟩
  refine isQP base ?_ he
  rw [hd]
  ext u
  rw [mem_jointInputs, and_iff_right (mem_univ u)]
  constructor
  · rintro h ⟨j, _ | _⟩
    · exact neg_le_neg (h j).1
    · exact (h j).2
  · exact fun h j ↦ ⟨neg_le_neg_iff.mp (h (j, false)), h (j, true)⟩

/-- Closedness of the input domain is preserved by all hard rows. -/
theorem isClosed_hard (hd : IsClosed D) :
    IsClosed (problem D rows soft effort w hw).hard :=
  hd.inter (isClosed_iInter fun i ↦ (rows i).isClosed_inputs)

/-- A compact hard input set suffices even for unbounded fixed domains. -/
theorem hasOptimum_of_compact_hard (hc : IsCompact (problem D rows soft effort w hw).hard)
    (hf : (problem D rows soft effort w hw).IsFeasible) (he : Continuous effort) :
    (problem D rows soft effort w hw).HasOptimum :=
  (problem D rows soft effort w hw).hasOptimum_of_compact hf hc
    he.continuousOn (soft.linear.continuous.sub continuous_const).continuousOn

/-- Compactness is only needed for the hard inputs, not for the slack. -/
theorem hasOptimum (hc : IsCompact D) (hf : (problem D rows soft effort w hw).IsFeasible)
    (he : Continuous effort) : (problem D rows soft effort w hw).HasOptimum :=
  hasOptimum_of_compact_hard
    (hc.inter_right (isClosed_iInter fun i ↦ (rows i).isClosed_inputs)) hf he

private theorem penalty_gap (x y : U × ℝ) {a b : ℝ} (hab : a + b = 1) :
    a • (problem D rows soft effort w hw).cost x +
      b • (problem D rows soft effort w hw).cost y =
    a • effort x.1 + b • effort y.1 + w * (a * x.2 + b * y.2) ^ 2 +
      w * a * b * (x.2 - y.2) ^ 2 := by
  change a * (effort x.1 + w * x.2 ^ 2) + b * (effort y.1 + w * y.2 ^ 2) = _
  obtain rfl := eq_sub_of_add_eq hab
  simp only [smul_eq_mul]
  ring

/-- Convexity of the effort on the fixed domain suffices, even at zero penalty. -/
theorem convexOn_cost (he : ConvexOn ℝ D effort) :
    ConvexOn ℝ (problem D rows soft effort w hw).feasibleSet
      (problem D rows soft effort w hw).cost := by
  refine ⟨convex he.1, ?_⟩
  intro x hx y hy a b ha hb hab
  rw [penalty_gap x y hab]
  have h := he.2 (feasible_iff.mp hx).1 (feasible_iff.mp hy).1 ha hb hab
  exact le_add_of_le_of_nonneg (add_le_add h le_rfl)
    (mul_nonneg (mul_nonneg (mul_nonneg hw ha) hb) (sq_nonneg _))

/-- A positive penalty distinguishes different slacks. Strict convexity of
the effort handles different inputs, including augmented input pairs. -/
theorem strictConvexOn_cost (he : StrictConvexOn ℝ D effort) (hp : 0 < w) :
    StrictConvexOn ℝ (problem D rows soft effort w hw).feasibleSet
      (problem D rows soft effort w hw).cost := by
  refine ⟨convex he.1, ?_⟩
  intro x hx y hy hne a b ha hb hab
  rw [penalty_gap x y hab]
  have hx' := (feasible_iff.mp hx).1
  have hy' := (feasible_iff.mp hy).1
  by_cases hu : x.1 = y.1
  · have hδ : x.2 ≠ y.2 := fun h ↦ hne (Prod.ext hu h)
    have h := he.convexOn.2 hx' hy' ha.le hb.le hab
    exact lt_add_of_le_of_pos (add_le_add h le_rfl)
      (mul_pos (mul_pos (mul_pos hp ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hδ)))
  · have h := he.2 hx' hy' hu ha hb hab
    exact lt_add_of_lt_of_nonneg (add_lt_add_of_lt_of_le h le_rfl)
      (mul_nonneg (mul_nonneg (mul_nonneg hw ha.le) hb.le) (sq_nonneg _))

/-- The fixed domain need not be bounded if hard rows supply compactness. -/
theorem hasUniqueOptimum_of_compact_hard (hc : IsCompact (problem D rows soft effort w hw).hard)
    (hf : (problem D rows soft effort w hw).IsFeasible)
    (he : Continuous effort) (hs : StrictConvexOn ℝ D effort) (hp : 0 < w) :
    (problem D rows soft effort w hw).HasUniqueOptimum :=
  (hasOptimum_of_compact_hard hc hf he).unique_of_strictConvexOn (strictConvexOn_cost hs hp)

/-- Under compactness and feasibility this yields a unique full decision. -/
theorem hasUniqueOptimum (hc : IsCompact D) (hf : (problem D rows soft effort w hw).IsFeasible)
    (he : Continuous effort) (hs : StrictConvexOn ℝ D effort) (hp : 0 < w) :
    (problem D rows soft effort w hw).HasUniqueOptimum :=
  (hasOptimum hc hf he).unique_of_strictConvexOn (strictConvexOn_cost hs hp)

end SafeAutonomyCBF.BarrierQP
