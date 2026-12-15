module

public import ILeanSafeAutonomyCBF.Constraints.InputGeometry
public import ILeanSafeAutonomyCBF.OptimalControl.CBF
public import ILeanSafeAutonomyCBF.Optimization.QuadraticCost
public import ILeanSafeAutonomyCBF.Optimization.QuadraticProgram

set_option linter.style.header false

/-! # Pointwise CBF–CLF optimization (Equation (2.21))

At a fixed state the decision is (u, δ). All rows are affine in this pair.
The cost is general until a quadratic effort hypothesis is supplied.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.OCP.CBFData

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} (D : P.CBFData) (x : E)

/-- Freeze the state. Only the input and scalar slack are decision variables. -/
def pointwise : PointProblem U where
  hard := P.sys.safeInputs P.b D.α x
  residual := P.sys.clfValue D.V D.ε x
  effort := fun u ↦ P.running ‖u‖
  weight := P.weight
  weight_nonneg := P.weight_nonneg

/-- The three constraints in (2.21) share a single input. -/
theorem pointwise_feasible_iff {z : U × ℝ} :
    (D.pointwise x).Feasible z ↔
      z.1 ∈ P.box.inputs ∧ 0 ≤ P.sys.cbfValue P.b D.α x z.1 ∧
      P.sys.clfValue D.V D.ε x z.1 ≤ z.2 := by
  rw [← P.inputs_eq, ← and_assoc]
  rfl

/-- The free slack absorbs exactly the CLF row. -/
theorem pointwise_isFeasible_iff :
    (D.pointwise x).IsFeasible ↔ (P.sys.safeInputs P.b D.α x).Nonempty :=
  (D.pointwise x).isFeasible_iff

/-- At each time of a feasible (2.20) trajectory there is a feasible decision
at the actual state, independent of whether the decision is optimal. -/
theorem Feasible.pointwise_feasible {D : P.CBFData} {y : ℝ → E} {u : ℝ → U} {δ : ℝ → ℝ}
    (h : D.Feasible y u δ) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    (D.pointwise (y t)).Feasible (u t, δ t) :=
  ⟨⟨h.inputs t ht, h.barrier t ht⟩, h.relaxed t ht⟩

/-- A pair can be checked with the existing joint-input interface at its own slack. -/
theorem pointwise_mem_iff {u : U} {δ : ℝ} :
    (D.pointwise x).Feasible (u, δ) ↔
      u ∈ P.sys.barrierInputs P.b D.α D.V D.ε x δ := by
  rw [pointwise_feasible_iff, ControlAffineSystem.mem_barrierInputs_iff, P.inputs_eq]

/-- One pair of rows per input coordinate. The extra pair is the CBF and CLF.
The slack coefficient of the second row is -1. -/
def decisionRow : Option ι × Bool → AffineConstraint (U × ℝ)
  | (none, false) =>
      let r := P.sys.cbfRow P.b D.α x
      ⟨r.linear.comp (ContinuousLinearMap.fst ℝ U ℝ), r.bound⟩
  | (none, true) =>
      let r := P.sys.relaxedCLFRow D.V D.ε x 0
      ⟨r.linear.comp (ContinuousLinearMap.fst ℝ U ℝ) - ContinuousLinearMap.snd ℝ U ℝ, r.bound⟩
  | (some i, false) =>
      ⟨-(P.box.coord i).comp (ContinuousLinearMap.fst ℝ U ℝ), -P.box.lower i⟩
  | (some i, true) =>
      ⟨(P.box.coord i).comp (ContinuousLinearMap.fst ℝ U ℝ), P.box.upper i⟩

/-- All constraints, including the box, are affine in the whole decision. -/
theorem pointwise_feasibleSet_eq :
    (D.pointwise x).feasibleSet = jointInputs univ fun i ↦ (D.decisionRow x i).inputs := by
  ext z
  change (D.pointwise x).Feasible z ↔ _
  rw [pointwise_feasible_iff, mem_jointInputs, and_iff_right (mem_univ z)]
  have hcbf : z ∈ (D.decisionRow x (none, false)).inputs ↔
      0 ≤ P.sys.cbfValue P.b D.α x z.1 :=
    ControlAffineSystem.mem_cbfRow_iff (u := z.1)
  have hclf : z ∈ (D.decisionRow x (none, true)).inputs ↔
      P.sys.clfValue D.V D.ε x z.1 ≤ z.2 := by
    rw [← ControlAffineSystem.mem_relaxedCLFRow_iff]
    change P.sys.lieG D.V x z.1 - z.2 ≤ 0 - (P.sys.lieF D.V x + D.ε * D.V x) ↔
      P.sys.lieG D.V x z.1 ≤ z.2 - (P.sys.lieF D.V x + D.ε * D.V x)
    rw [sub_le_iff_le_add, zero_sub, add_comm, sub_eq_add_neg]
  constructor
  · rintro ⟨hu, hb, hv⟩ ⟨_ | i, _ | _⟩
    · exact hcbf.mpr hb
    · exact hclf.mpr hv
    · exact neg_le_neg (hu i).1
    · exact (hu i).2
  · intro h
    exact ⟨fun i ↦ ⟨neg_le_neg_iff.mp (h (some i, false)), h (some i, true)⟩,
      hcbf.mp (h (none, false)), hclf.mp (h (none, true))⟩

/-- Convexity of the constraints is independent of the choice of effort cost. -/
theorem pointwise_convex : Convex ℝ (D.pointwise x).feasibleSet := by
  rw [pointwise_feasibleSet_eq, jointInputs, univ_inter]
  exact convex_iInter fun i ↦ (D.decisionRow x i).convex_inputs

/-- Quadratic effort and finitely many coordinates give an actual finite QP. -/
theorem pointwise_isQP [Finite ι] [FiniteDimensional ℝ U]
    (he : IsQuadraticObjective (fun u : U ↦ P.running ‖u‖)) :
    (D.pointwise x).IsQuadraticProgram (Option ι × Bool) :=
  ⟨inferInstance, inferInstance, (D.pointwise x).quadratic_cost he,
    D.decisionRow x, D.pointwise_feasibleSet_eq x⟩

/-- A compact box lets a genuine CBF certificate supply a feasible decision
at a safe state by attainment of the supremum. No selector is asserted. -/
theorem pointwise_isFeasible_of_cbf (hc : IsCompact P.box.inputs)
    (hb : P.sys.IsCBFWith P.b D.α) (hx : x ∈ safeSet P.b) : (D.pointwise x).IsFeasible := by
  rw [← P.inputs_eq] at hc
  have hs := hb.sup_nonneg x hx
  have hne : P.sys.inputs.Nonempty := by
    by_contra hn
    have hle : (0 : EReal) ≤ ((-1 : ℝ) : EReal) :=
      hs.trans (iSup_le fun u ↦ (hn ⟨u, u.property⟩).elim)
    exact (not_le.mpr (neg_lt_zero.mpr zero_lt_one)) (EReal.coe_nonneg.mp hle)
  have hcont : Continuous (P.sys.cbfValue P.b D.α x) :=
    (continuous_const.add (P.sys.lieG P.b x).continuous).add continuous_const
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn hne hcont.continuousOn
  exact (D.pointwise_isFeasible_iff x).mpr ⟨u, hu, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun v ↦ EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property)))⟩

/-- The hard set is a closed cut of the compact box. Continuity is only needed
for the effort as a function of the input. -/
theorem pointwise_hasOptimum (hc : IsCompact P.box.inputs) (hf : (D.pointwise x).IsFeasible)
    (he : Continuous (fun u : U ↦ P.running ‖u‖)) : (D.pointwise x).HasOptimum := by
  have hset : (D.pointwise x).hard = P.box.inputs ∩ (P.sys.cbfRow P.b D.α x).inputs := by
    ext u
    rw [← P.inputs_eq, mem_inter_iff, ControlAffineSystem.mem_cbfRow_iff]
    rfl
  apply (D.pointwise x).hasOptimum_of_compact hf _ he.continuousOn
  · exact ((continuous_const.add (P.sys.lieG D.V x).continuous).add
      continuous_const).continuousOn
  · rw [hset]
    exact hc.inter_right (P.sys.cbfRow P.b D.α x).isClosed_inputs

/-- On an inner product input space, the usual squared effort and a positive
slack penalty yield a unique optimal pair whenever the compact-box problem is feasible. -/
theorem pointwise_hasUniqueOptimum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : OCP E H ι} (D : P.CBFData) (x : E) (hc : IsCompact P.box.inputs)
    (hf : (D.pointwise x).IsFeasible) (hp : 0 < P.weight)
    (hsq : ∀ u : H, P.running ‖u‖ = ‖u‖ ^ 2) : (D.pointwise x).HasUniqueOptimum := by
  have he : (fun u : H ↦ P.running ‖u‖) = fun u ↦ ‖u‖ ^ 2 := funext hsq
  have hcont : Continuous (fun u : H ↦ P.running ‖u‖) := he.symm ▸ continuous_norm.pow 2
  apply (D.pointwise_hasOptimum x hc hf hcont).unique_of_strictConvexOn
  have hcost : (D.pointwise x).cost = fun z : H × ℝ ↦ ‖z.1‖ ^ 2 + P.weight * z.2 ^ 2 := by
    funext z
    exact congrArg (fun c ↦ c + P.weight * z.2 ^ 2) (hsq z.1)
  rw [hcost]
  exact (strictConvexOn_quadraticCost hp).subset (subset_univ _) (D.pointwise_convex x)

end SafeAutonomyCBF.OCP.CBFData
