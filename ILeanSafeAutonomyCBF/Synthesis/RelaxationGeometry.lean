module

public import ILeanSafeAutonomyCBF.Synthesis.RelaxationQP
public import ILeanSafeAutonomyCBF.Synthesis.HOCBFQPGeometry
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Frozen geometry of (6.33)

Only the physical domain needs a compactness assumption. With scalar
auxiliary actuation, the two terminal rows already bound the auxiliary
decision. Eliminate the unbounded CLF slack before minimizing.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

variable {E Z U ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Dimension of the decision. This is not a bound on solver runtime. -/
theorem decision_finrank (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] :
    Module.finrank ℝ ((U × ℝ) × ℝ) = Module.finrank ℝ U + 2 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Nat.add_assoc]

namespace Design

variable {D : Data E Z} (B : Design E Z U ι D)
variable (t : ℝ) (y : E × Z)

/-- Main and auxiliary rows followed by the lower and upper bounds in (6.17). -/
def hardRows : Option (Option (ι × Bool)) → AffineConstraint (U × ℝ)
  | none => (joint B.plant B.aux).hocbfRow D.margin D.α D.m (t, y)
  | some none =>
    let row := B.aux.hocbfRow (D.r ∘ Prod.snd) D.β D.m (t, y.2)
    ⟨row.linear.comp (ContinuousLinearMap.snd ℝ U ℝ), row.bound⟩
  | some (some (i, false)) =>
    ⟨-(B.bounds.coord i).comp (ContinuousLinearMap.fst ℝ U ℝ), -B.bounds.lower t i⟩
  | some (some (i, true)) =>
    ⟨(B.bounds.coord i).comp (ContinuousLinearMap.fst ℝ U ℝ), B.bounds.upper t i⟩

/-- Lift the auxiliary CLF row so that it sees only the second input. -/
def softRow (z : Z) : AffineConstraint (U × ℝ) :=
  let row := B.aux.relaxedCLFRow (fun r ↦ B.error r ^ 2) B.rate z 0
  ⟨row.linear.comp (ContinuousLinearMap.snd ℝ U ℝ), row.bound⟩

/-- Exact reduction to the common affine-row optimization interface. -/
theorem point_eq :
    B.point t y = BarrierQP.problem (B.plant.inputs ×ˢ B.aux.inputs) (B.hardRows t y)
      (B.softRow y.2) (fun w ↦ B.C ‖w.1‖ + B.weight * w.2 ^ 2) B.weight B.weight_pos.le := by
  have hd : (B.point t y).hard =
      jointInputs (B.plant.inputs ×ˢ B.aux.inputs) (fun i ↦ (B.hardRows t y i).inputs) := by
    ext w
    rw [mem_jointInputs]
    constructor
    · rintro ⟨⟨⟨hu, hν, hq⟩, hp⟩, hb⟩
      refine ⟨⟨hu, hν⟩, ?_⟩
      rintro (_ | _ | ⟨i, _ | _⟩)
      · exact mem_hocbfRow_iff.mpr hp
      · exact mem_hocbfRow_iff.mpr hq
      · exact neg_le_neg (hb i).1
      · exact (hb i).2
    · rintro ⟨⟨hu, hν⟩, h⟩
      refine ⟨⟨⟨hu, hν, ?_⟩, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
      · exact mem_hocbfRow_iff.mp (h (some none))
      · exact mem_hocbfRow_iff.mp (h none)
      · exact neg_le_neg_iff.mp (h (some (some (i, false))))
      · exact h (some (some (i, true)))
  have hr : (B.point t y).residual =
      fun w ↦ (B.softRow y.2).linear w - (B.softRow y.2).bound :=
    funext fun _ ↦ relaxedCLFRow_residual.symm
  unfold point at hd hr ⊢
  unfold BarrierQP.problem
  congr 1

private theorem effort_quadratic (he : IsQuadraticObjective (fun u : U ↦ B.C ‖u‖)) :
    IsQuadraticObjective (fun w : U × ℝ ↦ B.C ‖w.1‖ + B.weight * w.2 ^ 2) :=
  (PointProblem.mk univ (fun _ ↦ 0) (fun u : U ↦ B.C ‖u‖)
    B.weight B.weight_pos.le).quadratic_cost he

/-- Restriction to (u,0,0) recovers exactly the physical cost. -/
theorem quadratic_iff :
    IsQuadraticObjective (B.point t y).cost ↔ IsQuadraticObjective (fun u : U ↦ B.C ‖u‖) := by
  constructor
  · rintro ⟨L, b, c, he⟩
    let j : U →L[ℝ] (U × ℝ) × ℝ :=
      ((ContinuousLinearMap.id ℝ U).prod (0 : U →L[ℝ] ℝ)).prod 0
    refine ⟨L.bilinearComp j j, b.comp j, c, fun u ↦ ?_⟩
    change B.C ‖u‖ = L ((u, 0), 0) ((u, 0), 0) + b ((u, 0), 0) + c
    rw [← he]
    simp [PointProblem.cost, point]
  · exact fun he ↦ (B.point t y).quadratic_cost (B.effort_quadratic he)

/-- With unrestricted static actuators the entire input box is in the row
list. The three extra rows encode (6.30), (6.27) and (6.32). -/
theorem isQP_iff [FiniteDimensional ℝ U] [Finite ι] (hp : B.plant.inputs = univ)
    (ha : B.aux.inputs = univ) :
    (B.point t y).IsQuadraticProgram (Option (Option (Option (ι × Bool)))) ↔
      IsQuadraticObjective (fun u : U ↦ B.C ‖u‖) := by
  refine ⟨fun h ↦ (B.quadratic_iff t y).mp h.2.2.1, fun he ↦ ?_⟩
  rw [B.point_eq]
  exact BarrierQP.isQP_univ (by rw [hp, ha, univ_prod_univ]) (B.effort_quadratic he)

/-- The scalar auxiliary row is an affine bijection. Its allowed range
lies between 0 and the maximum of H on the compact physical box. -/
theorem compact_hard {a : ℝ} (h : IsRACBFWith B.plant B.aux D a) (ht : a ≤ t)
    (hc : IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs)) :
    IsCompact (B.point t y).hard := by
  let K := B.plant.inputs ∩ (B.bounds.atTime t).inputs
  let H := combined B.plant B.aux D t y
  let c := B.aux.hocbfPsi (D.r ∘ Prod.snd) D.β D.m (t, y.2)
  let L := B.aux.timeLieG (B.aux.hocbfPsi (D.r ∘ Prod.snd) D.β (D.m - 1)) (t, y.2)
  have hn : L 1 ≠ 0 := by
    intro he
    apply h.aux.chain.last_ne_zero ht y.2
    apply ContinuousLinearMap.ext
    intro r
    change L r = 0
    calc
      L r = L (r • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
      _ = 0 := by rw [map_smul, he, smul_zero]
  have hh : Continuous H :=
    (continuous_const.add (((joint B.plant B.aux).timeLieG _ _).continuous.comp
      (continuous_id.prodMk continuous_const))).add continuous_const
  obtain ⟨M, hM⟩ := (hc.image hh).bddAbove
  let inv : U × ℝ → U × ℝ := fun w ↦ (w.1, (w.2 - c) / L 1)
  have hcont : Continuous inv :=
    continuous_fst.prodMk ((continuous_snd.sub continuous_const).div_const _)
  apply ((hc.prod (isCompact_Icc (a := 0) (b := M))).image hcont).of_isClosed_subset
  · rw [B.point_eq]
    exact BarrierQP.isClosed_hard (B.plant.closed_inputs.prod B.aux.closed_inputs)
  · rintro ⟨u, ν⟩ ⟨hw, hb⟩
    obtain ⟨hu, _, hq⟩ := (h.inputs_iff ht y u ν).mp hw
    have hk : u ∈ K := ⟨hu, hb⟩
    change c + L ν ∈ Icc 0 (H u) at hq
    refine ⟨(u, c + L ν), ⟨hk, hq.1, hq.2.trans (hM ⟨u, hk, rfl⟩)⟩, ?_⟩
    have hν : L ν = ν * L 1 := by simpa using (map_smul L ν (1 : ℝ))
    exact Prod.ext rfl (show (c + L ν - c) / L 1 = ν by
      rw [add_sub_cancel_left, hν, mul_div_cancel_right₀ _ hn])

/-- No compactness of the slack or a priori cap on the auxiliary actuation. -/
theorem optimum_iff {a : ℝ} (h : IsRACBFWith B.plant B.aux D a) (ht : a ≤ t)
    (hc : IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs))
    (he : Continuous (fun u : U ↦ B.C ‖u‖)) :
    (B.point t y).HasOptimum ↔ (B.point t y).IsFeasible := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.1⟩, fun hf ↦ ?_⟩
  have hk := B.compact_hard t y h ht hc
  rw [B.point_eq] at hk hf ⊢
  exact BarrierQP.hasOptimum_of_compact_hard hk hf
    ((he.comp continuous_fst).add (continuous_const.mul (continuous_snd.pow 2)))

private theorem strictEffort (hs : StrictConvexOn ℝ B.plant.inputs (fun u ↦ B.C ‖u‖))
    (ha : Convex ℝ B.aux.inputs) :
    StrictConvexOn ℝ (B.plant.inputs ×ˢ B.aux.inputs)
      (fun w ↦ B.C ‖w.1‖ + B.weight * w.2 ^ 2) := by
  refine ⟨hs.1.prod ha, ?_⟩
  intro x hx z hz hne p q hp hq hpq
  change B.C ‖p • x.1 + q • z.1‖ + B.weight * (p * x.2 + q * z.2) ^ 2 <
    p * (B.C ‖x.1‖ + B.weight * x.2 ^ 2) + q * (B.C ‖z.1‖ + B.weight * z.2 ^ 2)
  have gap :
      p * (B.C ‖x.1‖ + B.weight * x.2 ^ 2) + q * (B.C ‖z.1‖ + B.weight * z.2 ^ 2) =
      (p * B.C ‖x.1‖ + q * B.C ‖z.1‖) + B.weight * (p * x.2 + q * z.2) ^ 2 +
        B.weight * p * q * (x.2 - z.2) ^ 2 := by
    rw [eq_sub_of_add_eq hpq]
    ring
  rw [gap]
  by_cases hu : x.1 = z.1
  · have hν : x.2 ≠ z.2 := fun he ↦ hne (Prod.ext hu he)
    exact lt_add_of_le_of_pos (add_le_add (hs.convexOn.2 hx.1 hz.1 hp.le hq.le hpq) le_rfl)
      (mul_pos (mul_pos (mul_pos B.weight_pos hp) hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hν)))
  · exact lt_add_of_lt_of_nonneg (add_lt_add_of_lt_of_le (hs.2 hx.1 hz.1 hu hp hq hpq) le_rfl)
      (mul_nonneg (mul_nonneg (mul_nonneg B.weight_pos.le hp.le) hq.le) (sq_nonneg _))

/-- Strict convexity is needed only for physical effort. The two remaining
coordinates are separated by their positive penalties. -/
theorem unique_optimum {a : ℝ} (h : IsRACBFWith B.plant B.aux D a) (ht : a ≤ t)
    (hc : IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs))
    (he : Continuous (fun u : U ↦ B.C ‖u‖))
    (hs : StrictConvexOn ℝ B.plant.inputs (fun u ↦ B.C ‖u‖)) (ha : Convex ℝ B.aux.inputs)
    (hf : (B.point t y).IsFeasible) : (B.point t y).HasUniqueOptimum := by
  apply ((B.optimum_iff t y h ht hc he).mpr hf).unique_of_strictConvexOn
  rw [B.point_eq]
  exact BarrierQP.strictConvexOn_cost (B.strictEffort hs ha) B.weight_pos

end Design

end SafeAutonomyCBF.RACBF
