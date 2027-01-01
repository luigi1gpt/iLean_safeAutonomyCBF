module

import ILeanSafeAutonomyCBF.Synthesis.RecoveryOptimum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 178. Strict recovery and the weight in (8.38)

Consider the first decision of a recovery phase for x' = u. The strict
rate requirement cuts out the endpoint u = 0. The best possible rate
is 1, but its reward competes with the tracking penalty.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP

namespace Counterexamples.RecoveryAttainment

noncomputable section

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar (-1) 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def planner : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar (-1) 1
  inputs_eq := rfl
  states := InputBox.scalar (-2) 2
  X := univ
  t₀ := 0
  initial := 1
  target := 0
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u + 1) ^ 2
  nonneg _ _ _ := sq_nonneg _

def P : FreeOCP ℝ ℝ Unit Unit Unit := { planner with initial := -1 }

def plan : Plan ℝ ℝ := ⟨1, fun t ↦ 1 - t, fun _ ↦ -1⟩

def j : HardRow Unit Unit := .inl ()

def D : P.Tracking where
  plan := plan
  time := zero_lt_one
  high _ := P.hardInputs HardSpec.unitLinear 0

def C : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := ContinuousLinearMap.id ℝ ℝ
  target q := plan.x q.1
  rate := 1
  rate_pos := one_pos
  weight := 1
  nonneg := zero_le_one

def Q (K : ℝ) := D.recoveryQP C j K 0 (-1)

theorem degree : P.sys.HasRelativeDegreeOn (P.b ()) P.X 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun x _ ↦ differentiableAt_id, ?_⟩
  intro x _ h
  have := DFunLike.congr_fun h 1
  norm_num [P, planner, model, ControlAffineSystem.lieG] at this

theorem reference_feasible : planner.Feasible plan := by
  refine ⟨⟨zero_lt_one, by norm_num [plan, planner], ?_,
    fun _ _ ↦ InputBox.mem_scalar.mpr (by norm_num [plan]),
    fun _ _ ↦ mem_univ _, ?_, ?_⟩, by norm_num [planner, plan]⟩
  · intro t _
    simpa [planner, model, plan, ControlAffineSystem.closedLoop] using!
      ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt (s := Icc 0 1)
  · intro t ht
    change t ∈ Icc (0 : ℝ) 1 at ht
    apply InputBox.mem_scalar.mpr
    change -2 ≤ 1 - t ∧ 1 - t ≤ 2
    constructor <;> linarith [ht.1, ht.2]
  · intro _ _ ht
    exact sub_nonneg.mpr ht.2

theorem reference_optimal : planner.IsOptimal 0 plan := by
  refine ⟨⟨reference_feasible, intervalIntegrable_const (c := ((-1 : ℝ) + 1) ^ 2)⟩,
    fun q hq ↦ ?_⟩
  have hz : planner.cost 0 plan = 0 := by simp [cost, effort, planner, plan]
  rw [hz, cost, zero_mul, zero_add]
  exact intervalIntegral.integral_nonneg_of_forall hq.1.time.le fun t ↦ planner.nonneg _ _ t

theorem residual (u : ℝ) : (D.ocbf C 0 (-1)).residual u = -4 * u := by
  have he : fderiv ℝ C.target (0, -1) (1, u) = -1 := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, -1) : ℝ × ℝ))).const_sub 1
    simpa [C, plan] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, u)) h.fderiv
  rw [Tracking.ocbf_residual]
  unfold MovingTarget.nominal
  simp only [P, planner, model, zero_add, ContinuousLinearMap.id_apply]
  rw [he]
  simp [C, MovingTarget.error, plan]
  ring

theorem rate (K u : ℝ) : (Q K).rate u = u := by
  change fderiv ℝ id (-1 : ℝ) (0 + u) = _
  simp

theorem remaining (u : ℝ) (h : u ∈ Icc (-1 : ℝ) 1) (i : HardRow Unit Unit) (hi : i ≠ j) :
    u ∈ (Tracking.hardRow P C 0 (-1) i).inputs := by
  rw [Tracking.hardRow_iff]
  change _ * 0 ≤ P.hardValue HardSpec.unitLinear i 0 (-1) u
  rw [mul_zero, hardValue_unitLinear]
  have hd := hasFDerivAt_id (𝕜 := ℝ) (-1 : ℝ)
  rcases i with ⟨⟩ | _ | _
  · exact (hi rfl).elim
  · change 0 ≤ fderiv ℝ (fun y : ℝ ↦ 2 - y) (-1) (0 + u) + (2 - -1)
    erw [(hd.const_sub 2).fderiv]
    simp
    linarith [h.2]
  · change 0 ≤ fderiv ℝ (fun y : ℝ ↦ y - -2) (-1) (0 + u) + (-1 - -2)
    erw [(hd.sub_const (-2)).fderiv]
    simp
    linarith [h.1]

theorem feasible (K u δ c : ℝ) : (Q K).Feasible ((u, δ), c) ↔
    u ≤ 1 ∧ -4 * u ≤ δ ∧ 0 < c ∧ c ≤ u := by
  unfold Q
  rw [Tracking.recovery_feasible_iff, residual]
  change (_ ∧ _ ∧ _ ∧ c ≤ (Q K).rate u) ↔ _
  rw [rate]
  constructor
  · exact fun h ↦ ⟨(InputBox.mem_scalar.mp h.1.1).2, h.2⟩
  · rintro ⟨hu, hδ, hc, he⟩
    have hb : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hu⟩
    exact ⟨⟨InputBox.mem_scalar.mpr hb, remaining _ hb⟩, hδ, hc, he⟩

theorem stage (K u δ c : ℝ) : (Q K).cost ((u, δ), c) = (u + 1) ^ 2 + δ ^ 2 - K * c := by
  change ‖u - -1‖ ^ 2 + 1 * δ ^ 2 - K * c = _
  rw [Real.norm_eq_abs, sq_abs, sub_neg_eq_add, one_mul]

variable {K u δ c ε : ℝ}

theorem choose_rate (K : ℝ) (hu : 0 < u) (hb : u ≤ 1) :
    (Q K).Feasible ((u, 0), u) :=
  (feasible ..).mpr ⟨hb, by linarith, hu, le_rfl⟩

theorem max_rate (K : ℝ) :
    ∃ z, (Q K).Feasible z ∧ z.2 = 1 ∧ ∀ y, (Q K).Feasible y → y.2 ≤ z.2 := by
  obtain ⟨z, hz, hm⟩ := D.recovery_max_rate C j K 0 (-1)
    (InputBox.isCompact_scalar _ _) ⟨_, choose_rate K one_pos le_rfl⟩
  refine ⟨z, hz, le_antisymm ?_ (hm _ (choose_rate K one_pos le_rfl)), hm⟩
  rcases z with ⟨⟨v, d⟩, r⟩
  rw [← show Q K = D.recoveryQP C j K 0 (-1) by rfl, feasible] at hz
  exact hz.2.2.2.trans hz.1

theorem guarded (hK : 0 < K) (hε : 0 < ε) :
    (∃ z, (Q K).GuardedOptimal ε z) ↔ ε ≤ 1 := by
  constructor
  · rintro ⟨⟨⟨v, d⟩, r⟩, ⟨hf, hr⟩, _⟩
    rw [feasible] at hf
    exact hr.trans (hf.2.2.2.trans hf.1)
  · intro h
    exact D.recovery_guarded_optimum C j K 0 (-1) (InputBox.isCompact_scalar _ _)
      hK hε ⟨_, choose_rate K hε h, le_rfl⟩

theorem strict_bound (hK : 0 < K) (hk : K ≤ 2) {z : (ℝ × ℝ) × ℝ}
    (hz : (Q K).Feasible z) : 1 < (Q K).cost z := by
  rcases z with ⟨⟨v, d⟩, r⟩
  rw [feasible] at hz
  rw [stage]
  have hv := hz.2.2.1.trans_le hz.2.2.2
  nlinarith only [sq_pos_of_pos hv, sq_nonneg d, mul_le_mul_of_nonneg_left hz.2.2.2 hK.le,
    mul_nonneg (sub_nonneg.mpr hk) hv.le]

/-- Even on a compact input box, taking c strictly positive can exclude
the unique limiting minimizer. -/
theorem infimum (hK : 0 < K) (hk : K ≤ 2) :
    IsGLB ((Q K).cost '' {z | (Q K).Feasible z}) 1 := by
  constructor
  · rintro _ ⟨z, hz, rfl⟩
    exact (strict_bound hK hk hz).le
  intro y hy
  by_contra! h
  let d := min (1 : ℝ) ((y - 1) / 4)
  have hd : 0 < d := lt_min one_pos (by linarith)
  have h₁ : d ≤ 1 := min_le_left _ _
  have h₂ : d ≤ (y - 1) / 4 := min_le_right _ _
  have hm : y ≤ (Q K).cost ((d, 0), d) := hy ⟨_, choose_rate K hd h₁, rfl⟩
  rw [stage] at hm
  nlinarith only [hm, h₂, mul_pos hK hd, mul_nonneg hd.le (sub_nonneg.mpr h₁)]

theorem no_optimum (hK : 0 < K) (hk : K ≤ 2) : ¬∃ z, (Q K).IsOptimal z := by
  rintro ⟨z, hz⟩
  apply (strict_bound hK hk hz.1).not_ge
  apply (infimum hK hk).2
  rintro _ ⟨w, hw, rfl⟩
  exact hz.2 w hw

/-- A candidate v that satisfies the scalar first-order inequality on
(0,1] minimizes the full decision, including the signed slack. -/
theorem unique {v : ℝ} (hK : 0 < K) (hv : 0 < v) (hb : v ≤ 1)
    (hm : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ (2 + 2 * v - K) * (u - v))
    (z : (ℝ × ℝ) × ℝ) : (Q K).IsOptimal z ↔ z = ((v, 0), v) := by
  have gap (u d r : ℝ) (hf : (Q K).Feasible ((u, d), r)) :
      (u - v) ^ 2 + d ^ 2 ≤ (Q K).cost ((u, d), r) - (Q K).cost ((v, 0), v) := by
    rw [feasible] at hf
    rw [stage, stage]
    nlinarith only [hm u ⟨hf.2.2.1.trans_le hf.2.2.2, hf.1⟩,
      mul_le_mul_of_nonneg_left hf.2.2.2 hK.le]
  constructor
  · rintro ho
    rcases z with ⟨⟨u, d⟩, r⟩
    have hs := (gap u d r ho.1).trans (sub_nonpos.mpr (ho.2 _ (choose_rate K hv hb)))
    have hu : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg d]) (sq_nonneg _)))
    have hd : d = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg (u - v)]) (sq_nonneg _))
    have hr : r = (Q K).rate u := ho.saturates hK
    rw [rate] at hr
    rw [hr, hu, hd]
  · rintro rfl
    refine ⟨choose_rate K hv hb, ?_⟩
    rintro ⟨⟨u, d⟩, r⟩ hf
    exact sub_nonneg.mp ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (gap u d r hf))

theorem interior_optimum (hk : 2 < K) (hK : K < 4) (z : (ℝ × ℝ) × ℝ) :
    (Q K).IsOptimal z ↔ z = (((K - 2) / 2, 0), (K - 2) / 2) := by
  apply unique (by linarith) (by linarith) (by linarith)
  intro u _
  rw [show 2 + 2 * ((K - 2) / 2) - K = 0 by ring, zero_mul]

theorem endpoint_optimum (hk : 4 ≤ K) (z : (ℝ × ℝ) × ℝ) :
    (Q K).IsOptimal z ↔ z = ((1, 0), 1) := by
  apply unique (by linarith) one_pos le_rfl
  exact fun _ h ↦ mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr h.2)

theorem attainment (hK : 0 < K) : (∃ z, (Q K).IsOptimal z) ↔ 2 < K := by
  constructor
  · exact fun h ↦ lt_of_not_ge fun h' ↦ no_optimum hK h' h
  · intro hk
    rcases lt_or_ge K 4 with h | h
    · exact ⟨_, (interior_optimum hk h _).mpr rfl⟩
    · exact ⟨_, (endpoint_optimum h _).mpr rfl⟩

theorem fastest_optimal (hK : 0 < K) :
    (∃ z, (Q K).IsOptimal z ∧ z.2 = 1) ↔ 4 ≤ K := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hk := (attainment hK).mp ⟨z, hz⟩
    by_contra! h
    rw [(interior_optimum hk h z).mp hz] at he
    change (K - 2) / 2 = 1 at he
    linarith
  · intro hk
    exact ⟨_, (endpoint_optimum hk _).mpr rfl, rfl⟩

theorem half_speed (z : (ℝ × ℝ) × ℝ) :
    (Q 3).IsOptimal z ↔ z = ((1 / 2, 0), 1 / 2) := by
  rw [interior_optimum (by norm_num) (by norm_num)]
  norm_num

/-- A compact actuator set and a positive reward do not ensure attainment
or selection of a fastest feasible rate. -/
theorem counterexample178 :
    planner.IsOptimal 0 plan ∧ P.initial = -1 ∧ P.sys.HasRelativeDegreeOn (P.b ()) P.X 1 ∧
    IsCompact P.sys.inputs ∧ (∀ u, (D.ocbf C 0 (-1)).residual u = -4 * u) ∧
    (∀ K, ∃ z, (Q K).Feasible z ∧ z.2 = 1 ∧ ∀ y, (Q K).Feasible y → y.2 ≤ z.2) ∧
    IsGLB ((Q 1).cost '' {z | (Q 1).Feasible z}) 1 ∧ (¬∃ z, (Q 1).IsOptimal z) ∧
    (∀ z, (Q 3).IsOptimal z ↔ z = ((1 / 2, 0), 1 / 2)) ∧
    ∀ K, 0 < K →
      ((∃ z, (Q K).IsOptimal z) ↔ 2 < K) ∧
      ((∃ z, (Q K).IsOptimal z ∧ z.2 = 1) ↔ 4 ≤ K) ∧
      ∀ ε : ℝ, 0 < ε → ((∃ z, (Q K).GuardedOptimal ε z) ↔ ε ≤ 1) :=
  ⟨reference_optimal, rfl, degree, InputBox.isCompact_scalar _ _, residual, max_rate,
    infimum one_pos (by norm_num), no_optimum one_pos (by norm_num), half_speed,
    fun _ h ↦ ⟨attainment h, fastest_optimal h, fun _ he ↦ guarded h he⟩⟩

end

end Counterexamples.RecoveryAttainment
