module

import IntegralDemo.Model
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Section 4.2.1 on the plant x' = u, 0 ≤ u ≤ 1

For b = α = id the maximizing input is the upper endpoint 1. With αf(r) = 2r
the feasibility barrier is x + 1 and the residual is ψ(x) = x + 2.
All control-theory declarations come from the library entry imported by Model.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace IntegralDemo.Feasibility

noncomputable def ψ (x : ℝ) : ℝ := x + 2

noncomputable def αf (r : ℝ) : ℝ := 2 * r

private theorem psiDeriv (x : ℝ) :
    fderiv ℝ ψ x = ContinuousLinearMap.id ℝ ℝ :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).add_const 2).fderiv

private theorem corner : plant.IsFeasibilityCorner id univ 1 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  intro x _ u hu
  simpa [lieG, plant, fderiv_id] using hu.2

private theorem barrier : plant.feasibilityBarrier id id 1 = fun x ↦ x + 1 := by
  funext x
  simp [feasibilityBarrier, cbfValue, lieF, lieG, plant, fderiv_id, add_comm]

private theorem smooth : ContDiff ℝ 1 (plant.feasibilityBarrier id id 1) := by
  rw [barrier]
  exact contDiff_id.add contDiff_const

private theorem sign (r : ℝ) (hr : r < 0) : αf r ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le

private theorem gain : ClassKOn id (Ici (0 : ℝ)) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩

private theorem solution (T : ℝ) :
    IsSolutionOn (plant.closedLoop fun _ ↦ 1) id (Icc 0 T) := by
  intro t _
  simpa [closedLoop, plant] using (hasDerivAt_id t).hasDerivWithinAt (s := Icc 0 T)

/-- Theorem 4.2, using the auxiliary row alone on the actual path x(t) = t. -/
theorem feasible (t : ℝ) (ht : 0 ≤ t) : (plant.safeInputs id id t).Nonempty := by
  have hi : (plant.safeInputs id id 0).Nonempty := by
    rw [corner.feasible_iff (mem_univ _), barrier]
    simp
  refine safeInputs_nonempty_on_of_feasibilityBarrier corner (solution t)
    (fun _ _ ↦ mem_univ _) hi smooth sign ?_ t ⟨ht, le_rfl⟩
  intro s hs
  rw [barrier]
  simp [cbfValue, lieF, lieG, plant, αf]
  linarith [hs.1]

/-- Verify the state-only residual, its own relative degree and parallelism. -/
theorem conditions : plant.CandidateConditions id id 1 αf univ ψ 1 := by
  refine ⟨?_, ?_, ?_, one_pos, ?_, le_rfl, zero_le_one⟩
  · intro x _ u
    rw [feasibilityResidual, barrier]
    simp [cbfValue, lieF, lieG, plant, fderiv_id, αf, ψ]
    ring
  · refine ⟨univ_nonempty, by decide, ?_, fun _ hi ↦ by omega, ?_⟩
    · intro i hi x _
      obtain rfl : i = 0 := by omega
      exact differentiableAt_id.add_const 2
    · intro x _ he
      have h := DFunLike.congr_fun he 1
      change plant.lieG ψ x 1 = 0 at h
      rw [lieG, psiDeriv] at h
      simp [plant] at h
  · intro x _
    simp [lieF, plant]
  · intro x _
    simp [lieG, psiDeriv, fderiv_id]

theorem candidate : plant.IsCandidateOn id id 1 αf univ (fun x _ ↦ ψ x) :=
  conditions.candidate

/-- Static part of Theorem 4.3, including the tight state x = −1. -/
theorem common (x : ℝ) (hx : -1 ≤ x) :
    ∃ u ∈ plant.safeInputs id id x ∩ plant.safeInputs ψ id x,
      u ∈ plant.safeInputs (plant.feasibilityBarrier id id 1) αf x := by
  refine conditions.common_input corner (mem_univ _) ?_ ?_ gain
  · rw [barrier]
    linarith
  · unfold ψ
    linarith

/-- Constructive part of Theorem 4.3. One fixed control works for every t ≥ 0. -/
theorem controller (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ ψ t ∧ 1 ∈ plant.safeInputs id id t ∩ plant.safeInputs ψ id t ∧
      1 ∈ plant.safeInputs (plant.feasibilityBarrier id id 1) αf t := by
  refine conditions.corner_solution corner (solution t) (fun _ _ ↦ mem_univ _) ?_ ?_
    (fun _ _ ↦ (smooth.differentiable one_ne_zero).differentiableAt) sign gain t ⟨ht, le_rfl⟩
  · rw [barrier]
    simp
  · simp [ψ]

end IntegralDemo.Feasibility

namespace IntegralDemo.Feasibility

/-- Upgrade the algebraic state candidate using the constant drift and control terms. -/
theorem classicalCandidate :
    plant.IsClassicalCandidateOn id id 1 αf univ (fun x _ ↦ ψ x) := by
  have hf : plant.lieF id = fun _ ↦ 0 := by
    funext x
    simp [lieF, plant, fderiv_id]
  have hg : (fun x ↦ plant.lieG id x 1) = fun _ ↦ 1 := by
    funext x
    simp [lieG, plant, fderiv_id]
  refine candidate.classical_of_differentiable (fun _ _ ↦ differentiableAt_id) ?_ ?_
    (fun _ _ ↦ differentiableAt_id)
  · rw [hf]
    exact fun _ _ ↦ differentiableAt_const _
  · rw [hg]
    exact fun _ _ ↦ differentiableAt_const _

/-- Both derivatives are one on the path, including the one-sided endpoints. -/
theorem pathDerivatives {T t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt id (1 : ℝ) (Icc 0 T) t ∧
      HasDerivWithinAt (fun x ↦ x + 1) (1 : ℝ) (Icc 0 T) t := by
  have h := classicalCandidate.along (solution T) (mem_univ t) ht
  change HasDerivWithinAt id (plant.cbfValue id id t 1 - t) (Icc 0 T) t ∧
    HasDerivWithinAt (plant.feasibilityBarrier id id 1)
      (plant.cbfValue id id t 1 + ψ t - αf (plant.feasibilityBarrier id id 1 t))
      (Icc 0 T) t at h
  have h₁ : plant.cbfValue id id t 1 = t + 1 := congrFun barrier t
  have h₂ : t + 1 + ψ t - αf (t + 1) = 1 := by
    unfold ψ αf
    ring
  rw [h₁, barrier, h₂, add_sub_cancel_left] at h
  exact h

/-- The actual control preserves both margins and remains feasible. -/
theorem pathSafety {T t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ t ∧ 0 ≤ plant.feasibilityBarrier id id 1 t ∧ 1 ∈ plant.safeInputs id id t := by
  have hi : 0 ≤ plant.feasibilityBarrier id id 1 0 := by
    rw [barrier]
    simp
  refine classicalCandidate.safe_on (solution T) (fun _ _ ↦ mem_univ _) corner.1
    le_rfl hi (fun _ h ↦ h.le) sign ?_ ?_ t ht
  · intro s hs
    change 0 ≤ plant.feasibilityBarrier id id 1 s
    rw [barrier]
    exact add_nonneg hs.1 zero_le_one
  · exact fun _ hs ↦ add_nonneg hs.1 zero_le_two

/-- Interpret the residual row along the path. The state candidate's own
CBF row (4.16) is checked separately in `controller`. -/
theorem residualComparison {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    1 ∈ (plant.residualRow id id 1 αf t).inputs ∧
      derivWithin id (Icc 0 T) t + t ≤
        derivWithin (fun x ↦ x + 1) (Icc 0 T) t + 2 * (t + 1) := by
  have hr : 1 ∈ (plant.residualRow id id 1 αf t).inputs := by
    rw [mem_residualRow_iff, ← candidate.1 t (mem_univ t) 1]
    exact add_nonneg ht.1 zero_le_two
  have hd := (classicalCandidate.mem_residualRow_iff (solution T) (mem_univ t) hT ht).mp hr
  rw [barrier] at hd
  exact ⟨hr, hd⟩

end IntegralDemo.Feasibility

namespace IntegralDemo.Feasibility

noncomputable section

/-! A trajectory on every prescribed positive horizon, by two different
existence arguments. Both use the same plant, initial state and objective. -/

def problem (T : ℝ) (hT : 0 < T) : OCP ℝ ℝ Unit where
  sys := plant
  box := InputBox.scalar 0 1
  inputs_eq := by ext u; exact InputBox.mem_scalar.symm
  T := T
  T_pos := hT
  initial := 0
  target := 1
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := id
  smooth := contDiff_id

def data (T : ℝ) (hT : 0 < T) : (problem T hT).CBFData where
  α := id
  classK := Or.inr gain
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ he ↦ mul_self_pos.mpr he

/-- The common feedback must also work on the strip −1 ≤ x < 0. -/
theorem selectOne (x : ℝ) (hx : x ∈ safeSet (plant.feasibilityBarrier id id 1)) :
    (1 : ℝ) ∈ plant.safeInputs id id x ∩
      plant.safeInputs (plant.feasibilityBarrier id id 1) αf x := by
  refine ⟨⟨corner.1, hx⟩, corner.1, ?_⟩
  rw [barrier] at hx ⊢
  change 0 ≤ x + 1 at hx
  simp [cbfValue, lieF, lieG, plant, αf]
  linarith

theorem auxiliaryCBF : plant.IsCBFWith (plant.feasibilityBarrier id id 1) αf := by
  refine ⟨smooth, Or.inr (classKOn_linearGain zero_lt_two _), ?_, ?_⟩
  · intro x hx
    exact le_iSup_of_le (⟨1, corner.1⟩ : plant.inputs) (EReal.coe_nonneg.mpr (selectOne x hx).2.2)
  · intro x _ he
    have h := DFunLike.congr_fun he 1
    rw [barrier] at h
    simp [lieG, plant] at h

theorem completeOne : IsForwardComplete (plant.closedLoop fun _ ↦ 1) := by
  intro z
  obtain ⟨hs, he⟩ := trajectory 0 z 1
  exact ⟨_, hs, he⟩

private theorem initialBarrier : 0 ≤ plant.feasibilityBarrier id id 1 0 := by
  rw [barrier]
  exact add_nonneg le_rfl zero_le_one

/-- FEAS-022 yields feasibility of (2.20) from a complete common feedback. -/
theorem feasibleFromFeedback (T : ℝ) (hT : 0 < T) : (data T hT).IsFeasible :=
  (data T hT).isFeasible_of_common_feedback (k := fun _ ↦ 1) auxiliaryCBF initialBarrier
    (LipschitzWith.const _).locallyLipschitz completeOne (fun _ _ ↦ selectOne)

/-- FEAS-023 constructs a slack for (4.17) on the prescribed path x(t) = t. -/
theorem feasibleFromCorner (T : ℝ) (hT : 0 < T) :
    ∃ δ, (data T hT).FeasibleWithRow (plant.cbfRow ψ id) id (fun _ ↦ 1) δ :=
  (data T hT).exists_slack_of_candidate conditions corner rfl (solution T)
    (fun _ _ ↦ mem_univ _) initialBarrier (add_nonneg le_rfl zero_le_two)
    (fun _ _ ↦ (smooth.differentiable one_ne_zero).differentiableAt) sign gain

/-- Here the candidate row has exactly two units of extra margin. -/
theorem redundant (x : ℝ) : plant.safeInputs id id x ⊆ (plant.cbfRow ψ id x).inputs := by
  intro u hu
  have he : plant.cbfValue ψ id x u = plant.cbfValue id id x u + 2 := by
    simp [cbfValue, lieF, lieG, psiDeriv, fderiv_id, ψ, add_assoc]
  rw [mem_cbfRow_iff, he]
  exact add_nonneg hu.2 zero_le_two

/-- A complete common feedback enforces both hard rows of (4.17). -/
theorem augmentedFromFeedback (T : ℝ) (hT : 0 < T) :
    (data T hT).IsFeasibleWithRow (plant.cbfRow ψ id) := by
  refine (data T hT).isFeasibleWithRow_of_common_feedback (k := fun _ ↦ 1)
    auxiliaryCBF initialBarrier (LipschitzWith.const _).locallyLipschitz completeOne ?_
  intro _ _ x hx
  obtain ⟨hb, hf⟩ := selectOne x hx
  exact ⟨hf, hb, redundant x hb⟩

/-- Discarding the candidate constraint gives the original OCP-CBF. -/
theorem projected (T : ℝ) (hT : 0 < T) : (data T hT).IsFeasible :=
  (augmentedFromFeedback T hT).isFeasible

/-- The reverse implication uses inclusion on the safe set. -/
theorem sameFeasibility (T : ℝ) (hT : 0 < T) :
    (data T hT).IsFeasibleWithRow (plant.cbfRow ψ id) ↔ (data T hT).IsFeasible :=
  (data T hT).isFeasibleWithRow_iff_of_redundant _ le_rfl (fun _ h ↦ h.le)
    (fun x _ ↦ redundant x)

/-- Recover a single path with an applied input satisfying both inequalities. -/
theorem realized (T : ℝ) (hT : 0 < T) :
    ∃ (k : ℝ × ℝ → ℝ) (y : ℝ → ℝ), y 0 = 0 ∧
      IsSolutionOn (plant.closedLoop k) y (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, k (t, y t) ∈ plant.safeInputs id id (y t) ∩
        plant.safeInputs ψ id (y t) := by
  have h := (sameFeasibility T hT).mpr (feasibleFromFeedback T hT)
  obtain ⟨k, y, he, hy, rows⟩ := ((data T hT).isFeasibleWithRow_iff_realized _).mp h
  refine ⟨k, y, he, hy, fun t ht ↦ ?_⟩
  obtain ⟨hb, hp⟩ := rows t ht
  exact ⟨hb, hb.1, mem_cbfRow_iff.mp hp⟩

end

end IntegralDemo.Feasibility

namespace IntegralDemo.Feasibility

noncomputable section

open Filter Topology

/-- On the negative half-line add x². At the boundary the new term is o(x). -/
def χ (x : ℝ) := ψ x + min x 0 * x

def altered (x u : ℝ) := ψ x + min x 0 * x * u

theorem sameOnRay : EqOn ψ χ (Ici 0) := by
  intro x hx
  simp [χ, min_eq_right (mem_Ici.mp hx)]

theorem differentNearZero : ¬ ψ =ᶠ[𝓝 0] χ := by
  intro he
  obtain ⟨a, b, h, heq⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | ψ x = χ x} ∈ 𝓝 0 from he)
  obtain ⟨x, ha, hx⟩ := exists_between h.1
  have hh : ψ x = χ x := heq ⟨ha, hx.trans h.2⟩
  rw [χ, min_eq_left hx.le] at hh
  exact (lt_add_of_pos_right _ (mul_self_pos.mpr hx.ne)).ne hh

private theorem extensionDiff : ∀ x ∈ Ici (0 : ℝ), DifferentiableAt ℝ χ x := by
  intro x hx
  have hd : DifferentiableAt ℝ ψ x := differentiableAt_id.add_const 2
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hp
  · have ht : Tendsto (fun x : ℝ ↦ min x 0) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.min (continuous_const (y := (0 : ℝ)))).tendsto 0
    have h : HasFDerivAt (fun x : ℝ ↦ min x 0 * x) (0 : ℝ →L[ℝ] ℝ) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      simpa using ((Asymptotics.isLittleO_one_iff ℝ).mpr ht).mul_isBigO
        (Asymptotics.isBigO_refl (fun t : ℝ ↦ t) (𝓝 0))
    exact hd.add h.differentiableAt
  · apply hd.congr_of_eventuallyEq
    exact (eventually_mem_set.mpr (Ioi_mem_nhds hp)).mono
      fun _ h ↦ (sameOnRay (mem_Ioi.mp h).le).symm

private theorem rayConditions : plant.CandidateConditions id id 1 αf (Ici 0) ψ 1 :=
  ⟨fun x _ ↦ conditions.residual x (mem_univ _),
    conditions.degree.mono (subset_univ _) ⟨0, self_mem_Ici⟩,
    fun x _ ↦ conditions.drift x (mem_univ _), conditions.pos,
    fun x _ ↦ conditions.parallel x (mem_univ _), conditions.zero⟩

theorem alteredAgrees : EqOn altered (fun x _ ↦ ψ x) (Ici 0) := by
  intro x hx
  funext u
  simp [altered, min_eq_right (mem_Ici.mp hx)]

/-- Two admissible inputs distinguish the rewritten expression outside the domain. -/
theorem outside : ψ (-1) ≠ χ (-1) ∧ altered (-1) 0 ≠ altered (-1) 1 := by
  simp [χ, altered]

theorem globalFailure : ¬ plant.IsCandidateOn id id 1 αf (Ici 0) altered := by
  intro h
  rcases h.2 with hd | ⟨f, he, _⟩
  · obtain ⟨u, v, huv⟩ := hd 0 self_mem_Ici
    apply huv
    rw [alteredAgrees self_mem_Ici]
  · exact outside.2 (by rw [he])

/-- All of Theorem 4.3's state conditions transfer across the closed domain. -/
theorem extensionConditions : plant.CandidateConditions id id 1 αf (Ici 0) χ 1 :=
  rayConditions.congr sameOnRay extensionDiff (uniqueDiffOn_Ici 0)

theorem alteredLocal : plant.IsLocalCandidateOn id id 1 αf (Ici 0) altered :=
  (rayConditions.stateCandidateOn alteredAgrees).localCandidate

/-- Both choices of extension give the same physical constraint, even at zero. -/
theorem rayRows (x : ℝ) (hx : x ∈ Ici 0) :
    plant.lieF ψ x = plant.lieF χ x ∧ plant.lieG ψ x = plant.lieG χ x ∧
      plant.cbfRow ψ id x = plant.cbfRow χ id x ∧
      plant.safeInputs ψ id x = plant.safeInputs χ id x := by
  have hχ : EqOn altered (fun y _ ↦ χ y) (Ici 0) := by
    intro y hy
    simp [alteredAgrees hy, sameOnRay hy]
  have hr := (rayConditions.stateCandidateOn alteredAgrees).sameRow
    (extensionConditions.stateCandidateOn hχ) hx (uniqueDiffOn_Ici 0 x hx)
  exact ⟨hr.drift, hr.control,
    (sameCandidateRowAt_iff_cbfRow_eq (S := plant) (αu := id) hr.value).mp hr,
    hr.safeInputs id⟩

end

end IntegralDemo.Feasibility
