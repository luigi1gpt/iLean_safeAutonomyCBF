module

import ILeanSafeAutonomyCBF.Recovery.Robust
import ILeanSafeAutonomyCBF.Synthesis.RecoveryCost
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 177. Bounded support does not certify the nominal rate

One sample z is held for the entire experiment. At each time the marginal
is uniform on [-3,-2]. The plant starts on the boundary at time −1. From
time 0 the maximum nominal growth is 1 but every legal input loses at
least one unit of barrier value per unit time.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.FreeOCP MeasureTheory ProbabilityTheory

namespace Counterexamples.RecoveryNoise

noncomputable section

def support : Set ℝ := Icc (-3) (-2)

def law : Measure ℝ := volume.restrict support

theorem uniform_time (t : ℝ) : pdf.IsUniform (fun z ↦ (fun _ : ℝ ↦ z) t) support law := by
  change pdf.IsUniform id support law
  refine ⟨measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  norm_num [law, ProbabilityTheory.cond, support, Real.volume_Icc]

theorem probability : IsProbabilityMeasure law := by
  refine ⟨?_⟩
  norm_num [law, support, Real.volume_Icc]

def plant : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def original : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := plant
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  states := InputBox.scalar (-5) 5
  X := univ
  t₀ := -1
  initial := 0
  target := 2
  b _ := id
  smooth _ := contDiff_id
  C _ u _ := (u - 1) ^ 2
  nonneg _ _ _ := sq_nonneg _

def plan : Plan ℝ ℝ := ⟨1, fun t ↦ t + 1, fun _ ↦ 1⟩

theorem degree : plant.HasRelativeDegreeOn id univ 1 := by
  refine ControlAffineSystem.hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro x _ h
  have he := DFunLike.congr_fun h 1
  norm_num [plant, ControlAffineSystem.lieG] at he

theorem planning : original.IsOptimal 0 plan := by
  have hf : original.Feasible plan := by
    refine ⟨⟨by norm_num [original, plan], by norm_num [original, plan], ?_, ?_,
      fun _ _ ↦ mem_univ _, ?_, ?_⟩, by norm_num [plan, original]⟩
    · intro t _
      simpa [plan, original, plant, ControlAffineSystem.closedLoop] using
        ((hasDerivAt_id' t).add_const 1).hasDerivWithinAt (s := Icc original.t₀ plan.T)
    · exact fun _ _ ↦ InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩
    · intro t ht
      change t ∈ Icc (-1 : ℝ) 1 at ht
      apply InputBox.mem_scalar.mpr
      change -5 ≤ t + 1 ∧ t + 1 ≤ 5
      constructor <;> linarith [ht.1, ht.2]
    · intro _ t ht
      change 0 ≤ t + 1
      linarith [show -1 ≤ t from ht.1]
  refine ⟨⟨hf, ?_⟩, fun q hq ↦ ?_⟩
  · simp only [CostIntegrable, original, plan, sub_self]
    exact intervalIntegrable_const
  · have hz : original.cost 0 plan = 0 := by simp [cost, effort, original, plan]
    rw [hz, cost, zero_mul, zero_add]
    exact intervalIntegral.integral_nonneg_of_forall hq.1.time.le fun t ↦ original.nonneg _ _ t

/-- The same input gives a physical noisy execution from time −1. -/
def path (z : ℝ) : Plan ℝ ℝ := ⟨1, fun t ↦ (1 + z) * (t + 1), fun _ ↦ 1⟩

def P (z : ℝ) : FreeOCP ℝ ℝ Unit Unit Unit :=
  { original with t₀ := 0, initial := 1 + z }

def D (z : ℝ) : (P z).Tracking where
  plan := plan
  time := zero_lt_one
  w _ := z
  high _ := (P z).hardInputs HardSpec.unitLinear 0

def j : HardRow Unit Unit := .inl ()

theorem prior (z : ℝ) :
    (path z).x (-1) = original.initial ∧
    IsSolutionOn (fun q ↦ plant.closedLoop (fun _ ↦ 1) q + z) (path z).x (Icc (-1) 1) := by
  refine ⟨by simp [path, original], ?_⟩
  intro t _
  simpa [path, plant, ControlAffineSystem.closedLoop] using
    (((hasDerivAt_id' t).add_const 1).const_mul (1 + z)).hasDerivWithinAt
      (s := Icc (-1 : ℝ) 1)

theorem execution (z : ℝ) : (D z).Execution (path z) :=
  ⟨rfl, by simp [P, path], (prior z).2.mono (Icc_subset_Icc (by norm_num [P]) le_rfl)⟩

theorem bounds {z t : ℝ} (hz : z ∈ support) (ht : t ∈ Icc (0 : ℝ) 1) :
    -4 ≤ (path z).x t ∧ (path z).x t ≤ -1 := by
  change -4 ≤ (1 + z) * (t + 1) ∧ (1 + z) * (t + 1) ≤ -1
  change -3 ≤ z ∧ z ≤ -2 at hz
  constructor
  · nlinarith [hz.1, ht.2, mul_nonneg (by linarith : 0 ≤ z + 3) ht.1]
  · nlinarith [hz.2, ht.1, mul_nonpos_of_nonpos_of_nonneg
      (by linarith : z + 2 ≤ 0) ht.1]

def F (r x : ℝ) : ℝ := x - (x - r) * x

theorem consistent (x : ℝ) : F x x = x := by simp [F]

def R (q : ℝ × ℝ) : ℝ := F (q.1 + 1) q.2

def spec : OCBFSpec ℝ Unit Unit where
  rows := HardSpec.unitLinear
  output := ContinuousLinearMap.id ℝ ℝ
  target := R
  rate := 1 / 2
  rate_pos := by norm_num
  weight := 1
  nonneg := zero_le_one

theorem derivative (t x : ℝ) :
    fderiv ℝ R (t, x) (1, 1) = 1 - (x - (t + 1)) := by
  have hx := hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x))
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := (t, x))
  have hd := hx.sub ((hx.sub (ht.add_const 1)).mul hx)
  unfold R F
  erw [hd.fderiv]
  simp

theorem soft {x : ℝ} (z t : ℝ) (hx : -4 ≤ x ∧ x ≤ -1) :
    ((D z).ocbf spec t x).residual 1 ≤ 0 := by
  rw [Tracking.ocbf_residual]
  have he : MovingTarget.error spec.output spec.target (t, x) = (x - (t + 1)) * x := by
    change x - (x - (x - (t + 1)) * x) = _
    ring
  have hn : MovingTarget.nominal (P z).sys spec.output spec.target (t, x) 1 = x - (t + 1) := by
    unfold MovingTarget.nominal
    change 0 + 1 - fderiv ℝ R (t, x) (1, 0 + 1) = _
    rw [zero_add, derivative]
    ring
  rw [he, hn]
  have hs : 2 + x / 2 ≥ 0 := by linarith [hx.1]
  change 2 * _ * _ + (1 / 2 : ℝ) * _ ^ 2 + 2 * _ * 0 ≤ 0
  convert mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x - (t + 1)))
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2] : x ≤ 0) hs) using 1
  ring

def Q (z K t x : ℝ) := (D z).recoveryQP spec j K t x

theorem rate (z K t x u : ℝ) : (Q z K t x).rate u = u := by
  change fderiv ℝ id x (0 + u) = u
  simp

theorem others (z t : ℝ) {x : ℝ} (hx : -4 ≤ x ∧ x ≤ -1) :
    ∀ i, i ≠ j → (1 : ℝ) ∈ (Tracking.hardRow (P z) spec t x i).inputs := by
  intro i hi
  rw [Tracking.hardRow_iff]
  change _ * 0 ≤ (P z).hardValue HardSpec.unitLinear i t x 1
  rw [mul_zero, hardValue_unitLinear]
  have hd := hasFDerivAt_id (𝕜 := ℝ) x
  rcases i with _ | _ | _
  · exact (hi rfl).elim
  · change 0 ≤ fderiv ℝ (fun y : ℝ ↦ 5 - y) x (0 + 1) + (5 - x)
    erw [(hd.const_sub 5).fderiv]
    simp
    linarith [hx.2]
  · change 0 ≤ fderiv ℝ (fun y : ℝ ↦ y - -5) x (0 + 1) + (x - -5)
    erw [(hd.sub_const (-5)).fderiv]
    simp
    linarith [hx.1]

theorem feasible (z K t : ℝ) {x : ℝ} (hx : -4 ≤ x ∧ x ≤ -1) :
    (Q z K t x).Feasible ((1, 0), 1) :=
  ((D z).recovery_feasible_iff spec j K t x 1 0 1).mpr
    ⟨⟨InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩, others z t hx⟩, soft z t hx,
      zero_lt_one, (rate z K t x 1).ge⟩

theorem ceiling {z K t x u δ c : ℝ} (h : (Q z K t x).Feasible ((u, δ), c)) : c ≤ 1 :=
  h.2.2.trans ((rate z K t x u).le.trans (InputBox.mem_scalar.mp h.1.1.1).2)

theorem point (z t : ℝ) {K x : ℝ} (hK : 0 < K) (hx : -4 ≤ x ∧ x ≤ -1) :
    (Q z K t x).IsOptimal ((1, 0), 1) := by
  refine ⟨feasible z K t hx, ?_⟩
  rintro ⟨⟨u, δ⟩, c⟩ h
  change ‖(1 : ℝ) - 1‖ ^ 2 + 1 * 0 ^ 2 - K * 1 ≤
    ‖u - 1‖ ^ 2 + 1 * δ ^ 2 - K * c
  refine sub_le_sub ?_ (mul_le_mul_of_nonneg_left (ceiling h) hK.le)
  simpa using add_nonneg (sq_nonneg ‖u - 1‖) (sq_nonneg δ)

theorem valid {z : ℝ} (hz : z ∈ support) (K : ℝ) :
    (D z).ValidRecovery spec j K (path z) 0 (fun _ ↦ 1) := by
  refine ⟨execution z, fun _ _ ↦ mem_univ _, fun t ht ↦ feasible z K t (bounds hz ht),
    intervalIntegrable_const (c := ‖(1 : ℝ) - 1‖ ^ 2),
    intervalIntegrable_const (c := (0 : ℝ) ^ 2), intervalIntegrable_const, ?_⟩
  change IntervalIntegrable (fun t ↦ (Q z K t ((path z).x t)).rate 1) _ _ _
  simp only [rate]
  exact intervalIntegrable_const

theorem integral {z K : ℝ} (hz : z ∈ support) (hK : 0 < K) :
    (D z).RecoveryOptimal spec j K (path z) 0 (fun _ ↦ 1) := by
  apply (valid hz K).optimal_of_max_growth hK
  · simp [Tracking.jointCost, D, path, Tracking.reference, plan]
  · intro q η r hq
    exact intervalIntegral.integral_mono_on zero_le_one hq.growth intervalIntegrable_const
      fun t ht ↦ ceiling (z := z) (K := K) (t := t) (x := q.x t) (u := q.u t) (δ := η t)
        (hq.rows t (hq.execution.horizon.symm ▸ ht))

theorem loss {z u : ℝ} (hz : z ∈ support) (hu : u ∈ plant.inputs) (x : ℝ) :
    Recovery.actual plant id x u z ≤ -1 := by
  have h₁ : z ≤ -2 := hz.2
  have h₂ : u ≤ 1 := (InputBox.mem_scalar.mp hu).2
  simp [Recovery.actual, Recovery.nominal, plant]
  linarith

theorem no_recovery {z : ℝ} (hz : z ∈ support) {p : Plan ℝ ℝ} (hp : (D z).Execution p)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, p.u t ∈ plant.inputs) :
    ∀ t ∈ Icc (0 : ℝ) 1, p.x t ≤ -1 - t := by
  have hT : p.T = 1 := hp.horizon
  have hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt p.x (p.u t + z) (Icc (0 : ℝ) 1) t := by
    have hs := hp.solution
    rw [hT] at hs
    intro t ht
    simpa [Tracking.field, D, P, original, plant, ControlAffineSystem.closedLoop]
      using! hs t ht
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s ↦ p.x s + s) (p.u t + z + 1) (Icc (0 : ℝ) 1) t :=
    (hx t ht).add (hasDerivWithinAt_id t _)
  have hm : AntitoneOn (fun s ↦ p.x s + s) (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ p.u t + z + 1)
      (convex_Icc 0 1) (fun t ht ↦ (hd t ht).continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have h := loss hz (hu t (interior_subset ht)) (p.x t)
    simp [Recovery.actual, Recovery.nominal, plant] at h
    linarith
  intro t ht
  have h := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  have he : p.x 0 = 1 + z := hp.start
  dsimp only at h
  linarith [show z ≤ -2 from hz.2]

/-- With one shared draw, the input keeps satisfying the recovery QP;
even an arbitrary admissible replacement cannot reach zero. -/
def failure (K : ℝ) : Set ℝ :=
  {z | (path z).x (-1) = 0 ∧
    IsSolutionOn (fun q ↦ plant.closedLoop (fun _ ↦ 1) q + z) (path z).x (Icc (-1) 1) ∧
    (D z).RecoveryOptimal spec j K (path z) 0 (fun _ ↦ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      (Q z K t ((path z).x t)).IsOptimal ((1, 0), 1) ∧
      (Q z K t ((path z).x t)).rate 1 = 1 ∧
      Recovery.actual plant id ((path z).x t) 1 z ≤ -1 ∧
      (path z).x t ∈ (P z).states.inputs ∧ (path z).x t ≤ -1) ∧
    ∀ p, (D z).Execution p → (∀ t ∈ Icc (0 : ℝ) 1, p.u t ∈ plant.inputs) →
      ∀ t ∈ Icc (0 : ℝ) 1, p.x t ≤ -1 - t}

theorem failure_on_support {K : ℝ} (hK : 0 < K) : support ⊆ failure K := by
  intro z hz
  refine ⟨(prior z).1, (prior z).2, integral hz hK, ?_, fun _ ↦ no_recovery hz⟩
  intro t ht
  have hx := bounds hz ht
  refine ⟨point z t hK hx, rate .., loss hz (InputBox.mem_scalar.mpr ⟨zero_le_one, le_rfl⟩) _,
    InputBox.mem_scalar.mpr ?_, hx.2⟩
  constructor <;> linarith [hx.1, hx.2]

theorem almost_sure {K : ℝ} (hK : 0 < K) : law (failure K) = 1 := by
  let := probability
  refine le_antisymm prob_le_one ?_
  have hs : law support = 1 := by
    unfold law
    rw [Measure.restrict_apply (show MeasurableSet support from measurableSet_Icc), inter_self]
    norm_num [support, Real.volume_Icc]
  exact hs.ge.trans (measure_mono (failure_on_support hK))

/-- A bounded density, even a time-uniform marginal, gives no guarantee
that nominal growth controls actual growth. The failure event includes
pointwise and integral optimality for every fixed positive reward. -/
theorem counterexample177 :
    original.IsOptimal 0 plan ∧ plant.HasRelativeDegreeOn id univ 1 ∧
    (∀ x, F x x = x) ∧ IsProbabilityMeasure law ∧
    (∀ t, pdf.IsUniform (fun z ↦ (fun _ : ℝ ↦ z) t) support law) ∧
    (∀ z ∈ support, ∀ u ∈ plant.inputs, ∀ x, Recovery.actual plant id x u z ≤ -1) ∧
    ∀ K : ℝ, 0 < K → support ⊆ failure K ∧ law (failure K) = 1 :=
  ⟨planning, degree, consistent, probability, uniform_time,
    fun _ hz _ hu ↦ loss hz hu, fun _ hK ↦ ⟨failure_on_support hK, almost_sure hK⟩⟩

end

end Counterexamples.RecoveryNoise
