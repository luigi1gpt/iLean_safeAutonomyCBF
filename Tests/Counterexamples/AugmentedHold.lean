module

import ILeanSafeAutonomyCBF.HOCBF.InitialGains
import ILeanSafeAutonomyCBF.Learning.AugmentedHold
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 105. A unique optimum loses both hard rows on a hold

The two first-order rows coincide. Zero is a common witness on the entire
core, but the CLF cost selects full braking at x = 0.04. While holding this
input, the row test fails immediately, physical safety is lost after 0.04,
and even the best admissible input fails at the next QP for steps above 0.08.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning SafeAutonomyCBF.ControlAffineSystem

namespace AugmentedHoldCounterexample

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f := fun _ ↦ 0
  g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  inputs := Icc (-1) 1
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def C : StateClassifier ℝ Unit := ⟨fun _ ↦ id, fun _ ↦ 1, fun _ _ r ↦ 25 * r⟩

def O (x₀ Δ : ℝ) (hΔ : 0 < Δ) : Online Unit ℝ ℝ Unit where
  S := S
  τ := SampledData.Schedule.periodic 0 Δ hΔ
  steps := 1
  initial := x₀
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 25
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ 12.5 * x ^ 2
  rate := 100
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem regular : C.Regular S := by
  refine ⟨fun _ ↦ ?_, ?_, fun _ _ _ _ h ↦ mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : (0 : ℝ) ≤ 25) h.le⟩
  · change S.HasHOCBFChain (id ∘ Prod.snd) (fun _ r ↦ 25 * r) 1 0
    refine ⟨?_, fun _ _ _ ↦ contDiff_snd.contDiffAt, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · apply hasTimeRelativeDegreeOn_autonomous_iff.mpr
      refine ⟨(nonempty_Ici.prod univ_nonempty).image _, Nat.one_pos, ?_, ?_, ?_⟩
      · intro i hi z _
        obtain rfl : i = 0 := by omega
        exact differentiableAt_id
      · intro i hi
        omega
      · intro z _ he
        have hh : S.lieG id z 1 = 0 := DFunLike.congr_fun he 1
        simp [lieG, S, fderiv_id] at hh
    · exact fun _ _ ↦ Or.inr ⟨classKOn_linearGain (by norm_num : (0 : ℝ) < 25) _,
        (differentiable_id.const_mul (25 : ℝ)).differentiableOn⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      exact differentiableAt_snd
    · intro i hi
      omega
  · intro j i l h
    change i + l + 1 < 1 at h
    omega

theorem core (x : ℝ) : x ∈ C.core S ↔ 0 ≤ x := by
  rw [C.core_eq_of_order_one S fun _ ↦ rfl]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem screened {x₀ Δ : ℝ} (hΔ : 0 < Δ) (hx : 0 ≤ x₀) :
    (O x₀ Δ hΔ).InitialOK () := by
  intro _
  refine ⟨Nat.one_pos, ?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  exact hx

theorem tick (x₀ Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) :
    (O x₀ Δ hΔ).τ.tick n = (n : ℝ) * Δ := zero_add _

theorem physical_regular (x₀ Δ : ℝ) (hΔ : 0 < Δ) (r : Trial ℝ ℝ) :
    (O x₀ Δ hΔ).Regular () r where
  scale := fun _ _ _ ↦ (by norm_num : (0 : ℝ) ≤ 25)
  diff := by
    intro j i hi t _
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact differentiableAt_snd
  lower := by
    intro j i hi
    change i + 1 < 1 at hi
    omega

theorem physical (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x u : ℝ) :
    (O x₀ Δ hΔ).value () () (t, x) u = u + 25 * x := by
  have hpower : powerGain 25 1 x = 25 * x := by
    unfold powerGain
    split <;> simp
  change fderiv ℝ Prod.snd (t, x) (1, 0) + powerGain 25 1 x +
    fderiv ℝ (fun z : ℝ ↦ z) x u = _
  rw [hpower, hasFDerivAt_snd.fderiv, fderiv_fun_id]
  change (0 : ℝ) + 25 * x + u = _
  ring

theorem learned (x u : ℝ) :
    S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) x u = u + 25 * x := by
  rw [show C.order () = 1 from rfl, autonomousValue, Nat.sub_self,
    Finset.sum_range_zero, add_zero]
  change fderiv ℝ id x 0 + fderiv ℝ id x u + 25 * x = _
  rw [fderiv_id, map_zero, zero_add]
  rfl

theorem joint (x u : ℝ) : u ∈ C.jointInputs S x ↔ u ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ u + 25 * x := by
  constructor
  · rintro ⟨hu, h⟩
    exact ⟨hu, (learned x u) ▸ (h ()).2⟩
  · rintro ⟨hu, h⟩
    exact ⟨hu, fun _ ↦ ⟨hu, (learned x u).symm ▸ h⟩⟩

theorem static_witness (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x : ℝ) (hx : x ∈ C.core S) :
    (0 : ℝ) ∈ C.jointInputs S x ∧ ∀ j, 0 ≤ (O x₀ Δ hΔ).value () j (t, x) 0 := by
  have h : 0 ≤ 0 + 25 * x := by linarith [(core x).mp hx]
  refine ⟨(joint x 0).mpr ⟨⟨by norm_num, zero_le_one⟩, h⟩, ?_⟩
  rintro ⟨⟩
  rwa [physical]

theorem point (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x : ℝ) :
    ((O x₀ Δ hΔ).augmented () C (t, x)).IsFeasible ↔ -0.04 ≤ x := by
  rw [Online.augmented_isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hr⟩
    specialize hr ()
    rw [physical] at hr
    linarith [show u ≤ 1 from hu.1.2]
  · intro hx
    refine ⟨1, (joint x 1).mpr ⟨⟨by norm_num, le_rfl⟩, by linarith⟩, ?_⟩
    rintro ⟨⟩
    rw [physical]
    linarith

theorem ode (x a d : ℝ) : IsSolutionOn (S.closedLoop fun _ ↦ -1)
    (fun t ↦ x - t) (Icc a d) := by
  intro t _
  change HasDerivWithinAt (fun s ↦ x - s) (0 + -1) _ t
  rw [zero_add]
  exact ((hasDerivAt_id' t).const_sub x).hasDerivWithinAt

theorem clf (x₀ Δ : ℝ) (hΔ : 0 < Δ) (x u : ℝ) :
    S.clfValue (O x₀ Δ hΔ).V (O x₀ Δ hΔ).rate x u = 25 * x * u + 1250 * x ^ 2 := by
  have hV : HasDerivAt (fun v : ℝ ↦ 12.5 * v ^ 2) (25 * x) x := by
    convert! ((hasDerivAt_id' x).pow 2).const_mul 12.5 using 1
    norm_num
    ring
  change fderiv ℝ (fun v : ℝ ↦ 12.5 * v ^ 2) x 0 +
    fderiv ℝ (fun v : ℝ ↦ 12.5 * v ^ 2) x u + 100 * (12.5 * x ^ 2) = _
  rw [hV.hasFDerivAt.fderiv]
  simp
  ring

theorem feasible (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x : ℝ) (z : ℝ × ℝ) :
    ((O x₀ Δ hΔ).augmented () C (t, x)).Feasible z ↔
      z.1 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ z.1 + 25 * x ∧ 25 * x * z.1 + 1250 * x ^ 2 ≤ z.2 := by
  rw [Online.augmented_feasible_iff, Online.feasible_iff, ← clf x₀ Δ hΔ]
  constructor
  · rintro ⟨⟨hu, _, hs⟩, hr⟩
    exact ⟨hu, ((joint x z.1).mp hr).2, hs⟩
  · rintro ⟨hu, hr, hs⟩
    refine ⟨⟨hu, ?_, hs⟩, (joint x z.1).mpr ⟨hu, hr⟩⟩
    rintro ⟨⟩
    rwa [physical]

theorem cost (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x : ℝ) (z : ℝ × ℝ) :
    ((O x₀ Δ hΔ).augmented () C (t, x)).cost z = z.1 ^ 2 + z.2 ^ 2 := by
  change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

def decision (x : ℝ) : ℝ × ℝ := (-1, 1250 * x ^ 2 - 25 * x)

/-- For any feasible pair, the objective gap dominates the squared
distance to the proposed optimum. -/
theorem gap (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x : ℝ) (hx : 0.04 ≤ x) (z : ℝ × ℝ)
    (hz : ((O x₀ Δ hΔ).augmented () C (t, x)).Feasible z) :
    1 + (decision x).2 ^ 2 + (z.1 + 1) ^ 2 + (z.2 - (decision x).2) ^ 2 ≤
      z.1 ^ 2 + z.2 ^ 2 := by
  obtain ⟨hu, _, hδ⟩ := (feasible x₀ Δ hΔ t x z).mp hz
  have hu' : 0 ≤ z.1 + 1 := by linarith [hu.1]
  have hd : 1 ≤ (decision x).2 := by
    change 1 ≤ 1250 * x ^ 2 - 25 * x
    nlinarith [sq_nonneg (x - 0.04)]
  have hdiff : z.1 + 1 ≤ z.2 - (decision x).2 := by
    change z.1 + 1 ≤ z.2 - (1250 * x ^ 2 - 25 * x)
    linarith only [hδ, mul_nonneg (show 0 ≤ 25 * x - 1 by linarith) hu']
  have hmul := mul_nonneg (sub_nonneg.mpr hd) (hu'.trans hdiff)
  linarith only [hmul, hdiff]

theorem optimal (x₀ Δ : ℝ) (hΔ : 0 < Δ) (t x : ℝ) (hx : 0.04 ≤ x) (z : ℝ × ℝ) :
    ((O x₀ Δ hΔ).augmented () C (t, x)).IsOptimal z ↔ z = decision x := by
  have hd : ((O x₀ Δ hΔ).augmented () C (t, x)).Feasible (decision x) := by
    rw [feasible]
    change -1 ∈ Icc (-1 : ℝ) 1 ∧ 0 ≤ -1 + 25 * x ∧
      25 * x * -1 + 1250 * x ^ 2 ≤ 1250 * x ^ 2 - 25 * x
    exact ⟨⟨le_rfl, by norm_num⟩, by linarith, by linarith⟩
  constructor
  · intro h
    have hc := h.2 _ hd
    rw [cost, cost] at hc
    change z.1 ^ 2 + z.2 ^ 2 ≤ (-1 : ℝ) ^ 2 + (decision x).2 ^ 2 at hc
    have hg := gap x₀ Δ hΔ t x hx z h.1
    apply Prod.ext
    · change z.1 = -1
      nlinarith only [hc, hg, sq_nonneg (z.2 - (decision x).2), sq_nonneg (z.1 + 1)]
    · nlinarith only [hc, hg, sq_nonneg (z.2 - (decision x).2), sq_nonneg (z.1 + 1)]
  · rintro rfl
    refine ⟨hd, ?_⟩
    intro w hw
    rw [cost, cost]
    change (-1 : ℝ) ^ 2 + (decision x).2 ^ 2 ≤ _
    linarith only [gap x₀ Δ hΔ t x hx w hw, sq_nonneg (w.1 + 1), sq_nonneg (w.2 - (decision x).2)]

/-- The same unique decision and physical trajectory work for every
positive sampling period. -/
def run : Trial ℝ ℝ where
  x t := 0.04 - t
  z _ := (-1, 1)

variable {Δ : ℝ} (hΔ : 0 < Δ)

theorem unique (t : ℝ) (z : ℝ × ℝ) :
    ((O 0.04 Δ hΔ).augmented () C (t, 0.04)).IsOptimal z ↔ z = (-1, 1) := by
  rw [optimal _ _ _ _ _ le_rfl, show decision 0.04 = (-1, 1) by norm_num [decision]]

theorem starts :
    (O 0.04 Δ hΔ).InitialOK () ∧ (0.04 : ℝ) ∈ C.core S ∧ (0.04 : ℝ) ∈ C.accepted :=
  ⟨screened hΔ (by norm_num), (core _).mpr (by norm_num), fun _ ↦ (by norm_num : (0 : ℝ) ≤ 0.04)⟩

theorem window : (O 0.04 Δ hΔ).Window () (some C) 0.04 run 1 where
  start := by simp [run, tick]
  optimal := by
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [show run.x ((O 0.04 Δ hΔ).τ.tick 0) = 0.04 by simp [run, tick]]
    exact (unique hΔ _ _).mpr rfl
  ode := fun _ _ ↦ ode _ _ _

/-- All optimal one-hold windows coincide on the closed segment. -/
theorem forced {r : Trial ℝ ℝ} (h : (O 0.04 Δ hΔ).Window () (some C) 0.04 r 1) :
    r.z 0 = (-1, 1) ∧ EqOn r.x run.x (Icc 0 Δ) := by
  have hw := window hΔ
  have ho := h.optimal 0 Nat.one_pos
  rw [h.start] at ho
  have hz := (unique hΔ _ _).mp ho
  have hd := h.ode 0 Nat.one_pos
  rw [hz] at hd
  have he := constantInput_unique hd (hw.ode 0 Nat.one_pos) (h.start.trans hw.start.symm)
  refine ⟨hz, ?_⟩
  simpa only [Nat.zero_add, tick, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] using he

theorem residuals (t : ℝ) :
    (O 0.04 Δ hΔ).value () () (t, run.x t) (run.z 0).1 = -25 * t ∧
    S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (run.x t) (run.z 0).1 = -25 * t := by
  rw [physical, learned]
  constructor <;> change -1 + 25 * (0.04 - t) = _ <;> ring

theorem both_negative {t : ℝ} (ht : 0 < t) :
    (O 0.04 Δ hΔ).value () () (t, run.x t) (run.z 0).1 < 0 ∧
    S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (run.x t) (run.z 0).1 < 0 := by
  rw [(residuals hΔ t).1, (residuals hΔ t).2]
  constructor <;> linarith

theorem safe_iff : (O 0.04 Δ hΔ).Safe run ↔ Δ ≤ 0.04 := by
  unfold Online.Safe
  change (∀ t ∈ Icc ((O 0.04 Δ hΔ).τ.tick 0) ((O 0.04 Δ hΔ).τ.tick 1),
    ∀ _ : Unit, 0 ≤ 0.04 - t) ↔ _
  simp only [tick, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul]
  exact ⟨fun h ↦ sub_nonneg.mp (h _ (right_mem_Icc.mpr hΔ.le) ()),
    fun h _ ht _ ↦ sub_nonneg.mpr (ht.2.trans h)⟩

theorem core_iff (t : ℝ) : run.x t ∈ C.core S ↔ t ≤ 0.04 := by
  rw [core]
  exact sub_nonneg

theorem successor :
    ((O 0.04 Δ hΔ).augmented () C (Δ, run.x Δ)).IsFeasible ↔ Δ ≤ 0.08 := by
  rw [point]
  change -0.04 ≤ 0.04 - Δ ↔ _
  constructor <;> intro h <;> linarith

/-- Both residuals attain the same maximum at input +1 at every restart. -/
theorem best_residuals :
    IsGreatest ((O 0.04 Δ hΔ).value () () (Δ, run.x Δ) '' S.inputs) (2 - 25 * Δ) ∧
    IsGreatest (S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (run.x Δ) '' S.inputs)
      (2 - 25 * Δ) := by
  have h : IsGreatest ((fun u ↦ u + 25 * run.x Δ) '' S.inputs) (2 - 25 * Δ) := by
    refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩, ?_⟩
    · change 1 + 25 * (0.04 - Δ) = _
      ring
    · rintro _ ⟨u, hu, rfl⟩
      change u + 25 * (0.04 - Δ) ≤ _
      linarith [show u ≤ 1 from hu.2]
  rw [funext (physical 0.04 Δ hΔ Δ (run.x Δ)), funext (learned (run.x Δ))]
  exact ⟨h, h⟩

theorem boundary_safe :
    (O 0.04 0.04 (by norm_num)).Safe run ∧ run.x 0.04 = 0 ∧
    run.x 0.04 ∈ C.core S ∧
    ((O 0.04 0.04 (by norm_num)).augmented () C (0.04, run.x 0.04)).IsFeasible :=
  ⟨(safe_iff _).mpr le_rfl, sub_self _, (core_iff _).mpr le_rfl,
    (successor _).mpr (by norm_num)⟩

theorem boundary_feasible :
    ¬ (O 0.04 0.08 (by norm_num)).Safe run ∧ run.x 0.08 = -0.04 ∧
    run.x 0.08 ∉ C.core S ∧
    ((O 0.04 0.08 (by norm_num)).augmented () C (0.08, run.x 0.08)).IsFeasible ∧
    ∀ u ∈ S.inputs, (u ∈ C.jointInputs S (run.x 0.08) ↔ u = 1) := by
  refine ⟨mt (safe_iff _).mp (by norm_num), by norm_num [run],
    mt (core_iff _).mp (by norm_num), (successor _).mpr le_rfl, ?_⟩
  intro u hu
  change u ∈ Icc (-1 : ℝ) 1 at hu
  rw [joint, and_iff_right hu, show run.x 0.08 = -0.04 by norm_num [run]]
  constructor <;> intro h <;> linarith [show u ≤ 1 from hu.2]

def A := O 0.04 0.1 (by norm_num)

/-- Even allowing the actuator to switch at the next sample, both best
residuals are negative. -/
theorem endpoint :
    run.x 0.1 = -0.06 ∧ run.x 0.1 ∉ C.core S ∧ ¬ A.Safe run ∧
    IsGreatest (A.value () () (0.1, run.x 0.1) '' S.inputs) (-0.5) ∧
    IsGreatest (S.autonomousValue (C.H ()) (C.gain ()) (C.order ()) (run.x 0.1) '' S.inputs)
      (-0.5) ∧ ¬ (A.augmented () C (0.1, run.x 0.1)).IsFeasible := by
  have hb := best_residuals (Δ := 0.1) (by norm_num)
  rw [show (2 : ℝ) - 25 * 0.1 = -0.5 by norm_num] at hb
  unfold A
  exact ⟨by norm_num [run], mt (core_iff _).mp (by norm_num),
    mt (safe_iff _).mp (by norm_num), hb.1, hb.2, mt (successor _).mp (by norm_num)⟩

/-- The failure cannot be avoided by changing a tie breaker or the
representation of the trajectory. -/
theorem all_fail {r : Trial ℝ ℝ} (h : A.Window () (some C) 0.04 r 1) :
    r.x (A.τ.tick 1) = -0.06 ∧
    ¬ (A.augmented () C (A.τ.tick 1, r.x (A.τ.tick 1))).IsFeasible := by
  have he := (forced (by norm_num : (0 : ℝ) < 0.1) h).2
  rw [show A.τ.tick 1 = 0.1 by simp [A, tick], he (right_mem_Icc.mpr (by norm_num))]
  exact ⟨endpoint.1, endpoint.2.2.2.2.2⟩

theorem records : A.feedbackLabel () 1 (some C) 0.04 1 1 ∧
    A.feedbackLabel () 2 (some C) 0.04 (-1) 2 := by
  have h : A.Window () (some C) 0.04 run 1 := window (by norm_num)
  exact ⟨h.label Nat.one_pos, 1, by decide, rfl, run, h.start, h.optimal, h.ode,
    .inr ⟨rfl, (all_fail h).2⟩⟩

theorem witness (x₀ Δ : ℝ) (hΔ : 0 < Δ) : (O x₀ Δ hΔ).CoreWitness () C :=
  fun i _ x hx ↦ ⟨0, static_witness x₀ Δ hΔ ((O x₀ Δ hΔ).τ.tick i) x hx⟩

/-- Even on the shorter safe segments, neither row holds throughout.
This distinguishes a sufficient reserve from a necessary safety test. -/
theorem short (hs : Δ ≤ 0.04) :
    (O 0.04 Δ hΔ).Safe run ∧
    (∀ t ∈ Icc 0 Δ, run.x t ∈ C.core S) ∧
    ((O 0.04 Δ hΔ).augmented () C (Δ, run.x Δ)).IsFeasible ∧
    (¬ ∀ t ∈ Icc 0 Δ, 0 ≤ (O 0.04 Δ hΔ).value () () (t, run.x t) (run.z 0).1) ∧
    (¬ ∀ t ∈ Icc 0 Δ, (run.z 0).1 ∈ C.jointInputs S (run.x t)) := by
  have ht := right_mem_Icc.mpr hΔ.le
  have hn := both_negative hΔ hΔ
  exact ⟨(safe_iff hΔ).mpr hs, fun t h ↦ (core_iff t).mpr (h.2.trans hs),
    (successor hΔ).mpr (by linarith), fun h ↦ hn.1.not_ge (h _ ht),
    fun h ↦ hn.2.not_ge (((h _ ht).2 ()).2)⟩

theorem no_margins :
    ¬ (O 0.04 Δ hΔ).HoldMargins () C 0 run.x (run.z 0).1 := by
  intro hm
  have ht : Δ ∈ Icc ((O 0.04 Δ hΔ).τ.tick 0) ((O 0.04 Δ hΔ).τ.tick (0 + 1)) := by
    simpa [tick] using hΔ.le
  exact (both_negative hΔ hΔ).1.not_ge ((hm.physical ()).nonneg ht)

/-- No choice of a domain containing the initial state can satisfy
the local continuation condition for this sampling period. -/
theorem no_advance {D : ℕ → Set ℝ} (hd : 0.04 ∈ D 0) :
    ¬ (O 0.04 Δ hΔ).SafeAdvance () C D := by
  intro hs
  have hw := window hΔ
  obtain ⟨x, h0, hx, hm, _⟩ := hs 0 Nat.one_pos 0.04 hd (starts hΔ).2.1 (run.z 0)
    ((unique hΔ _ _).mpr rfl)
  have he := constantInput_unique hx (hw.ode 0 Nat.one_pos) (h0.trans hw.start.symm)
  have ht : Δ ∈ Icc ((O 0.04 Δ hΔ).τ.tick 0) ((O 0.04 Δ hΔ).τ.tick (0 + 1)) := by
    simpa [tick] using hΔ.le
  have h := (hm.physical ()).nonneg ht
  rw [he ht] at h
  exact (both_negative hΔ hΔ).1.not_ge h

end

end AugmentedHoldCounterexample
