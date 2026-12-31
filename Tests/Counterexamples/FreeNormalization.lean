module

import ILeanSafeAutonomyCBF.OptimalControl.Reference
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 169. A horizon-dependent maximum changes the optimizer (§8.1)

For the scalar integrator the input bound makes one the earliest arrival.
The running cost increases after that time. Extending the horizon increases
its maximum enough to reverse the comparison after normalization in (8.6).
-/

open Set SafeAutonomyCBF

namespace Counterexamples.FreeNormalization

noncomputable section

def rate (t : ℝ) : ℝ := 1 + 48 * max 0 (t - 1) ^ 2

theorem rate_pos (t : ℝ) : 0 < rate t := by
  unfold rate
  linarith only [sq_nonneg (max 0 (t - 1))]

theorem rate_continuous : Continuous rate := by
  unfold rate
  fun_prop

theorem rate_mono : Monotone rate := by
  intro s t h
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right h 1)) 2)
    (by norm_num)) _

def model : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def P : FreeOCP ℝ ℝ Unit Unit Unit where
  sys := model
  box := InputBox.scalar 0 1
  inputs_eq := rfl
  states := InputBox.scalar 0 1
  X := Icc 0 1
  t₀ := 0
  initial := 0
  target := 1
  b _ := id
  smooth _ := contDiff_id
  C _ _ := rate
  nonneg _ _ t := (rate_pos t).le

def line (T u : ℝ) : Plan ℝ ℝ := ⟨T, fun t ↦ u * t, fun _ ↦ u⟩
def A := line 1 1
def B := line (5 / 4) (4 / 5)

theorem integrable (p : Plan ℝ ℝ) : P.CostIntegrable p :=
  rate_continuous.intervalIntegrable 0 p.T

theorem line_valid {T u : ℝ} (hT : 0 < T) (hu : u ∈ Icc (0 : ℝ) 1) (hend : u * T = 1) :
    P.Valid (line T u) := by
  have hx (t : ℝ) (ht : t ∈ Icc 0 T) : u * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hu.1 ht.1, (mul_le_mul_of_nonneg_left ht.2 hu.1).trans_eq hend⟩
  refine ⟨⟨⟨hT, mul_zero u, ?_, fun _ _ ↦ InputBox.mem_scalar.mpr hu, hx,
    fun t ht ↦ InputBox.mem_scalar.mpr (hx t ht), fun _ t ht ↦ (hx t ht).1⟩, hend⟩,
    integrable _⟩
  intro t _
  simpa [ControlAffineSystem.closedLoop, P, model, line] using
    ((hasDerivAt_id' t).const_mul u).hasDerivWithinAt (s := Icc 0 T)

theorem valid_A : P.Valid A :=
  line_valid one_pos ⟨zero_le_one, le_rfl⟩ (one_mul _)

theorem valid_B : P.Valid B :=
  line_valid (by norm_num) (by norm_num) (by norm_num)

/-- The mean value theorem applies even when the admissible input is not constant. -/
theorem earliest {p : Plan ℝ ℝ} (h : P.Feasible p) : 1 ≤ p.T := by
  have hp : 0 < p.T := h.time
  have hd (t : ℝ) (ht : t ∈ Icc 0 p.T) : HasDerivWithinAt p.x (p.u t) (Icc 0 p.T) t := by
    simpa [ControlAffineSystem.closedLoop, P, model] using h.solution t ht
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope p.x p.u hp
    (fun s hs ↦ (hd s hs).continuousWithinAt)
    (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hu : p.u t ≤ 1 := (h.inputs t (Ioo_subset_Icc_self ht) ()).2
  rw [he, h.terminal, show p.x 0 = 0 from h.start, sub_zero, sub_zero, div_le_iff₀ hp,
    one_mul] at hu
  exact hu

/-- The maximum on the entire state, input and time domain is attained at the endpoint. -/
theorem maximum {T : ℝ} (hT : 0 ≤ T) : IsGreatest (P.values T) (rate T) := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, 0, InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩,
    T, right_mem_Icc.mpr hT, rfl⟩, ?_⟩
  rintro _ ⟨_, _, _, _, t, ht, rfl⟩
  exact rate_mono ht.2

theorem scale : P.IsScale rate :=
  fun _ h ↦ ⟨rate_pos _, (maximum h.1.time.le).isLUB⟩

theorem integral_one : (∫ t in (0 : ℝ)..1, rate t) = 1 := by
  have h : EqOn rate (fun _ ↦ 1) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp [rate, max_eq_left (sub_nonpos.mpr ht.2)]
  rw [intervalIntegral.integral_congr h]
  simp

/-- All feasible paths admit the same closed form at a given terminal time. -/
theorem effort {p : Plan ℝ ℝ} (h : P.Feasible p) :
    P.effort p = p.T + 16 * (p.T - 1) ^ 3 := by
  have hd : ∀ t ∈ uIcc 1 p.T, HasDerivAt (fun s ↦ s + 16 * (s - 1) ^ 3) (rate t) t := by
    rw [uIcc_of_le (earliest h)]
    intro t ht
    have d := hasDerivAt_id' t
    convert d.add (((d.sub_const 1).pow 3).const_mul 16) using 1
    simp [rate, max_eq_right (sub_nonneg.mpr ht.1)]
    ring
  change (∫ t in (0 : ℝ)..p.T, rate t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rate_continuous.intervalIntegrable 0 1) (rate_continuous.intervalIntegrable 1 p.T),
    integral_one, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (rate_continuous.intervalIntegrable _ _)]
  ring

/-- Both choices of the time weight have exactly the earliest arrivals as minimizers. -/
theorem weighted_optimal_iff {w : ℝ → ℝ} (h₁ : w 1 = 1) (hw : ∀ t ≥ 1, 1 ≤ w t)
    (p : Plan ℝ ℝ) :
    P.Minimizes (fun q ↦ P.cost (w q.T) q) p ↔ P.Feasible p ∧ p.T = 1 := by
  have lower (q : Plan ℝ ℝ) (h : P.Feasible q) : 2 * q.T ≤ P.cost (w q.T) q := by
    have ht := earliest h
    have hmul := mul_le_mul_of_nonneg_right (hw _ ht) (zero_le_one.trans ht)
    rw [FreeOCP.cost, effort h, show P.t₀ = 0 from rfl, sub_zero]
    linarith only [hmul, pow_nonneg (sub_nonneg.mpr ht) 3]
  have at_one (q : Plan ℝ ℝ) (h : P.Feasible q) (ht : q.T = 1) : P.cost (w q.T) q = 2 := by
    rw [FreeOCP.cost, effort h, ht, h₁]
    norm_num [P]
  constructor
  · intro opt
    have h := opt.1.1
    refine ⟨h, le_antisymm ?_ (earliest h)⟩
    have hle := ((lower p h).trans (opt.2 A valid_A)).trans_eq (at_one A valid_A.1 rfl)
    linarith only [hle]
  rintro ⟨h, ht⟩
  refine ⟨⟨h, integrable _⟩, fun q hq ↦ ?_⟩
  calc
    P.cost (w p.T) p = 2 := at_one p h ht
    _ ≤ 2 * q.T := by linarith only [earliest hq.1]
    _ ≤ P.cost (w q.T) q := lower q hq.1

theorem optimal_iff (p : Plan ℝ ℝ) : P.IsOptimal 1 p ↔ P.Feasible p ∧ p.T = 1 :=
  weighted_optimal_iff (w := fun _ ↦ 1) rfl (fun _ _ ↦ le_rfl) p

theorem reweighted_iff (p : Plan ℝ ℝ) :
    P.Minimizes (P.reweighted (1 / 2) rate) p ↔ P.Feasible p ∧ p.T = 1 := by
  apply weighted_optimal_iff (w := fun t ↦ FreeOCP.timeWeight (1 / 2) (rate t))
  · norm_num [FreeOCP.timeWeight, rate]
  intro t ht
  have he : FreeOCP.timeWeight (1 / 2) (rate t) = rate t := by
    unfold FreeOCP.timeWeight
    ring
  rw [he]
  exact le_trans (by norm_num [rate]) (rate_mono ht)

theorem values_A :
    rate A.T = 1 ∧ P.effort A = 1 ∧ P.cost 1 A = 2 ∧
    P.reweighted (1 / 2) rate A = 2 ∧ P.normalized (1 / 2) rate A = 1 := by
  unfold FreeOCP.reweighted FreeOCP.normalized FreeOCP.cost
  rw [effort valid_A.1]
  norm_num [FreeOCP.timeWeight, A, line, rate, P]

theorem values_B :
    rate B.T = 4 ∧ P.effort B = 3 / 2 ∧ P.cost 1 B = 11 / 4 ∧
    P.reweighted (1 / 2) rate B = 13 / 2 ∧ P.normalized (1 / 2) rate B = 13 / 16 := by
  unfold FreeOCP.reweighted FreeOCP.normalized FreeOCP.cost
  rw [effort valid_B.1]
  norm_num [FreeOCP.timeWeight, B, line, rate, P, max_def]

theorem reversal :
    P.cost 1 A < P.cost 1 B ∧
    P.reweighted (1 / 2) rate A < P.reweighted (1 / 2) rate B ∧
    P.normalized (1 / 2) rate B < P.normalized (1 / 2) rate A := by
  obtain ⟨_, _, ha, hwa, hna⟩ := values_A
  obtain ⟨_, _, hb, hwb, hnb⟩ := values_B
  norm_num [ha, hwa, hna, hb, hwb, hnb]

/-- Every original minimizer loses to B. This does not assert optimality of B. -/
theorem no_common {p : Plan ℝ ℝ} (h : P.IsOptimal 1 p) :
    ¬ P.Minimizes (P.normalized (1 / 2) rate) p := by
  obtain ⟨hf, ht⟩ := (optimal_iff p).mp h
  have hn : P.normalized (1 / 2) rate p = 1 := by
    rw [FreeOCP.normalized, effort hf, ht]
    norm_num [rate, P]
  intro opt
  have hle := opt.2 B valid_B
  rw [hn, values_B.2.2.2.2] at hle
  norm_num at hle

/-- Every time in [1, 2] is realizable. Beyond 2 the time term alone costs more than A. -/
theorem normalized_attained : ∃ p, P.Minimizes (P.normalized (1 / 2) rate) p := by
  let J (T : ℝ) := 1 / 2 * T + (1 - 1 / 2) * (T + 16 * (T - 1) ^ 3) / rate T
  have hJ (p : Plan ℝ ℝ) (h : P.Feasible p) : P.normalized (1 / 2) rate p = J p.T := by
    rw [FreeOCP.normalized, effort h, show P.t₀ = 0 from rfl, sub_zero]
  have hc : Continuous J := by
    refine Continuous.add (by fun_prop) (Continuous.div (by fun_prop) rate_continuous ?_)
    exact fun t ↦ (rate_pos t).ne'
  obtain ⟨T, hT, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hc.continuousOn
  have hp : 0 < T := one_pos.trans_le hT.1
  have hu : 1 / T ∈ Icc (0 : ℝ) 1 :=
    ⟨(one_div_pos.mpr hp).le, (div_le_iff₀ hp).mpr (by simpa using hT.1)⟩
  have hv := line_valid hp hu (one_div_mul_cancel hp.ne')
  refine ⟨line T (1 / T), hv, fun q hq ↦ ?_⟩
  rw [hJ _ hv.1, hJ _ hq.1]
  change J T ≤ J q.T
  have hq₁ := earliest hq.1
  by_cases hq₂ : q.T ≤ 2
  · exact hmin ⟨hq₁, hq₂⟩
  have hA : J T ≤ J 1 := hmin (left_mem_Icc.mpr (by norm_num))
  have h₁ : J 1 = 1 := by norm_num [J, rate]
  have he : 0 ≤ q.T + 16 * (q.T - 1) ^ 3 := by
    linarith only [hq₁, pow_nonneg (sub_nonneg.mpr hq₁) 3]
  refine (hA.trans_eq h₁).trans (le_add_of_le_of_nonneg (by linarith only [hq₂]) ?_)
  exact div_nonneg (mul_nonneg (by norm_num) he) (rate_pos _).le

/-- The reversal occurs on the same feasible set with attained, positive maxima. -/
theorem counterexample169 :
    P.Valid A ∧ P.Valid B ∧ P.IsScale rate ∧
    P.cost 1 A < P.cost 1 B ∧
    P.reweighted (1 / 2) rate A < P.reweighted (1 / 2) rate B ∧
    P.normalized (1 / 2) rate B < P.normalized (1 / 2) rate A ∧
    P.IsOptimal 1 A ∧ P.Minimizes (P.reweighted (1 / 2) rate) A ∧
    ¬ P.Minimizes (P.normalized (1 / 2) rate) A ∧
    (∃ p, P.Minimizes (P.normalized (1 / 2) rate) p) ∧
    ∀ p, P.IsOptimal 1 p → ¬ P.Minimizes (P.normalized (1 / 2) rate) p := by
  have ha := (optimal_iff A).mpr ⟨valid_A.1, rfl⟩
  exact ⟨valid_A, valid_B, scale, reversal.1, reversal.2.1, reversal.2.2, ha,
    (reweighted_iff A).mpr ⟨valid_A.1, rfl⟩, no_common ha, normalized_attained,
    fun _ h ↦ no_common h⟩

end

end Counterexamples.FreeNormalization
