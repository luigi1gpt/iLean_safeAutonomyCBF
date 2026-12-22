module

import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
import ILeanSafeAutonomyCBF.Learning.AugmentedQP
import ILeanSafeAutonomyCBF.HOCBF.Book
import ILeanSafeAutonomyCBF.OptimalControl.Problem
import all Tests.Counterexamples.FeasibilityOCP
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample 92 and a sharp repair for (5.22)

Use the exact one-second OCP classifier of counterexample 90. The physical row has
order one and the learned row has order two. Even strictly inside the learned
high-order core, the two admissible input sets can be disjoint.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.Learning
open FeasibilityOCPCounterexample

namespace AugmentedQPCounterexample

noncomputable section

/-- The input box and the learned row alone force the left endpoint. -/
theorem learned_iff (z : State) (u : ℝ) : u ∈ C.jointInputs S z ↔ u = -2 := by
  refine ⟨fun hu ↦ ?_, by rintro rfl; exact selected 0 z⟩
  have hj := hu.2 ()
  rw [C.inputs_eq_bookInputs S () zero_lt_two 0] at hj
  exact (inputs_iff (0, z) u).mp hj

def κ := 2 * c ^ 2 / (1 - c)

theorem slope_pos : 0 < 1 / c - 1 :=
  sub_pos.mpr ((lt_div_iff₀ c_pos).mpr (by simpa using c_lt))

theorem slope_mul : (1 / c - 1) * κ = 2 * c := by
  have hc := c_pos.ne'
  have hc' := (sub_pos.mpr c_lt).ne'
  unfold κ
  field_simp

theorem threshold_bounds : 3 / 2 < κ ∧ κ < 3 := by
  have hlo : 3 / 5 < c := by
    rw [c, Real.exp_neg, inv_eq_one_div, lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have hhi : c < 2 / 3 := by
    rw [c, Real.exp_neg, inv_eq_one_div, sub_lt_comm, lt_div_iff₀ (Real.exp_pos _)]
    linarith [Real.exp_one_lt_three]
  rw [κ, lt_div_iff₀ (sub_pos.mpr c_lt), div_lt_iff₀ (sub_pos.mpr c_lt)]
  constructor
  · nlinarith
  · nlinarith

/-- Exact slack-independent sign test for the physical row at the forced command. -/
theorem margin (t : ℝ) (z : State) :
    O.value () () (t, z) (-2) = (1 / c - 1) * (z.1 - κ * Real.exp z.2) := by
  rw [row, H, mul_sub, ← mul_assoc _ κ, slope_mul]
  ring

theorem preserved {z : State} (hz : κ * Real.exp z.2 ≤ z.1) {t : ℝ} (ht : 0 ≤ t) :
    κ * Real.exp (flow z t).2 ≤ (flow z t).1 := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  change _ ≤ Real.exp t * H (flow z t)
  rw [weighted, mul_left_comm, ← Real.exp_add]
  change κ * Real.exp (t + (z.2 - 2 * t)) ≤ _
  rw [show t + (z.2 - 2 * t) = z.2 - t by ring]
  have he := Real.exp_le_exp.mpr (sub_le_self z.2 ht)
  have hk : 0 ≤ κ - 1 := by linarith [threshold_bounds.1]
  linarith [mul_nonneg hk (sub_nonneg.mpr he)]

theorem clf_zero (q u : ℝ) : S.clfValue O.V O.rate (q, 0) u = -q ^ 2 - 2 * q := by
  have hd (v : State) : fderiv ℝ O.V (q, 0) v = 2 * q * v.1 := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((q, 0) : State))).pow 2).add
      (hasFDerivAt_snd.pow 2)
    erw [h.fderiv]
    simp
  change fderiv ℝ O.V (q, 0) (-q - Real.exp 0, 0) + fderiv ℝ O.V (q, 0) (0, u) +
    1 * (q ^ 2 + 0 ^ 2) = _
  rw [hd, hd]
  simp
  ring

/-- At second coordinate zero and nonnegative score, zero input and zero slack
already minimize the original objective. -/
theorem original_optimal (t q : ℝ) (hq : 0 ≤ q) :
    (O.problem () (t, q, 0)).IsOptimal (0, 0) ∧
    (O.problem () (t, q, 0)).cost (0, 0) = 0 := by
  have he : (O.problem () (t, q, 0)).cost (0, 0) = 0 := by
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 = (0 : ℝ)
    norm_num
  refine ⟨⟨Online.feasible_iff.mpr ⟨(inputs 0).mpr (by norm_num), ?_, ?_⟩, ?_⟩, he⟩
  · intro j
    change 0 ≤ O.value () () (t, q, 0) 0
    rw [row, mul_zero, mul_zero, add_zero]
    exact mul_nonneg slope_pos.le hq
  · change S.clfValue O.V O.rate (q, 0) 0 ≤ 0
    rw [clf_zero]
    nlinarith
  · intro y _
    rw [he]
    change 0 ≤ ‖y.1‖ ^ 2 + 1 * y.2 ^ 2
    exact add_nonneg (sq_nonneg _) (mul_nonneg zero_le_one (sq_nonneg _))

abbrev Q (t : ℝ) (z : State) := O.augmented () C (t, z)

/-- The augmented QP has an exact, strictly stronger feasibility threshold. -/
theorem exact_augmented (t : ℝ) (z : State) :
    (Q t z).IsFeasible ↔ κ * Real.exp z.2 ≤ z.1 := by
  rw [Q, Online.augmented_isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hv⟩
    obtain rfl := (learned_iff z u).mp hu
    have h := hv ()
    rw [margin] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h slope_pos)
  · intro hz
    refine ⟨-2, selected t z, fun _ ↦ ?_⟩
    rw [margin]
    exact mul_nonneg slope_pos.le (sub_nonneg.mpr hz)

def witness : State := (3 / 2, 0)

/-- Counterexample 92. The classifier is exact on every state for the original
problems, and its feedback keeps the one-second OCP feasible forever. The very
first augmented problem nonetheless has no admissible pair, for any slack. -/
theorem counterexample (t : ℝ) :
    C.Exact (P start).feasibleStarts ∧ C.Regular S ∧
    (∀ s z, (O.problem () (s, z)).IsFeasible ↔ 0 ≤ H z) ∧
    S.HasRelativeDegreeOn b univ 1 ∧ S.HasRelativeDegreeOn H univ 2 ∧
    0 < b witness ∧ 0 < H witness ∧ 0 < S.autonomousPsi H gains 1 witness ∧
    witness ∈ C.core S ∧ (P witness).IsFeasible ∧
    (∀ s ≥ 0, (P (flow witness s)).IsFeasible) ∧
    (O.problem () (t, witness)).IsOptimal (0, 0) ∧
    (-2 : ℝ) ∈ C.jointInputs S witness ∧
    ¬ (Q t witness).IsFeasible := by
  have hc : witness ∈ C.core S := (core_iff _).mpr (by norm_num [witness])
  refine ⟨exact_region, regular, exact_qp, degree_b, degree, ?_, ?_, ?_, hc,
    (exact_ocp _).mpr (by norm_num [H, witness]), (sharp _).mpr hc,
    (original_optimal t _ (by norm_num : (0 : ℝ) ≤ 3 / 2)).1, selected t witness, ?_⟩
  · norm_num [b, witness]
    linarith [c_pos]
  · norm_num [H, witness]
  · norm_num [first_eq, first, witness]
  · rw [exact_augmented]
    simpa [witness] using threshold_bounds.1.not_ge

theorem forced (t : ℝ) (z : State) {u : ℝ} (hu : u ∈ (Q t z).hard) : u = -2 := by
  obtain ⟨δ, hδ⟩ := ((Q t z).exists_slack_iff u).mpr hu
  exact (learned_iff z u).mp (Online.augmented_feasible_iff.mp hδ).2

/-- The optimizer, including the freshly recomputed slack, is unique. -/
def decision (t : ℝ) (z : State) : ℝ × ℝ := (-2, (Q t z).bestSlack (-2))

theorem optimal_iff (t : ℝ) (z : State) (y : ℝ × ℝ) :
    (Q t z).IsOptimal y ↔ κ * Real.exp z.2 ≤ z.1 ∧ y = decision t z := by
  constructor
  · intro h
    have hu := forced t z h.1.1
    refine ⟨(exact_augmented t z).mp ⟨y, h.1⟩, Prod.ext hu ?_⟩
    rw [h.slack (show 0 < (Q t z).weight from zero_lt_one), hu]
    rfl
  · rintro ⟨hz, rfl⟩
    obtain ⟨u, hu⟩ := (Q t z).isFeasible_iff.mp ((exact_augmented t z).mpr hz)
    obtain rfl := forced t z hu
    refine ((Q t z).isOptimal_bestSlack_iff _).mpr ⟨hu, isMinOn_iff.mpr ?_⟩
    intro v hv
    rw [forced t z hv]

theorem optimal_zero (t q : ℝ) (hq : κ ≤ q) :
    (Q t (q, 0)).IsOptimal (-2, 0) ∧ (Q t (q, 0)).cost (-2, 0) = 4 := by
  refine ⟨(optimal_iff _ _ _).mpr ⟨by simpa using hq, Prod.ext rfl ?_⟩, ?_⟩
  · change 0 = max 0 ((S.relaxedCLFRow O.V O.rate (q, 0) 0).linear (-2) -
      (S.relaxedCLFRow O.V O.rate (q, 0) 0).bound)
    rw [relaxedCLFRow_residual, clf_zero, max_eq_left]
    nlinarith [threshold_bounds.1]
  · change ‖(-2 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 = (4 : ℝ)
    norm_num [Real.norm_eq_abs]

/-- The boundary admits equality. At (3,0) the physical row has strict margin.
In both cases augmentation raises the optimum from zero to four. -/
theorem positive_examples (t : ℝ) :
    O.value () () (t, κ, 0) (-2) = 0 ∧ 0 < O.value () () (t, 3, 0) (-2) ∧
    ∀ q ∈ ({κ, 3} : Set ℝ), (O.problem () (t, q, 0)).IsOptimal (0, 0) ∧
      (O.problem () (t, q, 0)).cost (0, 0) = 0 ∧
      (Q t (q, 0)).IsOptimal (-2, 0) ∧ (Q t (q, 0)).cost (-2, 0) = 4 := by
  refine ⟨by simp [margin], ?_, ?_⟩
  · rw [margin]
    exact mul_pos slope_pos (by simpa using sub_pos.mpr threshold_bounds.2)
  · intro q hq
    have h : κ ≤ q := by
      rcases hq with rfl | hq
      · exact le_rfl
      · exact (mem_singleton_iff.mp hq).symm ▸ threshold_bounds.2.le
    have ho := original_optimal t q (by linarith [threshold_bounds.1])
    exact ⟨ho.1, ho.2, optimal_zero t q h⟩

/-- Strict cost increase for every choice of the two optimizers, in particular
at the interior point (3,0). -/
theorem strict_cost {t q : ℝ} (hq : κ ≤ q) {x y : ℝ × ℝ}
    (hx : (O.problem () (t, q, 0)).IsOptimal x) (hy : (Q t (q, 0)).IsOptimal y) :
    (O.problem () (t, q, 0)).cost x < (Q t (q, 0)).cost y := by
  obtain ⟨ho, hzero⟩ := original_optimal t q (by linarith [threshold_bounds.1])
  obtain ⟨ha, hfour⟩ := optimal_zero t q hq
  exact lt_of_le_of_lt (hx.2 _ ho.1) <| lt_of_lt_of_le
    (by rw [hzero, hfour]; norm_num) (ha.2 _ hy.1)

/-- Along the exact flow, re-solving the augmented problem at *any* future
time succeeds. The original one-second OCP is freshly initialized there. -/
theorem recursive {z : State} (hz : κ * Real.exp z.2 ≤ z.1) {t : ℝ} (ht : 0 ≤ t) :
    (Q t (flow z t)).IsOptimal (decision t (flow z t)) ∧
    flow z t ∈ C.core S ∧ 0 < b (flow z t) ∧ (P (flow z t)).IsFeasible := by
  have h := preserved hz ht
  have he := Real.exp_pos (flow z t).2
  have hq : Real.exp (flow z t).2 ≤ (flow z t).1 :=
    (le_mul_of_one_le_left he.le (by linarith [threshold_bounds.1])).trans h
  have hp := he.trans_le hq
  exact ⟨(optimal_iff _ _ _).mpr ⟨h, rfl⟩, (core_iff _).mpr hq,
    add_pos hp (mul_pos c_pos he), (exact_ocp _).mpr hp.le⟩

/-- No choice of feasible pair or trajectory can lose feasibility during a
hold. Even a nonoptimal feasible pair forces the same physical control.
The right endpoint admits a fresh optimizer for the next step. -/
theorem any_hold {a d : ℝ} {x : ℝ → State} {y : ℝ × ℝ}
    (hy : (Q a (x a)).Feasible y)
    (hx : IsSolutionOn (S.closedLoop fun _ ↦ y.1) x (Icc a d))
    {t : ℝ} (ht : t ∈ Icc a d) :
    x t = flow (x a) (t - a) ∧ (Q t (x t)).IsOptimal (decision t (x t)) ∧
    x t ∈ C.core S ∧ 0 < b (x t) ∧ (P (x t)).IsFeasible := by
  have hz := (exact_augmented a (x a)).mp ⟨y, hy⟩
  rw [forced _ _ hy.1] at hx
  have hshift := constantInput_shift hx
  have ht' : t - a ∈ Icc (0 : ℝ) (d - a) :=
    ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have he : x (a + (t - a)) = flow (x a) (t - a) :=
    constantInput_unique hshift
      (IsSolutionOn.mono (T := Ici 0) (solution (x a)) Icc_subset_Ici_self)
      (by simp [flow_zero]) ht'
  rw [add_sub_cancel] at he
  rw [he]
  obtain ⟨ho, hc⟩ := recursive hz ht'.1
  exact ⟨rfl, (optimal_iff _ _ _).mpr ⟨((optimal_iff _ _ _).mp ho).1, rfl⟩, hc⟩

/-- Sharp criterion for a replay over arbitrarily many holds starting at zero.
The optimal physical command is always -2. The slack is updated at each tick.
The explicit flow is safe at all nonnegative times, including between ticks.
For schedules with finite accumulation, the execution itself covers only the
union of its segments. -/
theorem optimal_execution_iff (τ : SampledData.Schedule) (hτ : τ.tick 0 = 0) (z : State) :
    (∃ (x : ℝ → State) (y : ℕ → ℝ × ℝ), x 0 = z ∧
      SampledData.IsHeldExecution τ S (fun n ↦ (y n).1) (fun _ ↦ x) ∧
      (∀ n, (Q (τ.tick n) (x (τ.tick n))).IsOptimal (y n)) ∧
      ∀ t ≥ 0, (Q t (x t)).IsFeasible ∧ 0 < b (x t) ∧ (P (x t)).IsFeasible) ↔
    κ * Real.exp z.2 ≤ z.1 := by
  constructor
  · rintro ⟨x, y, hx, _, hy, _⟩
    have h := hy 0
    rw [hτ, hx] at h
    exact ((optimal_iff _ _ _).mp h).1
  · intro hz
    have ht (n : ℕ) : 0 ≤ τ.tick n := hτ ▸ τ.strict.monotone (Nat.zero_le n)
    refine ⟨flow z, fun n ↦ decision (τ.tick n) (flow z (τ.tick n)), flow_zero z,
      ⟨fun _ ↦ (inputs (-2)).mpr (by norm_num), ⟨?_, fun _ ↦ rfl⟩⟩,
      fun n ↦ (recursive hz (ht n)).1, ?_⟩
    · intro n
      exact IsSolutionOn.mono (T := Ici 0) (solution z) fun _ h ↦ (ht n).trans h.1
    · intro t ht'
      obtain ⟨ho, _, hb, hp⟩ := recursive hz ht'
      exact ⟨⟨_, ho.1⟩, hb, hp⟩

end

end AugmentedQPCounterexample
