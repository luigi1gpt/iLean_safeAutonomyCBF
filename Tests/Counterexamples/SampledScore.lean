module

import ILeanSafeAutonomyCBF.Learning.Replay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 116. A grid score need not come from an optimal replay

The integrator starts at one. The grid has a single decision and the cost
is strictly convex in both variables. Full braking activates the row and
is physically realizable. Every optimal replay leaves the row strict.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace SampledScoreCounterexample

noncomputable section

def O : Online Unit ℝ ℝ Unit where
  S := {
    f := fun _ ↦ 0
    g := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    inputs := Icc (-1) 1
    closed_inputs := isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 1 zero_lt_one
  steps := 1
  initial := 1
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ x ^ 2
  rate := 1
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem screened : O.InitialOK () := by
  intro _
  refine ⟨Nat.one_pos, ?_⟩
  intro i hi
  change i < 1 at hi
  obtain rfl : i = 0 := by omega
  exact zero_le_one

theorem tick (n : ℕ) : O.τ.tick n = (n : ℝ) := by
  simp [O, SampledData.Schedule.periodic]

theorem row (u : ℝ) : O.value () () (0, 1) u = 1 + u := by
  change fderiv ℝ Prod.snd ((0 : ℝ), (1 : ℝ)) (1, 0) + powerGain 1 1 1 +
    fderiv ℝ (fun z : ℝ ↦ z) 1 u = _
  rw [hasFDerivAt_snd.fderiv, fderiv_fun_id]
  change 0 + powerGain 1 1 1 + u = _
  simp [powerGain]

abbrev Q := O.problem () (0, 1)

theorem feasible_iff (u δ : ℝ) :
    Q.Feasible (u, δ) ↔ u ∈ Icc (-1 : ℝ) 1 ∧ 1 + u ≥ 0 ∧ 2 * u + 1 ≤ δ := by
  rw [Online.feasible_iff]
  have hV : HasDerivAt (fun v : ℝ ↦ v ^ 2) 2 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).pow 2
  have hclf : O.S.clfValue O.V O.rate 1 u = 2 * u + 1 := by
    change fderiv ℝ (fun v : ℝ ↦ v ^ 2) 1 0 +
      fderiv ℝ (fun v : ℝ ↦ v ^ 2) 1 u + 1 * 1 ^ 2 = _
    rw [hV.hasFDerivAt.fderiv]
    simp [mul_comm]
  rw [hclf]
  constructor
  · rintro ⟨hu, hr, hd⟩
    exact ⟨hu, (row u) ▸ hr (), hd⟩
  · rintro ⟨hu, hr, hd⟩
    exact ⟨hu, fun _ ↦ (row u).symm ▸ hr, hd⟩

theorem cost (u δ : ℝ) : Q.cost (u, δ) = u ^ 2 + δ ^ 2 := by
  change ‖u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, one_mul]

/-- Completing the squares leaves a nonnegative multiple of the CLF slack gap. -/
theorem optimum : Q.IsOptimal (-2 / 5, 1 / 5) := by
  refine ⟨(feasible_iff _ _).mpr (by norm_num), ?_⟩
  rintro ⟨u, δ⟩ h
  rw [cost, cost]
  nlinarith [(feasible_iff _ _).mp h |>.2.2, sq_nonneg (u + 2 / 5), sq_nonneg (δ - 1 / 5)]

theorem unique {u δ : ℝ} (h : Q.IsOptimal (u, δ)) : u = -2 / 5 ∧ δ = 1 / 5 := by
  have hc := h.2 _ optimum.1
  rw [cost, cost] at hc
  have hg := ((feasible_iff _ _).mp h.1).2.2
  constructor
  · by_contra hu
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu), sq_nonneg (δ - 1 / 5)]
  · by_contra hd
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hd), sq_nonneg (u + 2 / 5)]

def run (u δ : ℝ) : Trial ℝ ℝ where
  x t := 1 + u * t
  z _ := (u, δ)

theorem flow (u δ : ℝ) : IsSolutionOn (O.S.closedLoop fun _ ↦ ((run u δ).z 0).1)
    (run u δ).x (Icc 0 1) := by
  intro t _
  change HasDerivWithinAt (fun s ↦ 1 + u * s) (0 + u) _ t
  simpa using! (((hasDerivAt_id' t).const_mul u).const_add 1).hasDerivWithinAt

def brake := run (-1) 0

def best := run (-2 / 5) (1 / 5)

/-- The optimal replay is an actual solution, so the universal exclusion below is nonvacuous. -/
theorem solves : O.Solves () best where
  screened := screened
  start := by
    change best.x (O.τ.tick 0) = 1
    simp [tick, best, run]
  optimal := by
    intro k hk
    change k < 1 at hk
    obtain rfl : k = 0 := by omega
    simpa only [tick, Nat.cast_zero, best, run, mul_zero, add_zero] using! optimum
  ode := by
    intro k hk
    change k < 1 at hk
    obtain rfl : k = 0 := by omega
    simpa [tick] using! flow (-2 / 5) (1 / 5)

theorem no_score {r : Trial ℝ ℝ} (h : O.Solves () r) :
    O.value () () (0, 1) (r.z 0).1 = 3 / 5 ∧ ¬ ∃ d, (O.sampled () () r 1).Score d := by
  have hz := h.optimal 0 Nat.one_pos
  rw [h.start, tick, Nat.cast_zero] at hz
  have hu : (r.z 0).1 = -2 / 5 := (unique hz).1
  have he : O.value () () (0, 1) (r.z 0).1 = 3 / 5 := by
    rw [row, hu]
    norm_num
  refine ⟨he, ?_⟩
  rw [Online.sampled_score_iff]
  rintro ⟨k, hk, hrow⟩
  obtain rfl : k = 0 := by omega
  rw [h.start, tick, Nat.cast_zero] at hrow
  exact (by norm_num : (3 / 5 : ℝ) ≠ 0) (he.symm.trans hrow)

theorem score {r : Trial ℝ ℝ} (hx : r.x 0 = 1) (hu : (r.z 0).1 = -1) :
    (O.sampled () () r 1).Score 1 := by
  have h : ∃ d, (O.sampled () () r 1).Score d := by
    apply Online.sampled_score_iff.mpr
    refine ⟨0, Nat.one_pos, ?_⟩
    rw [tick, Nat.cast_zero, hx, hu, row, add_neg_cancel]
  obtain ⟨_, t, ht, _⟩ := h
  refine ⟨t, ht, ?_⟩
  obtain ⟨k, hk, rfl⟩ := ht.1.1
  change k < 1 at hk
  obtain rfl : k = 0 := by omega
  change r.x (O.τ.tick 0) = 1
  rw [tick, Nat.cast_zero, hx]

/-- The same decision and initial sample with a fictitious constant path. -/
def frozen : Trial ℝ ℝ := { brake with x := fun _ ↦ 1 }

theorem frozen_score :
    frozen.x (O.τ.tick 0) = O.initial ∧ frozen.z = brake.z ∧
    (O.sampled () () frozen 1).Score 1 ∧
    ¬ IsSolutionOn (O.S.closedLoop fun _ ↦ (frozen.z 0).1) frozen.x (Icc 0 1) := by
  refine ⟨rfl, rfl, score rfl rfl, ?_⟩
  intro h
  have ht := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  have hu := uniqueDiffOn_Icc zero_lt_one 0 ht
  have he := ((h 0 ht).derivWithin hu).symm.trans
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.derivWithin hu)
  change (0 : ℝ) + -1 = 0 at he
  norm_num at he

theorem counterexample116 :
    O.Valid () ∧ O.InitialOK () ∧ brake.x (O.τ.tick 0) = O.initial ∧
    Q.Feasible (brake.z 0) ∧ O.value () () (0, 1) (brake.z 0).1 = 0 ∧
    IsSolutionOn (O.S.closedLoop fun _ ↦ (brake.z 0).1) brake.x (Icc 0 1) ∧
    O.Safe brake ∧ (O.sampled () () brake 1).Score 1 ∧
    ¬ Q.IsOptimal (brake.z 0) ∧ ¬ O.Solves () brake ∧ O.Solves () best ∧
    ∀ r, O.Solves () r → O.value () () (0, 1) (r.z 0).1 = 3 / 5 ∧
      ¬ ∃ d, (O.sampled () () r 1).Score d := by
  have hs : (O.sampled () () brake 1).Score 1 := score (by simp [brake, run]) rfl
  refine ⟨fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩, screened, ?_, ?_, ?_, flow (-1) 0,
    ?_, hs, ?_, fun h ↦ (no_score h).2 ⟨1, hs⟩, solves, fun _ ↦ no_score⟩
  · change brake.x (O.τ.tick 0) = 1
    simp [tick, brake, run]
  · exact (feasible_iff (-1) 0).mpr (by norm_num)
  · exact (row (-1)).trans (add_neg_cancel _)
  · intro t ht _
    change 0 ≤ 1 + -1 * t
    change t ∈ Icc (O.τ.tick 0) (O.τ.tick 1) at ht
    simp only [tick, Nat.cast_zero, Nat.cast_one] at ht
    linarith [ht.2]
  · intro h
    have hu : (-1 : ℝ) = -2 / 5 := (unique h).1
    norm_num at hu

end
end SampledScoreCounterexample
