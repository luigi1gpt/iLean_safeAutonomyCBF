module

import ILeanSafeAutonomyCBF.Learning.FeedbackReplay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 102. Optimal choices can change a replay verdict

The unused input w forces the ordinary product norm of (w,a) to equal w
on the whole input box. The radial cost is strictly increasing on nonnegative
radii but it is flat in a here. No strict convexity of the objective is claimed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.Learning

namespace ReplayAmbiguityCounterexample

noncomputable section

abbrev Input := ℝ × ℝ

def O : Online Unit ℝ Input Unit where
  S := {
    f := fun _ ↦ -2
    g := fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ
    inputs := Icc 1 2 ×ˢ Icc 0 1
    closed_inputs := isClosed_Icc.prod isClosed_Icc
    drift_lip := (LipschitzWith.const _).locallyLipschitz
    gain_lip := (LipschitzWith.const _).locallyLipschitz }
  τ := SampledData.Schedule.periodic 0 (1 / 4) (by norm_num)
  steps := 2
  initial := 5 / 4
  b := fun _ ↦ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 1
  exponent := fun _ _ _ ↦ 1
  V := fun x ↦ x ^ 2
  rate := 1 / 2
  C := fun r ↦ r ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem row (t x : ℝ) (u : Input) : O.value () () (t, x) u = -2 + x + u.2 := by
  have hpower : powerGain 1 1 x = x := by
    unfold powerGain
    split <;> simp
  change fderiv ℝ Prod.snd (t, x) (1, -2) + powerGain 1 1 x +
    fderiv ℝ (fun z : ℝ ↦ z) x u.2 = _
  rw [hpower, hasFDerivAt_snd.fderiv, fderiv_fun_id]
  rfl

theorem point (t x : ℝ) : (O.problem () (t, x)).IsFeasible ↔ 1 ≤ x := by
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hh⟩
    specialize hh ()
    rw [row] at hh
    linarith [show u.2 ≤ 1 from hu.2.2]
  · intro hx
    refine ⟨(1, 1), ⟨⟨le_rfl, by norm_num⟩, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
    rintro ⟨⟩
    rw [row]
    change 0 ≤ -2 + x + 1
    linarith

theorem cost {t x : ℝ} {z : Input × ℝ} (h : (O.problem () (t, x)).Feasible z) :
    (O.problem () (t, x)).cost z = z.1.1 ^ 2 + z.2 ^ 2 := by
  obtain ⟨⟨hw, _⟩, ha⟩ : z.1 ∈ Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 :=
    (Online.feasible_iff.mp h).1
  change ‖z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hw), abs_of_nonneg ha.1,
    max_eq_left (ha.2.trans hw), one_mul]

theorem optimal {t x a : ℝ} (hx : x ∈ Icc (1 : ℝ) (5 / 4)) (ha : a ∈ Icc (2 - x) 1) :
    (O.problem () (t, x)).IsOptimal ((1, a), 0) := by
  have hf : (O.problem () (t, x)).Feasible ((1, a), 0) := by
    refine Online.feasible_iff.mpr ⟨?_, ?_, ?_⟩
    · exact ⟨⟨le_rfl, by norm_num⟩, ⟨show 0 ≤ a by linarith [hx.2, ha.1], ha.2⟩⟩
    · rintro ⟨⟩
      rw [row]
      change 0 ≤ -2 + x + a
      linarith [ha.1]
    · change fderiv ℝ (fun v : ℝ ↦ v ^ 2) x (-2) + fderiv ℝ (fun v : ℝ ↦ v ^ 2) x
        a + 1 / 2 * x ^ 2 ≤ 0
      have hV : HasDerivAt (fun v : ℝ ↦ v ^ 2) (2 * x) x := by
        simpa using! (hasDerivAt_id' x).pow 2
      rw [hV.hasFDerivAt.fderiv]
      simp
      nlinarith [hx.1, hx.2, ha.2]
  refine ⟨hf, ?_⟩
  intro z hz
  rw [cost hf, cost hz]
  change (1 : ℝ) ^ 2 + 0 ^ 2 ≤ _
  nlinarith [show 1 ≤ z.1.1 from (Online.feasible_iff.mp hz).1.1.1, sq_nonneg z.2]

/-- The entire set of optimal decisions at the common start, including slack. -/
theorem first_optimal_iff (t w a δ : ℝ) :
    (O.problem () (t, 5 / 4)).IsOptimal ((w, a), δ) ↔
      w = 1 ∧ a ∈ Icc (3 / 4 : ℝ) 1 ∧ δ = 0 := by
  constructor
  · intro h
    have hcost := h.2 _ (optimal (by norm_num) (a := 1) (by norm_num)).1
    rw [cost h.1, cost (optimal (by norm_num) (a := 1) (by norm_num)).1] at hcost
    change w ^ 2 + δ ^ 2 ≤ 1 ^ 2 + 0 ^ 2 at hcost
    have hf := Online.feasible_iff.mp h.1
    have hw : 1 ≤ w := hf.1.1.1
    have hr := hf.2.1 ()
    rw [row] at hr
    change 0 ≤ (-2 : ℝ) + 5 / 4 + a at hr
    exact ⟨by nlinarith [sq_nonneg δ], ⟨by linarith, hf.1.2.2⟩, by nlinarith⟩
  · rintro ⟨rfl, ha, rfl⟩
    exact optimal (by norm_num) (by norm_num at ha ⊢; exact ha)

def run (a : ℝ) : Trial ℝ Input where
  x t := 5 / 4 + (-2 + a) * t
  z _ := ((1, a), 0)

theorem tick (n : ℕ) : O.τ.tick n = n / 4 := by
  simp [O, SampledData.Schedule.periodic]
  ring

theorem flow (a : ℝ) (i : ℕ) :
    IsSolutionOn (O.S.closedLoop fun _ ↦ ((run a).z i).1) (run a).x
      (Icc (O.τ.tick i) (O.τ.tick (i + 1))) := by
  intro t _
  change HasDerivWithinAt (fun s ↦ 5 / 4 + (-2 + a) * s) (-2 + a) _ t
  simpa using! (((hasDerivAt_id' t).const_mul (-2 + a)).const_add (5 / 4)).hasDerivWithinAt

theorem prefix_run {a : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) 1) :
    O.ReplaysTo () (5 / 4) (run a) 1 where
  start := by simp [tick, run]
  optimal := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa only [tick, Nat.cast_zero, zero_div, run, mul_zero, add_zero] using!
      (first_optimal_iff 0 1 a 0).mpr ⟨rfl, ha, rfl⟩
  ode := fun i _ ↦ flow a i

theorem endpoints :
    (run (3 / 4)).x (O.τ.tick 1) = 15 / 16 ∧ (run 1).x (O.τ.tick 1) = 1 := by
  norm_num [run, tick]

/-- The second decision is feasible at exactly one point of the first optimum face. -/
theorem second_iff {a : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) 1) :
    (O.problem () (O.τ.tick 1, (run a).x (O.τ.tick 1))).IsFeasible ↔ a = 1 := by
  rw [point, tick]
  change 1 ≤ 5 / 4 + (-2 + a) * ((1 : ℕ) / 4 : ℝ) ↔ _
  norm_num
  constructor <;> intro h <;> linarith [ha.2]

theorem second_fails :
    ¬ (O.problem () (O.τ.tick 1, (run (3 / 4)).x (O.τ.tick 1))).IsFeasible := by
  rw [point, endpoints.1]
  norm_num

theorem second_passes :
    (O.problem () (O.τ.tick 1, (run 1).x (O.τ.tick 1))).IsFeasible := by
  rw [point, endpoints.2]

theorem negative : O.QPLabel () 2 (5 / 4) (run (3 / 4)) (-1) :=
  ⟨1, by decide, prefix_run (by norm_num), .inr ⟨rfl, second_fails⟩⟩

theorem positive : O.QPLabel () 2 (5 / 4) (run 1) 1 :=
  ⟨1, by decide, prefix_run (by norm_num), .inl ⟨rfl, rfl, second_passes⟩⟩

/-- A negative replay coexists with a successful path. Same-replay exclusion
still holds, since the two prefixes use different physical inputs. -/
theorem ambiguity :
    O.QPLabel () 2 (5 / 4) (run (3 / 4)) (-1) ∧
    ¬ O.QPLabel () 2 (5 / 4) (run (3 / 4)) 1 ∧
    O.QPLabel () 2 (5 / 4) (run 1) 1 ∧ O.HasQPPath () 2 (5 / 4) :=
  ⟨negative, negative.not_positive, positive, run 1, positive⟩

theorem early_failure {n : ℕ} (hn : 1 < n) :
    O.feedbackLabel () n none (5 / 4) (-1) 2 := by
  have hr := prefix_run (a := 3 / 4) (by norm_num)
  exact ⟨1, hn, rfl, _, hr.start, hr.optimal, hr.ode, .inr ⟨rfl, second_fails⟩⟩

theorem feedback_negative : O.feedbackLabel () 2 none (5 / 4) (-1) 2 :=
  early_failure (by decide)

theorem feedback_positive : O.feedbackLabel () 2 none (5 / 4) 1 2 := by
  have hr := prefix_run (a := 1) (by norm_num)
  exact ⟨1, by decide, rfl, _, hr.start, hr.optimal, hr.ode, .inl ⟨rfl, rfl, second_passes⟩⟩

def protocol : Feedback.Protocol Bool ℝ (StateClassifier ℝ Unit) :=
  O.feedbackProtocol () 2 (fun x ↦ 0 ≤ x) (fun _ _ _ ↦ False)
    (fun _ _ ↦ False) 1 zero_lt_one

def batch : Feedback.Batch Bool ℝ where
  pool := Finset.univ
  rows := Finset.univ
  state _ := 5 / 4
  sign i := if i then 1 else -1
  queries _ := 2

/-- Recording requires a real verdict for each draw, not a common tie-break.
Both identifiers here denote precisely the same state. -/
theorem both_recorded :
    protocol.Recorded none batch ∧ false ∈ batch.rows ∧ true ∈ batch.rows ∧
    batch.state false = batch.state true ∧ batch.sign false = -1 ∧ batch.sign true = 1 := by
  refine ⟨⟨fun _ _ _ ↦ Finset.mem_univ _, ?_⟩, Finset.mem_univ _, Finset.mem_univ _,
    rfl, rfl, rfl⟩
  intro i _
  refine ⟨Finset.mem_univ _, Feedback.admitted_none.mpr ?_, ?_, Nat.succ_pos 1, ?_⟩
  · change 0 ≤ (5 / 4 : ℝ)
    norm_num
  · cases i
    · exact .inr rfl
    · exact .inl rfl
  · cases i
    · exact feedback_negative
    · exact feedback_positive

theorem two_holds : O.ReplaysTo () (5 / 4) (run 1) 2 where
  start := (prefix_run (a := 1) (by norm_num)).start
  optimal := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact (prefix_run (a := 1) (by norm_num)).optimal 0 (by decide)
    · rw [endpoints.2]
      exact optimal (by norm_num) (by norm_num)
  ode := fun i _ ↦ flow 1 i

/-- Explicit query depth three (the online horizon field stays at two).
Even matching signs do not force the number of calls to agree. -/
theorem different_calls :
    O.feedbackLabel () 3 none (5 / 4) (-1) 2 ∧ O.feedbackLabel () 3 none (5 / 4) (-1) 3 := by
  have h : ¬ (O.problem () (O.τ.tick 2, (run 1).x (O.τ.tick 2))).IsFeasible := by
    rw [point]
    norm_num [run, tick]
  exact ⟨early_failure (by decide), 2, by decide, rfl, _, two_holds.start,
    two_holds.optimal, two_holds.ode, .inr ⟨rfl, h⟩⟩

end
end ReplayAmbiguityCounterexample
