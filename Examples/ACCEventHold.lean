module

public import Examples.UnknownACC
public import ILeanSafeAutonomyCBF.EventDriven.GapReset
public import ILeanSafeAutonomyCBF.EventDriven.HighSequence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A nonzero-force ACC run through repeated contacts (§7.3)

These are selected data, not a reconstruction of Fig. 7.2. Two distinct
resistances agree at speed one. The nonzero disturbance and gain mismatch
balance for force three. Distance increases at unit rate, so the distance
face is the first contact exactly 1/20 second after every reset.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open SafeAutonomyCBF.SampledData Examples.UnknownACC
open Examples.ACC (gap)
open Examples.ACCResistance (Model)

namespace Examples.ACCEventHold

@[expose] public noncomputable section

abbrev E := ℝ × ℝ
abbrev J := Jet E 2

def realCar : Model where
  mass := 1
  vp := 2
  l₀ := 1
  gravity := 10
  cd := 1
  ca := 1
  f₀ := 1
  f₁ := 1
  f₂ := 1
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

def estimate := nominal realCar (1 / 2) 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)
def F := plant realCar (3 / 20) 0 (19 / 20)
def S := model estimate 0 0

theorem matched : MatchesOutput F S (gap 1) univ univ 2 :=
  matching realCar (3 / 20) 0 (19 / 20) 0 0 estimate rfl (by norm_num)

def path (t : ℝ) : E := (1, 6 + t)
def τ := Schedule.periodic 0 (1 / 20) (by norm_num)
abbrev T (n : ℕ) := eventWindow τ n

theorem period (n : ℕ) : τ.tick (n + 1) = τ.tick n + 1 / 20 := by
  simp [τ, Schedule.periodic, add_mul]

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def state : J →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _

def slot (i : Fin 2) : J →L[ℝ] E :=
  (ContinuousLinearMap.proj i : (Fin 2 → E) →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ _ _)

def dBase : J →L[ℝ] ℝ := (coord true).comp state + (coord true).comp (slot 0)

def dUpper : J →L[ℝ] ℝ :=
  -(coord false).comp state + (coord true).comp (slot 1) + dBase

def base (z : J) := dBase z - 1
def upper (z : J) := dUpper z + 1

def P (n : ℕ) : HighData E ℝ Bool Unit 2 where
  A := S
  b := gap 1
  α _ := id
  dir _ := 1
  c := coord
  X := {y | 0 < y.1}
  center := path (τ.tick n)
  w _ := 1 / 20
  v _ _ := 1 / 20
  s _ := 1 / 20
  level i := if i = 0 then base else upper

def R : Envelope Unit := ⟨4, 0, 0, fun _ ↦ -1, fun _ ↦ -1⟩
def force3 (_ : Unit) : ℝ := 3

theorem grad (n : ℕ) (z : J) : (P n).grad z = dUpper :=
  (dUpper.hasFDerivAt.add_const 1).fderiv

theorem column (n : ℕ) (i : Unit) (p : J × E) : (P n).col i p = -1 := by
  rw [HighData.col, grad]
  norm_num [dUpper, dBase, state, slot, coord, HighData.inputVec, P, S, model,
    Model.system, estimate, nominal, realCar]

/-- Full affine expression, before specializing to a synchronized trajectory. -/
theorem expanded (n : ℕ) (p : J × E) :
    (P n).base p = estimate.movingResistance p.1.1.1 + p.2.2 +
      2 * (2 - p.1.1.1 + (p.1.2 1).2) + p.1.1.2 + (p.1.2 0).2 - 1 := by
  rw [HighData.base, HighData.remainder, add_sub_cancel, HighData.noise,
    HighData.highest, ContinuousLinearMap.comp_apply, grad]
  norm_num [dUpper, dBase, state, slot, coord, HighData.driftVec, HighData.comparison,
    P, S, model, Model.system, estimate, nominal, realCar, Examples.ACC.rel, upper, injectLast]
  ring

theorem bound (n : ℕ) : HighBound (P n) R := by
  refine ⟨?_, fun p _ i ↦ (column n i p).ge, fun p _ i ↦ (column n i p).le⟩
  intro p hp
  have hv : p.1.1.1 ≤ 1 + 1 / 20 := (hp.1.2 false).2
  have hvp : 0 < p.1.1.1 := hp.1.1
  have hz : 6 + τ.tick n - 1 / 20 ≤ p.1.1.2 := (hp.1.2 true).1
  have he : -(1 / 20) ≤ (p.1.2 0).2 := (abs_le.mp (hp.2.1 true)).1
  have hd : -(1 / 20) ≤ (p.1.2 1).2 := (abs_le.mp (hp.2.2.1 1 (by decide) true)).1
  have ha : -(1 / 20) ≤ p.2.2 := (abs_le.mp (hp.2.2.2.2 true)).1
  have ht : 0 ≤ τ.tick n := by
    rw [show 0 = τ.tick 0 by simp [τ, Schedule.periodic]]
    exact τ.strict.monotone (Nat.zero_le _)
  rw [expanded]
  norm_num [R, Model.movingResistance, estimate, nominal]
  linarith only [hv, hvp, hz, he, hd, ha, ht, sq_nonneg p.1.1.1]

theorem consistent (n : ℕ) (z : J) (u : ℝ) (d : E) : (P n).Consistent z u d := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact dBase.differentiableAt.sub_const _
    · exact dUpper.differentiableAt.add_const _
  · intro i hi
    obtain rfl : i = 0 := by omega
    change upper z = fderiv ℝ base z ((P n).velocity z u d) + base z
    have hg : fderiv ℝ base z = dBase := (dBase.hasFDerivAt.sub_const 1).fderiv
    rw [hg]
    norm_num [upper, base, dUpper, dBase, state, slot, coord, HighData.velocity,
      HighData.driftVec, HighData.inputVec, P, S, model, Model.system, estimate,
      nominal, realCar, Examples.ACC.rel, injectLast]
    ring

theorem run (n : ℕ) :
    IsJointRunOn F S (fun _ ↦ command (P n).dir force3) path path (T n) := by
  have hc : command (P n).dir force3 = 3 := by simp [command, P, force3]
  rw [hc]
  have hd (t : ℝ) : HasDerivWithinAt path (0, 1) (T n) t :=
    ((hasDerivAt_const t (1 : ℝ)).prodMk ((hasDerivAt_id' t).const_add 6)).hasDerivWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    rw [S, force]
    norm_num [estimate, nominal, realCar]
  · intro t _
    change HasDerivWithinAt path (F (path t) 3) _ _
    have h : F (path t) 3 = (0, 1) := by
      norm_num [F, plant, path, realCar, Model.resistance, Real.sign_of_pos]
    rw [h]
    exact hd t
  · intro t _
    change HasDerivWithinAt path (field S (path t) 3) _ _
    have h : field S (path t) 3 = (0, 1) := by
      rw [S, model_dynamics _ _ _ (show 0 < (path t).1 from zero_lt_one)]
      norm_num [adaptive, path, estimate, nominal, realCar, Model.resistance, Real.sign_of_pos]
    rw [h]
    exact hd t

def obs (n : ℕ) :=
  highObserve (m := 2) (P n).c path path (T n) (τ.tick n) (P n).w (P n).v (P n).s

theorem zero_error : stateError path path = (fun _ ↦ (0 : E)) :=
  funext fun _ ↦ sub_self _

theorem inside {n : ℕ} {t : ℝ} (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) :
    (obs n).Inside t := by
  rw [obs, inside_highObserve_iff, zero_error]
  refine ⟨by norm_num [P], ?_, ?_⟩
  · intro k _ _ i
    norm_num [P]
  · rintro (_ | _)
    · norm_num [P, coord, path]
    · change |6 + t - (6 + τ.tick n)| < 1 / 20
      rw [add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith only [period n, ht.2]

/-- The continuous first hit occurs on the range face, not on an error face.
Checking the two sampled endpoints alone would not establish this claim. -/
theorem first (n : ℕ) : FirstAfter (obs n).Hit (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inr ⟨true, ?_⟩), ?_⟩
  · change |6 + τ.tick (n + 1) - (6 + τ.tick n)| = 1 / 20
    rw [add_sub_add_left_eq_sub, period]
    norm_num
  · exact fun _ ht ↦ (inside ⟨ht.1.le, ht.2⟩).not_hit

theorem residual : R.row force3 = 1 := by
  norm_num [R, force3, Envelope.row, Robust.robustRow, Robust.signedTerm]

/-- Every recentered search domain admits this common force. -/
def segment (n : ℕ) :
    HighPiece Bool Unit F (gap 1) path (fun _ ↦ id) 2 (τ.tick n) (T n) where
  y := path
  P := P n
  u := force3
  R := R
  out := rfl
  gains := rfl
  bound := bound n
  row := zero_le_one.trans residual.ge
  model _ _ := (zero_lt_one : (0 : ℝ) < 1)
  center := rfl
  run := run n
  smooth := by rw [zero_error]; exact contDiffOn_const
  consistent _ _ := consistent n _ _ _
  strict _ _ _ := Or.inl (by rw [residual]; exact zero_lt_one)
  sign _ _ _ hz := hz.le
  zero := rfl
  inside := inside ⟨le_rfl, τ.strict n.lt_succ_self⟩

theorem initial :
    ∀ i < 2, 0 ≤ physicalLevel (gap 1 ∘ path) (fun _ ↦ id) (T 0) i (τ.tick 0) := by
  have hz : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 ≤ 6 + τ.tick 0 - 1
    norm_num [hz]
  · have hd : HasDerivWithinAt (gap 1 ∘ path) 1 (T 0) (τ.tick 0) :=
      (((hasDerivAt_id' _).const_add 6).sub_const 1).hasDerivWithinAt
    have hu : UniqueDiffOn ℝ (T 0) := uniqueDiffOn_Icc (τ.strict (Nat.zero_lt_one))
    have ha : τ.tick 0 ∈ T 0 := left_mem_Icc.mpr (τ.strict (Nat.zero_lt_one)).le
    change 0 ≤ derivWithin (gap 1 ∘ path) (T 0) (τ.tick 0) + (6 + τ.tick 0 - 1)
    rw [hd.derivWithin (hu _ ha), hz]
    norm_num

/-- Link the two physical layers using the real plant's input degree. -/
theorem join (n : ℕ) : LayerLink (gap 1 ∘ path) (fun _ ↦ id) 2 (T n) (T (n + 1))
    (τ.tick (n + 1)) :=
  LayerLink.two (u := fun _ ↦ command (P n).dir force3)
    (v := fun _ ↦ command (P (n + 1)).dir force3) matched.1 (run n).plant (run (n + 1)).plant
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (uniqueDiffOn_Icc (τ.strict n.lt_succ_self))
    (uniqueDiffOn_Icc (τ.strict (n + 1).lt_succ_self))
    (right_mem_Icc.mpr (τ.strict n.lt_succ_self).le)
    (left_mem_Icc.mpr (τ.strict (n + 1).lt_succ_self).le)

/-- The complete first interval, including the old terminal residual at contact. -/
theorem through_contact : ∀ t ∈ T 0, ∀ i ≤ 2,
    0 ≤ physicalLevel (gap 1 ∘ path) (fun _ ↦ id) (T 0) i t :=
  (segment 0).contact (by decide) (first 0) initial

/-- Theorem 7.2 for every finite prefix, without a time-coverage premise. -/
theorem prefix_safe (N : ℕ) :
    ∀ t ∈ Icc (τ.tick 0) (τ.tick (N + 1)), 1 ≤ (path t).2 := by
  have h := theorem72_prefix (τ := τ) (m := 2) (N := N) (by decide)
    (fun n _ ↦ ⟨segment n, first n⟩) initial (fun n _ ↦ join n)
  exact fun t ht ↦ sub_nonneg.mp (h t ht)

/-- Theorem 7.2 on the half line. The time coverage follows from the detected
first contacts; the proof does not assume the terminal safety condition. -/
theorem distance_safe : ∀ t ∈ Ici (0 : ℝ), 1 ≤ (path t).2 := by
  have hcov := τ.covers_of_tendsto (Schedule.periodic_tendsto 0 (1 / 20) (by norm_num))
  have h := theorem72_multi (τ := τ) (m := 2) (by decide) segment first initial join hcov
  rw [show τ.tick 0 = 0 by simp [τ, Schedule.periodic]] at h
  exact fun t ht ↦ sub_nonneg.mp (h t ht)

/-- The same physical and nominal data enter the derivative measurements
at every switch, since the actual and nominal speeds stay at one. -/
def sensor : GapReset.Data where
  mass := realCar.mass
  mass_pos := realCar.mass_pos
  vp := realCar.vp
  v := 1
  σ₁ := 3 / 20
  σ₂ := 0
  σ₃ := 19 / 20
  dσ₂ := 0
  realForce := realCar.resistance
  nominalForce := estimate.resistance

/-- No fictitious acceleration observation before the first command.
Index zero is zero padding. Every later observation uses the actual
incoming force, so (7.37) leaves both offsets at zero. -/
def observation : ℕ → E
  | 0 => 0
  | n + 1 => sensor.sample (path (τ.tick (n + 1))).1 0 (force3 ())

theorem at_event (n : ℕ) :
    observation (n + 1) = 0 ∧ GapReset.update 0 (driftSum observation (n + 1)) = 0 ∧
    IsModelReset S S (path (τ.tick (n + 1))) (path (τ.tick (n + 1)))
      (path (τ.tick (n + 1))) 0 ∧ (obs (n + 1)).Inside (τ.tick (n + 1)) := by
  have h : ∀ k, observation k = 0 := by
    rintro (_ | k)
    · rfl
    · apply Prod.ext <;> norm_num [observation, sensor, GapReset.Data.sample, path, force3,
        realCar, estimate, nominal, Model.resistance, Real.sign_of_pos]
  refine ⟨h _, ?_, ⟨rfl, (add_zero _).symm⟩, (segment (n + 1)).inside⟩
  simp [driftSum, h, GapReset.update]

/-- If a zero *prior force* is instead used to calculate an innovation
at time zero, the same first command fails the strict restart test. -/
theorem zero_prior :
    let initialUpdate := GapReset.update 0 (sensor.sample 1 0 0)
    let post := sensor.sample 1 initialUpdate 3
    post.2 = 3 / 20 ∧ ¬ GapReset.Inside post (1 / 20) (1 / 20) := by
  norm_num [sensor, GapReset.Data.sample, GapReset.update, GapReset.Inside,
    realCar, estimate, nominal, Model.resistance, Real.sign_of_pos]

end
end Examples.ACCEventHold
