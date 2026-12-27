module

import ILeanSafeAutonomyCBF
import all IntegralDemo.HighSequence
import IntegralDemo.HighExtrema
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two neighbours with one common command and one event clock

The ego position is t. One neighbour moves backwards from -3, the other
is parked at -2. Both pairwise barriers require a gap of at least one.
The moving neighbour triggers a reset after one time unit. The stationary
pair would have reached its own first face only after two time units.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData

namespace IntegralDemo.MultiAgent

noncomputable section

abbrev E := ℝ × ℝ

def coord : Bool → E →L[ℝ] ℝ
  | false => ContinuousLinearMap.fst ℝ ℝ ℝ
  | true => ContinuousLinearMap.snd ℝ ℝ ℝ

def speed (i : Bool) : ℝ := if i then -1 else 0

def S (i : Bool) : ControlAffineSystem E ℝ where
  f _ := (0, speed i)
  g _ := ContinuousLinearMap.inl ℝ ℝ ℝ
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def gap (z : E) : ℝ := z.1 - z.2 - 1

def pair (i : Bool) (t : ℝ) : E := (t, if i then -3 - t else -2)

def τ : Schedule := Schedule.periodic 0 1 zero_lt_one

theorem next (n : ℕ) : τ.tick (n + 1) = τ.tick n + 1 := by simp [τ, Schedule.periodic]

def box (z s : ℝ) : AgentBox ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := z
  w _ := 1
  v _ := 1 / 2
  s _ := s

def ego (n : ℕ) := box (τ.tick n) 2

def agent (n : ℕ) (i : Bool) := box (pair i (τ.tick n)).2 1

abbrev Face := Unit ⊕ Unit

def cell (n : ℕ) (i : Bool) := pairCell (ego n) (agent n i) gap

/-- Both safe centers have one and the same ego sample. -/
theorem nonempty (n : ℕ) : (jointPoints (ego n) (agent n) (fun _ ↦ gap)).Nonempty := by
  have mem (z s : ℝ) (hs : 0 ≤ s) : (z, 0, 0) ∈ (box z s).samples := by
    norm_num [AgentBox.samples, box, modelBox, hs]
  refine ⟨_, jointPoints_sync (mem _ 2 (by norm_num))
    (fun i ↦ mem _ 1 zero_le_one) ?_⟩
  intro i
  have ht : 0 ≤ τ.tick n := by simp [τ, Schedule.periodic]
  cases i <;> simp [gap, ego, agent, box, pair] <;> linarith

def R : Envelope Unit := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩

theorem grad (z : E) : HasFDerivAt gap (coord false - coord true) z :=
  ((coord false).hasFDerivAt.sub (coord true).hasFDerivAt).sub_const 1

theorem degree (i : Bool) : HasInputDegreeOn (field (S i)) gap univ 1 := by
  refine hasInputDegreeOn_field_iff.mpr (hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (grad z).differentiableAt, ?_⟩)
  intro z _ he
  rw [lieG, (grad z).fderiv] at he
  have h := DFunLike.congr_fun he 1
  norm_num [coord, S] at h

theorem column (n : ℕ) (i : Bool) (p : E × E × E) :
    (cell n i).col (S i) 1 p = 1 := by
  change fderiv ℝ gap _ ((S i).g _ 1) = 1
  rw [(grad _).fderiv]
  norm_num [coord, S]

theorem bound (n : ℕ) (i : Bool) :
    Bound (cell n i) (S i) id (fun _ : Unit ↦ 1) R (-1) := by
  refine ⟨?_, fun p _ _ ↦ (column n i p).ge, fun p _ _ ↦ (column n i p).le⟩
  intro p hp
  have hl : -(1 / 2) ≤ p.2.2.1 := (abs_le.mp (hp.2.2.2 (.inl ()))).1
  have hu : p.2.2.2 ≤ 1 / 2 := (abs_le.mp (hp.2.2.2 (.inr ()))).2
  have hk : 0 ≤ gap (p.1 + p.2.1) := hp.2.2.1
  have hv : speed i ≤ 0 := by cases i <;> norm_num [speed]
  simp only [Cell.base, Cell.drift, Cell.comparison, Cell.noise, cell, pairCell, id_eq,
    (grad _).fderiv, S, sub_apply]
  change -1 ≤ 0 - speed i + gap (p.1 + p.2.1) + (p.2.2.1 - p.2.2.2)
  linarith

/-- The same unit command works across the entire coupled domain. -/
theorem common (n : ℕ) {p : (ℝ × ℝ × ℝ) × (Bool → ℝ × ℝ × ℝ)}
    (hp : p ∈ jointPoints (ego n) (agent n) (fun _ ↦ gap)) (i : Bool) :
    0 ≤ modelCBFValue (S i) gap id (p.1.1, (p.2 i).1)
      (p.1.2.1, (p.2 i).2.1) (p.1.2.2, (p.2 i).2.2) 1 := by
  have hu : (fun _ : Unit ↦ (1 : ℝ)) ∈
      jointInputs {u | u () ∈ Icc (-2) 2} (fun _ : Bool ↦ pairInputs (-1) R) := by
    apply mem_jointInputs.mpr
    constructor
    · change (1 : ℝ) ∈ Icc (-2) 2
      norm_num
    · intro j
      norm_num [pairInputs, Robust.robustRow, Robust.signedTerm, R]
  simpa only [command, Finset.univ_unique, Finset.sum_singleton, one_smul] using
    Bound.joint_value (M := S) (α := fun _ ↦ id) (dir := fun _ ↦ 1) (bound n) hp hu i

theorem cmd : command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by simp [command]

theorem run (n : ℕ) (i : Bool) : IsJointRunOn (field (S i)) (S i)
    (fun _ ↦ command (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1))
    (pair i) (pair i) (eventWindow τ n) := by
  rw [cmd]
  have hd (t : ℝ) : HasDerivAt (pair i) (field (S i) (pair i t) 1) t := by
    have hv : field (S i) (pair i t) 1 = (1, speed i) := by simp [field, S]
    rw [hv]
    cases i
    · exact (hasDerivAt_id' t).prodMk (hasDerivAt_const t (-2 : ℝ))
    · exact (hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).const_sub (-3 : ℝ))
  exact ⟨fun _ _ ↦ by change (1 : ℝ) ∈ Icc (-2) 2; norm_num,
    fun t _ ↦ (hd t).hasDerivWithinAt, fun t _ ↦ (hd t).hasDerivWithinAt⟩

def obs (n : ℕ) (i : Bool) : Monitor Face :=
  observe (cell n i).c (field (S i)) (S i) (pair i) (pair i) 1 (τ.tick n)
    (cell n i).w (cell n i).v (cell n i).s

theorem inside (n : ℕ) (i : Bool) {t : ℝ} (ha : τ.tick n ≤ t)
    (hb : t < τ.tick n + (if i then 1 else 2)) : (obs n i).Inside t := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _) <;> simp [obs, observe, stateError, cell, ego, agent, box, pairCell]
  · rintro (_ | _) <;> norm_num [obs, observe, errorRate, cell, ego, agent, box, pairCell]
  · rintro (_ | _) <;> cases i <;>
      simp [obs, observe, pair, cell, ego, agent, box, pairCell, abs_lt] at hb ⊢ <;>
        constructor <;> linarith

def piece (n : ℕ) (i : Bool) :
    LowPiece Face Unit (field (S i)) gap (pair i) (τ.tick n) (eventWindow τ n) where
  y := pair i
  A := S i
  C := cell n i
  α := id
  dir _ := 1
  u _ := 1
  R := R
  j := -1
  D := univ
  out := rfl
  bound := bound n i
  row := by norm_num [R, Robust.robustRow, Robust.signedTerm]
  zero := rfl
  center := rfl
  degree := degree i
  plant _ _ := mem_univ _
  model _ _ := ⟨mem_univ _, mem_univ _⟩
  run := run n i
  velocity := by simp only [field, S]; exact continuousOn_const
  inside := by
    rw [cmd]
    exact inside n i le_rfl (by cases i <;> simp)

theorem monitor (n : ℕ) (i : Bool) : (piece n i).monitor = obs n i := by
  simp only [LowPiece.monitor, piece, cmd]
  rfl

theorem local_first (n : ℕ) (i : Bool) :
    FirstAfter (obs n i).Hit (τ.tick n) (τ.tick n + (if i then 1 else 2)) := by
  refine ⟨by cases i <;> simp, Or.inr (Or.inr ⟨if i then Sum.inr () else Sum.inl (), ?_⟩),
    fun t ht ↦ (inside n i ht.1.le ht.2).not_hit⟩
  cases i <;> simp [obs, observe, pair, cell, ego, agent, box, pairCell]

/-- A global reset truncates the stationary neighbour's local monitor. -/
theorem early (n : ℕ) :
    (piece n false).monitor.Inside (τ.tick (n + 1)) ∧
    FirstAfter (piece n true).monitor.Hit (τ.tick n) (τ.tick (n + 1)) := by
  rw [monitor, monitor, next]
  exact ⟨inside n false (by linarith) (by norm_num), local_first n true⟩

theorem initial (i : Bool) : 0 ≤ gap (pair i (τ.tick 0)) := by
  cases i <;> norm_num [τ, Schedule.periodic, pair, gap]

/-- Evaluate each actual coefficient with the model gain at the current
model position. The plant and its model agree on this run. -/
def coeff (n : ℕ) (ij : Bool × Unit) := (piece n ij.1).egoColumn ij.2

theorem col_value (n : ℕ) (i : Bool) (j : Unit) (t : ℝ) :
    (piece n i).egoColumn j t = 1 := by
  rw [LowPiece.egoColumn_eq _ (d := 0) (by rfl)]
  exact column n i _

def signHit (n : ℕ) := switches (coeff n) (τ.tick n)

theorem no_sign (n : ℕ) (t : ℝ) : ¬ signHit n t := by
  rintro ⟨i, h⟩
  exact h (by simp [coeff, col_value])

theorem first (n : ℕ) :
    FirstAfter (race (fun i ↦ (piece n i).monitor.Hit) (signHit n))
      (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inl ⟨true, (early n).2.2.1⟩, ?_⟩
  rintro t ht (⟨i, hi⟩ | hs)
  · rw [monitor] at hi
    have hb := ht.2
    rw [next] at hb
    exact (inside n i ht.1.le (by cases i <;> simp <;> linarith)).not_hit hi
  · exact no_sign n t hs

theorem dwell (n : ℕ) (i : Bool) :
    (piece n i).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) (1 / 2) 1 := by
  rw [monitor]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    constructor
    · cases j <;> norm_num [obs, observe, stateError, cell, ego, agent, box, pairCell]
    · intro t ht
      simpa [obs, observe, stateError] using ht.1
  · intro j
    constructor
    · cases j <;> norm_num [obs, observe, errorRate, cell, ego, agent, box, pairCell]
    · intro t ht
      simpa [obs, observe, errorRate] using ht.1
  · intro j
    constructor
    · cases j <;> norm_num [obs, observe, cell, ego, agent, box, pairCell]
    · intro t ht
      cases i <;> cases j <;> simp [obs, observe, pair, cell, ego, agent, box, pairCell, abs_le] <;>
        linarith [ht.1]

/-- Coverage obtained from the event rule and both neighbours' growth
bounds, without assuming that the clock is unbounded. -/
theorem covers : τ.Covers (Ici (τ.tick 0)) := by
  apply race_covers (d := fun _ ↦ 1 / 2)
    (localHit := fun n i ↦ (piece n i).monitor.Hit) (extra := signHit) first
  · intro n i h
    simpa using (dwell n i).dwell_le zero_lt_one h
  · exact fun n h ↦ (no_sign n _ h.2.1).elim
  · simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show (0 : ℝ) < 1 / 2 by norm_num)

/-- Split the pair monitor into the ego and neighbour monitors of §7.2.3. -/
def trace (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : Monitor Unit where
  e _ _ := 0
  de _ _ := 0
  shift t _ := f t - f (τ.tick n)
  w _ := 1
  v _ := 1 / 2
  s _ := r

def car (n : ℕ) := trace n id 2
def other (n : ℕ) (i : Bool) := trace n (fun t ↦ (pair i t).2) 1

theorem split_monitor (n : ℕ) (i : Bool) :
    (piece n i).monitor = (car n).pair (other n i) := by
  rw [monitor]
  simp only [obs, observe, stateError, errorRate, sub_self, map_zero,
    Monitor.pair, car, other, trace, cell, pairCell, ego, agent, box, Monitor.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | trivial | (funext t j; cases j <;> rfl)

theorem ego_dwell (n : ℕ) :
    (car n).Dwell (τ.tick n) (τ.tick (n + 1)) (1 / 2) 1 := by
  have h := dwell n false
  rw [split_monitor] at h
  exact ⟨fun j ↦ h.1 (.inl j), fun j ↦ h.2.1 (.inl j), fun j ↦ h.2.2 (.inl j)⟩

theorem peer_dwell (n : ℕ) (i : Bool) :
    (other n i).Dwell (τ.tick n) (τ.tick (n + 1)) (1 / 2) 1 := by
  have h := dwell n i
  rw [split_monitor] at h
  exact ⟨fun j ↦ h.1 (.inr j), fun j ↦ h.2.1 (.inr j), fun j ↦ h.2.2 (.inr j)⟩

theorem seven_first (n : ℕ) :
    FirstAfter (seven (car n) (other n) (coeff n) (τ.tick n))
      (τ.tick n) (τ.tick (n + 1)) := by
  rw [seven_eq_race]
  simpa only [split_monitor, signHit] using first n

theorem column_dwell (n : ℕ) : ColumnDwell (coeff n) (τ.tick n) (τ.tick (n + 1)) (1 / 2) 1 := by
  have hcol : coeff n = fun _ _ ↦ 1 := funext fun j ↦ funext fun t ↦ col_value n j.1 j.2 t
  rw [hcol]
  refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ by norm_num, ?_⟩
  intro j t ht
  simpa using ht.1

/-- Apply all seven guards to one ego trace and two measured neighbours. -/
theorem network :
    τ.Covers (Ici (τ.tick 0)) ∧ ∀ t ∈ Ici (τ.tick 0), ∀ i, 0 ≤ gap (pair i t) := by
  refine seven_low (τ := τ) (x := id) (y := fun i t ↦ (pair i t).2)
    (F := fun i ↦ field (S i)) (g := fun _ ↦ gap) (u := fun _ ↦ 1)
    (ego := car) (peers := other) (margin := fun _ ↦ 1 / 2) (speed := fun _ ↦ 1)
    piece (fun _ _ ↦ cmd) split_monitor ego_dwell peer_dwell column_dwell
    (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) seven_first ?_ initial
  simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
    (show (0 : ℝ) < 1 / 2 by norm_num)

/-- The physical command is common, and every barrier remains valid on
the entire ray even for the pair that never initiates an update. -/
theorem confirmed : ∀ t ∈ Ici (0 : ℝ), ∀ i, 1 ≤ t - (pair i t).2 := by
  have hs := multi_low (τ := τ) (x := pair) (F := fun i ↦ field (S i))
    (g := fun _ ↦ gap) (u := fun _ ↦ 1) (extra := signHit) piece
    (fun _ _ ↦ cmd) first initial covers
  have hz : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  rw [hz] at hs
  exact fun t ht i ↦ sub_nonneg.mp (hs t ht i)

end

end IntegralDemo.MultiAgent

/-! ## Second-order pairwise gaps with simultaneous contacts

The ego position t has unit velocity and zero acceleration. Two parked
neighbours at −1 and −2 yield relative safety margins t and t+1. In
these translated coordinates both systems are double integrators. Both
monitors trigger at every half step. Their robust input columns are 1.
-/

open IntegralDemo.HighSequence IntegralDemo.HighHold

namespace IntegralDemo.HighConvoy

noncomputable section

def position (i : Bool) : ℝ := if i then -2 else -1

def relative (i : Bool) (t : ℝ) : E := (t - position i - 1, 1)

def model (n : ℕ) (i : Bool) : HighData E ℝ Bool Unit 2 :=
  { P with center := relative i (τ.tick n) }

theorem lower (n : ℕ) (i : Bool) : HighBound (model n i) bounds := by
  refine ⟨?_, fun p _ j ↦ (column j p).ge, fun p _ j ↦ (column j p).le⟩
  intro p hp
  have hy : 1 - 1 / 2 ≤ p.1.1.2 := (hp.1.2 true).1
  have he : -(1 / 4) ≤ (p.1.2 1).1 := (abs_le.mp (hp.2.2.1 1 (by decide) false)).1
  have hd : -(1 / 4) ≤ p.2.1 := (abs_le.mp (hp.2.2.2.2 false)).1
  have hk : 0 ≤ P.comparison p := hp.2.2.2.1 1 (by decide)
  change 0 + 0 + 0 ≤ P.drift p + P.remainder p + P.comparison p + P.noise p
  rw [frozen, remainder_value, highest_term]
  linarith

def monitor (n : ℕ) (i : Bool) :=
  highObserve (m := 2) P.c (relative i) (relative i) (T n) (τ.tick n) P.w P.v P.s

theorem err (i : Bool) : stateError (relative i) (relative i) = fun _ ↦ (0 : E) :=
  funext fun _ ↦ sub_self _

theorem split {n : ℕ} (i : Bool) {t : ℝ} (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) :
    (monitor n i).Inside t := by
  rw [monitor, inside_highObserve_iff, err]
  refine ⟨by simp [P], ?_, ?_⟩
  · intro k _ _ j
    norm_num [P]
  · rintro (_ | _)
    · simp [P, coord, relative, abs_lt]
      constructor <;> linarith [ht.1, ht.2, period n]
    · norm_num [P, coord, relative]

theorem joint (n : ℕ) (i : Bool) : IsJointRunOn (field S) S
    (fun _ ↦ command P.dir (fun _ ↦ 0)) (relative i) (relative i) (T n) := by
  have hu : command P.dir (fun _ ↦ 0) = 0 := by simp [command]
  rw [hu]
  have hd (t : ℝ) : HasDerivAt (relative i) (field S (relative i t) 0) t := by
    have hv : field S (relative i t) 0 = (1, 0) := by simp [field, S, relative]
    rw [hv]
    exact (((hasDerivAt_id' t).sub_const (position i)).sub_const 1).prodMk (hasDerivAt_const t 1)
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ (hd t).hasDerivWithinAt,
    fun t _ ↦ (hd t).hasDerivWithinAt⟩

def piece (n : ℕ) (i : Bool) :
    HighPiece Bool Unit (field S) Prod.fst (relative i) P.α 2 (τ.tick n) (T n) where
  y := relative i
  P := model n i
  u _ := 0
  R := bounds
  out := rfl
  gains := rfl
  bound := lower n i
  row := by norm_num [bounds, Envelope.row, Robust.robustRow, Robust.signedTerm]
  model _ _ := mem_univ _
  center := rfl
  run := joint n i
  smooth := by rw [err]; exact contDiffOn_const
  consistent _ _ := consistent _ _ _ _
  strict t _ _ := by
    right
    change P.highest (jetAt 2 (relative i) (relative i) (T n) t) ≠ 0
    rw [highest]
    exact fun he ↦ one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun he (1, 0))
  sign _ _ _ hz := hz.le
  zero := rfl
  inside := split i ⟨le_rfl, τ.strict n.lt_succ_self⟩

theorem tied (n : ℕ) (i : Bool) :
    FirstAfter (piece n i).monitor.Hit (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inr ⟨false, ?_⟩),
    fun _ ht ↦ (split i ⟨ht.1.le, ht.2⟩).not_hit⟩
  change |τ.tick (n + 1) - position i - 1 - (τ.tick n - position i - 1)| = 1 / 2
  rw [show τ.tick (n + 1) - position i - 1 - (τ.tick n - position i - 1) = 1 / 2 by
    linarith [period n]]
  norm_num

def coeff (n : ℕ) (i : Bool) (t : ℝ) :=
  (model n i).col () (jetAt 2 (relative i) (relative i) (T n) t,
    iteratedDerivWithin 2 (stateError (relative i) (relative i)) (T n) t)

theorem coeff_one (n : ℕ) : coeff n = fun _ _ ↦ 1 := by
  funext i t
  exact IntegralDemo.HighHold.column () _

theorem first_global (n : ℕ) :
    FirstAfter (race (fun i ↦ (piece n i).monitor.Hit) (switches (coeff n) (τ.tick n)))
      (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, .inl ⟨false, (tied n false).2.1⟩, ?_⟩
  rintro t ht (⟨i, hi⟩ | hf)
  · exact (tied n i).2.2 t ht hi
  · rw [coeff_one] at hf
    exact hf.elim fun _ h ↦ h rfl

theorem margin (n : ℕ) (i : Bool) :
    (piece n i).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) (1 / 4) 1 := by
  change (monitor n i).Dwell _ _ _ _
  rw [monitor]
  refine ⟨fun j ↦ ⟨?_, ?_⟩, fun k _ _ j ↦ ⟨?_, ?_⟩, fun j ↦ ⟨?_, ?_⟩⟩
  · norm_num [highObserve, err, P]
  · intro t ht
    simpa [highObserve, err] using ht.1
  · norm_num [highObserve, err, P]
  · intro t ht
    simpa [highObserve, err] using ht.1
  · norm_num [highObserve, P]
  · intro t ht
    cases j <;> simp [highObserve, P, coord, relative, abs_le] <;> linarith [ht.1]

theorem coverage : τ.Covers (Ici (τ.tick 0)) := by
  refine high_race_covers (m := fun _ : Bool ↦ 2) (pairs := fun n i ↦ (piece n i).monitor)
    (cols := coeff) (margin := fun _ ↦ 1 / 4) (speed := fun _ ↦ 1) margin ?_
    (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) first_global ?_
  · intro n
    rw [coeff_one]
    refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ by norm_num, ?_⟩
    intro j t ht
    simpa using ht.1
  · simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (show (0 : ℝ) < 1 / 4 by norm_num)

theorem start (i : Bool) :
    ∀ k < 2, 0 ≤ physicalLevel (Prod.fst ∘ relative i) P.α (T 0) k (τ.tick 0) := by
  intro k hk
  have h := layers.eq_on (u := fun _ ↦ command P.dir (fun _ ↦ 0)) (joint 0 i).plant
    (fun _ _ ↦ mem_univ _) (uniqueDiffOn_Icc (τ.strict (Nat.zero_lt_one))) hk
  rw [h (left_mem_Icc.mpr (τ.strict (Nat.zero_lt_one)).le)]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals cases i <;> norm_num [ψ, relative, position, τ, Schedule.periodic]

theorem link (n : ℕ) (i : Bool) :
    LayerLink (Prod.fst ∘ relative i) P.α 2 (T n) (T (n + 1)) (τ.tick (n + 1)) :=
  layers.link (u := fun _ ↦ command P.dir (fun _ ↦ 0))
    (v := fun _ ↦ command P.dir (fun _ ↦ 0)) (joint n i).plant (joint (n + 1) i).plant
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (uniqueDiffOn_Icc (τ.strict n.lt_succ_self))
    (uniqueDiffOn_Icc (τ.strict (n + 1).lt_succ_self))
    (right_mem_Icc.mpr (τ.strict n.lt_succ_self).le)
    (left_mem_Icc.mpr (τ.strict (n + 1).lt_succ_self).le)

theorem confirmed : ∀ t ∈ Ici (0 : ℝ), ∀ i, 1 ≤ t - position i := by
  have hs := multi_high (τ := τ) (x := relative) (F := fun _ ↦ field S)
    (g := fun _ ↦ Prod.fst) (m := fun _ ↦ 2) (α := fun _ ↦ P.α)
    (u := fun _ ↦ 0) (extra := fun n ↦ switches (coeff n) (τ.tick n))
    (fun _ ↦ by decide) piece
    (fun _ _ ↦ by change command P.dir (fun _ ↦ 0) = 0; simp [command])
    first_global start link coverage
  have hz : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  rw [hz] at hs
  exact fun t ht i ↦ sub_nonneg.mp (hs t ht i)

end

end IntegralDemo.HighConvoy
