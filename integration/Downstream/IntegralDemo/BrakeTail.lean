module

public import ILeanSafeAutonomyCBF
public import IntegralDemo.BrakeBounds
public import IntegralDemo.BrakePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # One braking event followed by a permanent rest (EVT-133)

The exact model follows the same piecewise path as the plant. The velocity
displacement first reaches its unit limit at time one. Recenter there and
change the force to zero. No further event or clock coverage is assumed.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open IntegralDemo.HighHold

namespace IntegralDemo.BrakeTail

@[expose] public noncomputable section

def observeAt (T : Set ℝ) (a : ℝ) : HighMonitor Bool 2 :=
  highObserve P.c path path T a (cell (path a)).w (cell (path a)).v (cell (path a)).s

theorem zero_error : stateError path path = (fun _ ↦ (0 : E)) :=
  funext fun _ ↦ sub_self _

/-- All error slots vanish, so only the two displacement tests remain. -/
theorem inside_iff (T : Set ℝ) (a t : ℝ) :
    (observeAt T a).Inside t ↔
      |(path t).1 - (path a).1| < 1 ∧ |(path t).2 - (path a).2| < 1 := by
  rw [observeAt, inside_highObserve_iff, zero_error]
  have h : ∀ k, 1 ≤ k → k ≤ 2 → ∀ i, |P.c i
      (iteratedDerivWithin k (fun _ ↦ (0 : E)) T t)| < (cell (path a)).v k i := by
    intro k _ _ i
    norm_num [cell]
  rw [and_iff_right (by norm_num [cell]), and_iff_right h]
  exact ⟨fun hs ↦ ⟨hs false, hs true⟩, fun hs i ↦ by cases i; exact hs.1; exact hs.2⟩

theorem brake_inside {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (observeAt (Icc 0 1) 0).Inside t := by
  rw [inside_iff, start, on_brake ht.2.le]
  simp only [braking, abs_lt]
  have ht' : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le)
  constructor <;> constructor <;> nlinarith [ht.1, ht.2, sq_nonneg t]

/-- At first contact the displacement tests read 1/2 for position and 1
for velocity. No error or error derivative contributes to this event. -/
theorem contact_values :
    |(path 1).1 - (path 0).1| = 1/2 ∧ |(path 1).2 - (path 0).2| = 1 := by
  rw [start, on_rest le_rfl]
  norm_num

theorem rest_inside {t : ℝ} (ht : 1 ≤ t) : (observeAt (Ici 1) 1).Inside t := by
  rw [inside_iff, on_rest ht, on_rest le_rfl]
  norm_num

/-- The certified force rows are distinct from the two physical terminal
values in switch_values. Both rows are strictly positive. -/
theorem force_rows :
    (bounds (path 0)).row (fun _ ↦ -1) = 3/2 ∧
    (bounds (path 1)).row (fun _ ↦ 0) = 1 := by
  rw [start, on_rest le_rfl]
  norm_num [bounds, Envelope.row, Robust.robustRow, Robust.signedTerm]

def piece (T : Set ℝ) (a u : ℝ)
    (solve : IsJointRunOn (field S) S (fun _ ↦ u) path path T)
    (hrow : 0 < (bounds (path a)).row (fun _ ↦ u)) :
    HighPiece Bool Unit (field S) Prod.fst path P.α 2 a T where
  y := path
  P := cell (path a)
  u _ := u
  R := bounds (path a)
  out := rfl
  gains := rfl
  bound := bound _
  row := hrow.le
  model _ _ := mem_univ _
  center := rfl
  run := by
    have h : command (cell (path a)).dir (fun _ ↦ u) = u := by simp [command, cell, P]
    rw [h]
    exact solve
  smooth := by rw [zero_error]; exact contDiffOn_const
  consistent _ _ := consistent _ _ _ _
  strict _ _ _ := Or.inl hrow
  sign _ _ _ hz := hz.le
  zero := rfl
  inside := (inside_iff T a a).mpr (by norm_num)

def brake : HighPiece Bool Unit (field S) Prod.fst path P.α 2 0 (Icc 0 1) :=
  piece _ _ _ brake_run (by rw [force_rows.1]; norm_num)

def rest : HighPiece Bool Unit (field S) Prod.fst path P.α 2 1 (Ici 1) :=
  piece _ _ _ rest_run (by rw [force_rows.2]; exact zero_lt_one)

theorem first : FirstAfter brake.monitor.Hit 0 1 := by
  refine ⟨zero_lt_one, Or.inr (Or.inr ⟨true, contact_values.2⟩), ?_⟩
  exact fun _ ht ↦ (brake_inside ⟨ht.1.le, ht.2⟩).not_hit

theorem no_hit : ∀ t ∈ Ioi (1 : ℝ), ¬ rest.monitor.Hit t :=
  fun _ ht ↦ (rest_inside (le_of_lt ht)).not_hit

/-- Only ticks 0 and 1 index the finite prefix. -/
def clock : Schedule := Schedule.periodic 0 1 zero_lt_one

/-- A direct application of EVT-133, including the link from the final
finite interval to the ray. N = 0 leaves no *internal* prefix links. -/
theorem confirmed : ∀ t ∈ Ici (0 : ℝ), 0 ≤ (path t).1 := by
  have h₀ : clock.tick 0 = 0 := by norm_num [clock, Schedule.periodic]
  have h₁ : clock.tick (0 + 1) = 1 := by norm_num [clock, Schedule.periodic]
  have hw : eventWindow clock 0 = Icc 0 1 := by rw [eventWindow, h₀, h₁]
  have tail : ∃ H : HighPiece Bool Unit (field S) Prod.fst path P.α 2
      (clock.tick (0 + 1)) (Ici (clock.tick (0 + 1))),
      ∀ t ∈ Ioi (clock.tick (0 + 1)), ¬ H.monitor.Hit t := by
    rw [h₁]
    exact ⟨rest, no_hit⟩
  obtain ⟨last, hn⟩ := tail
  have hs := theorem72_tail (τ := clock) (N := 0) (m := 2) (by decide)
    (by
      intro n hn
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
      rw [hw, h₀, h₁]
      exact ⟨brake, first⟩)
    (by rw [hw, h₀]; exact initial)
    (fun n h ↦ False.elim (Nat.not_lt_zero n h)) last
    (by rw [hw, h₁]; exact link) hn
  rw [h₀] at hs
  exact hs

end

end IntegralDemo.BrakeTail
