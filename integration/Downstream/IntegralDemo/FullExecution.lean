module

import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Infinite optimal execution with an exact uniform dwell certificate

At every nonnegative state the exact comparison minimum is max(0,a-2).
The minimum input 1 is also the unique optimal physical input, even after
accounting for the nonconstant optimal CLF slack. Model displacement is
the first face to touch, one second after each synchronization.
-/

open Set Filter SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData

namespace IntegralDemo.FullExecution

noncomputable section

def S : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := ContinuousLinearMap.id ℝ ℝ
  inputs := (InputBox.scalar 1 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def C (a : ℝ) : Cell ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := a
  w _ := 1
  v _ := 1
  s _ := 1
  b := id

def R (a : ℝ) : Envelope Unit := ⟨0, max 0 (a - 2), -1, fun _ ↦ 1, fun _ ↦ 1⟩

def Q (a : ℝ) : Program ℝ ℝ Unit where
  model := S
  y := a
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar 1 2
  inputs_eq := rfl
  dir _ := 1
  R := R a
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

def decision (a : ℝ) : (Unit → ℝ) × ℝ := (fun _ ↦ 1, 2 * a + a ^ 2)

theorem matched : MatchesOutput (field S) S id univ univ 1 := by
  have hd : S.HasRelativeDegreeOn id univ 1 := by
    refine hasRelativeDegreeOn_one_iff.mpr
      ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
    intro z _ he
    rw [lieG, fderiv_id] at he
    exact one_ne_zero (DFunLike.congr_fun he 1)
  exact ⟨hasInputDegreeOn_field_iff.mpr hd, hd⟩

/-- The same point attains all the extrema, even as the center increases. -/
theorem exact_bounds {a : ℝ} (ha : 0 ≤ a) : Exact (C a) S id (Q a).dir (R a) := by
  let k := max 0 (a - 2)
  have hk : 0 ≤ k := le_max_left _ _
  have hk' : a - 2 ≤ k := le_max_right _ _
  have hk'' : k ≤ a := max_le ha (by linarith)
  let p : ℝ × ℝ × ℝ := (a - 1, k - (a - 1), -1)
  have hsum : p.1 + p.2.1 = k := by dsimp [p]; ring
  have hp : p ∈ (C a).points := by
    refine ⟨⟨mem_univ _, fun _ ↦ ⟨le_rfl, ?_⟩⟩, fun _ ↦ ?_, ?_, fun _ ↦ ?_⟩
    · change a - 1 ≤ a + 1
      linarith
    · change |k - (a - 1)| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    · exact hk.trans hsum.ge
    · change |(-1 : ℝ)| ≤ 1
      norm_num
  have hf (q : ℝ × ℝ × ℝ) : (C a).drift S q = 0 :=
    map_zero (fderiv ℝ id (q.1 + q.2.1))
  have hn (q : ℝ × ℝ × ℝ) : (C a).noise q = q.2.2 := by simp [Cell.noise, C, fderiv_id]
  have hg (q : ℝ × ℝ × ℝ) : (C a).col S 1 q = 1 := by simp [Cell.col, C, S, fderiv_id]
  refine ⟨⟨⟨p, hp, hf p⟩, ?_⟩, ⟨⟨p, hp, hsum⟩, ?_⟩, ⟨⟨p, hp, hn p⟩, ?_⟩,
    fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩, fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · rintro _ ⟨q, hq, rfl⟩
    change max 0 (a - 2) ≤ q.1 + q.2.1
    have hy : a - 1 ≤ q.1 := (hq.1.2 ()).1
    have he : -1 ≤ q.2.1 := (abs_le.mp (hq.2.1 ())).1
    exact max_le hq.2.2.1 (by linarith)
  · rintro _ ⟨q, hq, rfl⟩
    rw [hn]
    exact (abs_le.mp (hq.2.2.2 ())).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).le

theorem command_eq (a : ℝ) (u : Unit → ℝ) : command (Q a).dir u = u () := by
  simp [command, Q]

theorem row (a : ℝ) (u : Unit → ℝ) :
    (R a).row u = u () - 1 + max 0 (a - 2) := by
  simp [R, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

theorem residual (a : ℝ) (u : Unit → ℝ) :
    (Q a).point.residual u = 2 * a * u () + a ^ 2 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a) a := by
    simpa using! (hasDerivAt_id' a).pow 2
  have hv : (fun x : ℝ ↦ ‖x - 0‖ ^ 2) = (fun x ↦ x ^ 2) := by
    funext x
    rw [sub_zero, Real.norm_eq_abs, sq_abs]
  change S.clfValue (fun x ↦ ‖x - 0‖ ^ 2) 1 a (command (Q a).dir u) = _
  rw [hv, command_eq]
  change fderiv ℝ (fun x : ℝ ↦ x ^ 2) a 0 + fderiv ℝ (fun x : ℝ ↦ x ^ 2) a (u ()) +
    1 * a ^ 2 = _
  rw [hd.hasFDerivAt.fderiv]
  simp
  ring

theorem cost (a : ℝ) (z : (Unit → ℝ) × ℝ) :
    (Q a).point.cost z = z.1 () ^ 2 + z.2 ^ 2 := by
  change ‖command (Q a).dir z.1‖ ^ 2 + 1 * z.2 ^ 2 = _
  rw [command_eq, Real.norm_eq_abs, sq_abs, one_mul]

theorem bounds {a : ℝ} (ha : 0 ≤ a) {z : (Unit → ℝ) × ℝ} (hz : (Q a).point.Feasible z) :
    1 ≤ z.1 () ∧ 2 * a + a ^ 2 ≤ z.2 := by
  have hu : command (Q a).dir z.1 ∈ (InputBox.scalar 1 2).inputs := hz.1.1
  rw [command_eq, InputBox.mem_scalar] at hu
  refine ⟨hu.1, le_trans ?_ hz.2⟩
  rw [residual]
  nlinarith [hu.1]

theorem optimum {a : ℝ} (ha : 0 ≤ a) : (Q a).point.IsOptimal (decision a) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change command (Q a).dir (decision a).1 ∈ (InputBox.scalar 1 2).inputs
    rw [command_eq]
    norm_num [decision]
  · change 0 ≤ (R a).row (decision a).1
    rw [row]
    simp [decision]
  · rw [residual]
    simp [decision]
  · intro z hz
    obtain ⟨hu, hδ⟩ := bounds ha hz
    rw [cost, cost]
    exact add_le_add (pow_le_pow_left₀ zero_le_one hu 2)
      (pow_le_pow_left₀ (by nlinarith [sq_nonneg a]) hδ 2)

theorem unique {a : ℝ} (ha : 0 ≤ a) (z : (Unit → ℝ) × ℝ) :
    (Q a).point.IsOptimal z ↔ z = decision a := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact optimum ha⟩
  obtain ⟨hu, hδ⟩ := bounds ha h.1
  have hp : 0 ≤ 2 * a + a ^ 2 := by nlinarith [sq_nonneg a]
  have hle := h.2 (decision a) (optimum ha).1
  rw [cost, cost] at hle
  change _ ≤ 1 ^ 2 + (2 * a + a ^ 2) ^ 2 at hle
  have hu' : z.1 () = 1 := by nlinarith [pow_le_pow_left₀ hp hδ 2]
  have hδ' : z.2 = 2 * a + a ^ 2 := by
    rw [hu'] at hle
    nlinarith
  exact Prod.ext (funext fun i ↦ by cases i; exact hu') hδ'

/-- The post-switch rate is zero for every input. Adding the full
unit restart reserve therefore keeps the same optimum. -/
theorem guarded {a : ℝ} (ha : 0 ≤ a) :
    (Q a).Certifies (C a) (field S) (fun _ _ ↦ 0) ∧
    ((Q a).guarded (C a) (fun _ _ ↦ 0) 1).IsOptimal (decision a) := by
  refine ⟨fun _ _ _ ↦ ?_, (Q a).guarded_optimal_of_optimal (optimum ha) (fun _ ↦ ?_)⟩
  · simp [Program.actualRate, Q, errorRate]
  · exact (zero_add _).le

/-- The initial padding and all subsequent innovations are zero.
`Step` checks this history against the old command at actual contact. -/
def sample : ℕ → ℝ := fun _ ↦ 0

theorem synchronized (n : ℕ) (a : ℝ) : IsModelReset S S a a a (driftSum sample n) := by
  refine ⟨rfl, ?_⟩
  simp [driftSum, sample]

theorem run (a : ℝ) (T : Set ℝ) :
    IsJointRunOn (field S) S (fun _ ↦ command (Q a).dir (decision a).1) id id T := by
  rw [command_eq]
  refine ⟨fun _ _ ↦ by norm_num [S, decision], ?_, ?_⟩ <;>
    intro t _ <;> change HasDerivWithinAt id ((0 : ℝ) + 1) _ t <;>
    rw [zero_add] <;> exact (hasDerivAt_id t).hasDerivWithinAt

def M (a : ℝ) := observe (C a).c (field S) S id id
  (command (Q a).dir (decision a).1) a (C a).w (C a).v (C a).s

theorem dwell (a b : ℝ) : (M a).Dwell a b 1 1 := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ ⟨?_, ?_⟩⟩
  · simp [M, observe, C, stateError]
  · intro t ht
    simpa [M, observe, C, stateError] using ht.1
  · simp [M, observe, C, errorRate]
  · intro t ht
    simpa [M, observe, C, errorRate] using ht.1
  · simp [M, observe, C]
  · intro t ht
    simp [M, observe, C, abs_of_nonneg (sub_nonneg.mpr ht.1)]

theorem first (a : ℝ) : FirstAfter (M a).Hit a (a + 1) := by
  refine ⟨by linarith, Or.inr (Or.inr ⟨(), ?_⟩), ?_⟩
  · change |a + 1 - a| = 1
    simp
  · intro t ht
    apply Monitor.Inside.not_hit
    have h : |t - a| < 1 := by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
    simpa [M, Monitor.Inside, observe, C, stateError, errorRate] using h

def τ : Schedule := ⟨fun n ↦ n, Nat.strictMono_cast⟩

def segment {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    LowPiece Unit Unit (field S) id id a (Icc a b) where
  y := id
  A := S
  C := C a
  α := id
  dir := (Q a).dir
  u := (decision a).1
  R := R a
  j := (R a).f + (R a).k + (R a).d
  D := univ
  out := rfl
  bound := (exact_bounds ha).separate
  row := (optimum ha).1.1.2
  zero := rfl
  center := rfl
  degree := matched.1
  plant := fun _ _ ↦ mem_univ _
  model := fun _ _ ↦ mem_univ _
  run := run a _
  velocity := by simp only [field, S]; exact continuousOn_const
  inside := (dwell a b).inside one_pos

def piece (n : ℕ) : LowPiece Unit Unit (field S) id id
    (τ.tick n) (Icc (τ.tick n) (τ.tick (n + 1))) :=
  segment (Nat.cast_nonneg n) _

theorem contact (n : ℕ) :
    FirstAfter (piece n).monitor.Hit (τ.tick n) (τ.tick (n + 1)) := by
  have hn : τ.tick (n + 1) = (n : ℝ) + 1 := Nat.cast_succ _
  change FirstAfter (M n).Hit (n : ℝ) (τ.tick (n + 1))
  rw [hn]
  exact first n

theorem uniform (n : ℕ) :
    (piece n).monitor.Dwell (τ.tick n) (τ.tick (n + 1)) 1 1 :=
  dwell n (τ.tick (n + 1))

/-- The preselected integer clock is also certified directly by the physical
contact, reset margin, and growth data on each closed piece. -/
theorem infinite :
    FullExecution τ (field S) id
      (fun n ↦ command (piece n).dir (piece n).u) (fun _ ↦ id) :=
  low_full_of_uniform τ (fun _ ↦ id) piece contact (fun _ ↦ rfl)
    (show 0 ≤ τ.tick 0 by simp [τ]) one_pos one_pos uniform

theorem verified :
    Tendsto τ.tick atTop atTop ∧ τ.Covers (Ici 0) ∧
      ContinuousOn (τ.stitch (fun _ ↦ (id : ℝ → ℝ))) (Ici 0) ∧
      ∀ t ∈ Ici 0, 0 ≤ τ.stitch (fun _ ↦ (id : ℝ → ℝ)) t := by
  have h0 : τ.tick 0 = 0 := by simp [τ]
  exact ⟨infinite.unbounded, by simpa only [h0] using infinite.covers,
    by simpa only [h0] using infinite.continuous, by simpa only [h0, id_eq] using infinite.safe⟩

/-- At an event itself this reads the new segment on its half-open domain. -/
theorem active {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1)) ∧
    τ.hold (fun n ↦ command (piece n).dir (piece n).u) t = 1 ∧
    HasDerivWithinAt (τ.stitch (fun _ ↦ (id : ℝ → ℝ))) 1
      (Ico (τ.tick (τ.index t)) (τ.tick (τ.index t + 1))) t := by
  obtain ⟨hi, hd, _⟩ := infinite.active (show τ.tick 0 ≤ t by simpa [τ] using ht)
  have hu : τ.hold (fun n ↦ command (piece n).dir (piece n).u) t = 1 :=
    command_eq (τ.index t) (decision (τ.index t)).1
  rw [hu] at hd
  exact ⟨hi, hu, by simpa only [field, S, zero_add, ContinuousLinearMap.id_apply] using hd⟩

/-- Keep the reset and optimizer evidence when constructing a run from a
single step. The innovation is read at contact with the old command. -/
def Step (n : ℕ) (a b u : ℝ) (x : ℝ → ℝ) : Prop :=
  b = a + 1 ∧ IsModelReset S S a a a (driftSum sample n) ∧
  Exact (C a) S id (Q a).dir (R a) ∧
  (∀ z, (Q a).point.IsOptimal z ↔ z = decision a) ∧
  (Q a).Certifies (C a) (field S) (fun _ _ ↦ 0) ∧
  ((Q a).guarded (C a) (fun _ _ ↦ 0) 1).IsOptimal (decision a) ∧
  u = command (Q a).dir (decision a).1 ∧ x = id ∧
  IsJointRunOn (field S) S (fun _ ↦ u) x id (Icc a b) ∧
  FirstAfter (M a).Hit a b ∧ sample (n + 1) = errorRate (field S) S (x b) b u

/-- Supply only a starting state and time, without assuming any future clock. -/
theorem from_initial {a₀ : ℝ} (ha₀ : 0 ≤ a₀) :
    ∃ (σ : Schedule) (u : ℕ → ℝ) (x : ℕ → ℝ → ℝ),
      σ.tick 0 = a₀ ∧ (∀ n, Step n (σ.tick n) (σ.tick (n + 1)) (u n) (x n)) ∧
      FullExecution σ (field S) id u x := by
  have hs : Tendsto (fun N ↦ ∑ _i ∈ Finset.range N, (1 : ℝ) / 1) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  have step (n : ℕ) (a : ℝ) (_ : True) (ha : 0 ≤ a) :
      ∃ b x, ∃ H : LowPiece Unit Unit (field S) id x a (Icc a b),
        True ∧ Step n a b (command H.dir H.u) x ∧ x a = a ∧ x b = b ∧
        FirstAfter H.monitor.Hit a b ∧ H.monitor.Dwell a b 1 1 := by
    let h := segment ha (a + 1)
    refine ⟨a + 1, id, h, trivial, ?_, rfl, rfl, first a, dwell a (a + 1)⟩
    exact ⟨rfl, synchronized n a, exact_bounds ha, unique ha, (guarded ha).1, (guarded ha).2,
      rfl, rfl, h.run, first a, by simp [sample, errorRate]⟩
  obtain ⟨σ, s, u, x, h0, ht, he, full⟩ := exists_low_full_of_step
    (ι := Unit) (κ := Unit) (F := field S) (g := id) id id (fun _ _ ↦ True) Step a₀
    trivial ha₀ (η := fun _ ↦ 1) (L := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ one_pos) hs step
  refine ⟨σ, u, x, (ht 0).trans h0, fun n ↦ ?_, full⟩
  rw [ht n, ht (n + 1)]
  exact (he n).2.1.1

end

end IntegralDemo.FullExecution
