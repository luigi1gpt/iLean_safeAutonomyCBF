module

import IntegralDemo.HighExtrema
import ILeanSafeAutonomyCBF
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Infinitely many contacts of a double integrator at unit velocity

The position component reaches the edge of each recentered model box
after half a second. The velocity, state error and error derivatives do
not trigger. Both the physical state and its first output derivative
match across each switch.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ModelMatching
open SafeAutonomyCBF.EventDriven SafeAutonomyCBF.SampledData
open IntegralDemo.HighHold

namespace IntegralDemo.HighSequence

noncomputable section

def path (t : ℝ) : E := (t, 1)
def τ : Schedule := Schedule.periodic 0 (1 / 2) (by norm_num)
def T (n : ℕ) := Icc (τ.tick n) (τ.tick (n + 1))
def cell (n : ℕ) : HighData E ℝ Bool Unit 2 := { P with center := path (τ.tick n) }
def bounds : Envelope Unit := ⟨0, 0, 0, fun _ ↦ 1, fun _ ↦ 1⟩
def obs (n : ℕ) := highObserve (m := 2) P.c path path (T n) (τ.tick n) P.w P.v P.s

theorem period (n : ℕ) : τ.tick (n + 1) = τ.tick n + 1 / 2 := by
  simp [τ, Schedule.periodic, add_mul]

theorem zero_error : stateError path path = (fun _ ↦ (0 : E)) :=
  funext fun _ ↦ sub_self _

/-- A certified base bound of zero suffices even without computing new
exact extrema at every center. -/
theorem bound (n : ℕ) : HighBound (cell n) bounds := by
  refine ⟨?_, fun p _ i ↦ (column i p).ge, fun p _ i ↦ (column i p).le⟩
  intro p hp
  have hy : 1 - 1 / 2 ≤ p.1.1.2 := (hp.1.2 true).1
  have he : -(1 / 4) ≤ (p.1.2 1).1 := (abs_le.mp (hp.2.2.1 1 (by decide) false)).1
  have hd : -(1 / 4) ≤ p.2.1 := (abs_le.mp (hp.2.2.2.2 false)).1
  have hk : 0 ≤ P.comparison p := hp.2.2.2.1 1 (by decide)
  change 0 + 0 + 0 ≤ P.drift p + P.remainder p + P.comparison p + P.noise p
  rw [frozen, remainder_value, highest_term]
  linarith

theorem consistent (center : E) (z : J) (u : ℝ) (d : E) :
    HighData.Consistent {P with center := center} z u d := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact baseMap.differentiableAt
    · exact upperMap.differentiableAt
  · intro i hi
    obtain rfl : i = 0 := by omega
    change upper z = fderiv ℝ (⇑baseMap) z (P.velocity z u d) + base z
    rw [baseMap.hasFDerivAt.fderiv]
    change upper z = (z.1.2 + 0 + 0 + ((z.2 1).1 + 0 + 0)) + base z
    simp [upper]

theorem run (n : ℕ) : IsJointRunOn (field S) S
    (fun _ ↦ command P.dir (fun _ ↦ 0)) path path (T n) := by
  have h : command P.dir (fun _ ↦ 0) = 0 := by simp [command]
  rw [h]
  have hd (t : ℝ) : HasDerivWithinAt path (field S (path t) 0) (T n) t := by
    have hv : field S (path t) 0 = (1, 0) := by simp [field, S, path]
    rw [hv]
    exact ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1 : ℝ))).hasDerivWithinAt
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ hd t, fun t _ ↦ hd t⟩

theorem inside {n : ℕ} {t : ℝ} (ht : t ∈ Ico (τ.tick n) (τ.tick (n + 1))) :
    (obs n).Inside t := by
  rw [obs, inside_highObserve_iff, zero_error]
  refine ⟨by simp [P], ?_, ?_⟩
  · intro k _ _ i
    norm_num [P]
  · rintro (_ | _)
    · simp [P, coord, path, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [period n, ht.2]
    · norm_num [P, coord, path]

theorem first (n : ℕ) : FirstAfter (obs n).Hit (τ.tick n) (τ.tick (n + 1)) := by
  refine ⟨τ.strict n.lt_succ_self, Or.inr (Or.inr ⟨false, ?_⟩), ?_⟩
  · change |τ.tick (n + 1) - τ.tick n| = 1 / 2
    rw [period]
    norm_num
  · exact fun _ ht ↦ (inside ⟨ht.1.le, ht.2⟩).not_hit

theorem first_layer {n : ℕ} {t : ℝ} (ht : t ∈ T n) :
    physicalLevel (Prod.fst ∘ path) P.α (T n) 1 t = 1 + t := by
  change derivWithin id (T n) t + t = 1 + t
  have hu : UniqueDiffOn ℝ (T n) := uniqueDiffOn_Icc (τ.strict n.lt_succ_self)
  rw [((hasDerivAt_id t).hasDerivWithinAt).derivWithin (hu t ht)]

theorem initial : ∀ i < 2, 0 ≤ physicalLevel (Prod.fst ∘ path) P.α (T 0) i (τ.tick 0) := by
  have hz : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 ≤ τ.tick 0
    exact hz.ge
  · rw [first_layer (left_mem_Icc.mpr (τ.strict (Nat.zero_lt_one)).le), hz]
    norm_num

/-- The two constrained levels are functions of physical state alone. -/
def ψ (i : ℕ) (z : E) : ℝ := if i = 0 then z.1 else z.2 + z.1

theorem layers : StateLayers (field S) Prod.fst P.α 2 univ ψ := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    exact differentiableAt_fst
  · intro i hi z _ u
    obtain rfl : i = 0 := by omega
    change fderiv ℝ (@Prod.fst ℝ ℝ) z (field S z u) + z.1 = z.2 + z.1
    rw [fderiv_fst]
    change z.2 + 0 + z.1 = z.2 + z.1
    rw [add_zero]

theorem join (n : ℕ) :
    LayerLink (Prod.fst ∘ path) P.α 2 (T n) (T (n + 1)) (τ.tick (n + 1)) :=
  layers.link (u := fun _ ↦ command P.dir (fun _ ↦ 0))
    (v := fun _ ↦ command P.dir (fun _ ↦ 0)) (run n).plant (run (n + 1)).plant
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (uniqueDiffOn_Icc (τ.strict n.lt_succ_self))
    (uniqueDiffOn_Icc (τ.strict (n + 1).lt_succ_self))
    (right_mem_Icc.mpr (τ.strict n.lt_succ_self).le)
    (left_mem_Icc.mpr (τ.strict (n + 1).lt_succ_self).le)

/-- The initial derivative tests are performed after resetting the model. -/
theorem restart (n : ℕ) : (obs n).Inside (τ.tick n) := by
  have hreset : IsModelReset S S (path (τ.tick n)) (path (τ.tick n)) (path (τ.tick n)) 0 :=
    ⟨rfl, (add_zero _).symm⟩
  have hu : UniqueDiffOn ℝ (T n) := uniqueDiffOn_Icc (τ.strict n.lt_succ_self)
  have ha : τ.tick n ∈ T n := left_mem_Icc.mpr (τ.strict n.lt_succ_self).le
  rw [obs, high_inside_reset_iff (by decide) hreset (run n) hu ha
    (by simp [P]) (by simp [P])]
  rw [zero_error]
  simp [errorRate, P]

def segment (n : ℕ) :
    HighPiece Bool Unit (field S) Prod.fst path P.α 2 (τ.tick n) (T n) where
  y := path
  P := cell n
  u _ := 0
  R := bounds
  out := rfl
  gains := rfl
  bound := bound n
  row := by norm_num [bounds, Envelope.row, Robust.robustRow, Robust.signedTerm]
  model _ _ := mem_univ _
  center := rfl
  run := run n
  smooth := by rw [zero_error]; exact contDiffOn_const
  consistent _ _ := consistent (path (τ.tick n)) _ _ _
  strict t _ _ := by
    right
    change P.highest (jetAt 2 path path (T n) t) ≠ 0
    rw [highest]
    exact fun he ↦ one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun he (1, 0))
  sign _ _ _ hz := hz.le
  zero := rfl
  inside := restart n

/-- The multi-hold theorem applies on the full nonnegative ray. -/
theorem confirmed : ∀ t ∈ Ici (0 : ℝ), 0 ≤ (path t).1 := by
  have hcov := τ.covers_of_tendsto (Schedule.periodic_tendsto 0 (1 / 2) (by norm_num))
  have hs := theorem72_multi (τ := τ) (m := 2) (by decide) segment first initial join hcov
  have hz : τ.tick 0 = 0 := by simp [τ, Schedule.periodic]
  rw [hz] at hs
  exact hs

/-- Each of the three physical inequalities refers to the active domain. -/
theorem active : ∀ t ∈ Ici (τ.tick 0), ∀ i ≤ 2,
    0 ≤ physicalLevel (Prod.fst ∘ path) P.α (T (τ.index t)) i t :=
  theorem72_active (τ := τ) (m := 2) (by decide) segment first initial join
    (τ.covers_of_tendsto (Schedule.periodic_tendsto 0 (1 / 2) (by norm_num)))

/-! A separate initial condition yields a permanent hold. -/

def parked (_ : ℝ) : E := (5, 0)
def parking : HighData E ℝ Bool Unit 2 := {P with center := (5, 0)}
def parkingBound : Envelope Unit := {bounds with f := 1}

theorem parking_bound : HighBound parking parkingBound := by
  refine ⟨?_, fun p _ i ↦ (column i p).ge, fun p _ i ↦ (column i p).le⟩
  intro p hp
  have hx : 5 - 1 / 2 ≤ p.1.1.1 := (hp.1.2 false).1
  have hy : 0 - 1 / 2 ≤ p.1.1.2 := (hp.1.2 true).1
  have hz : -1 ≤ (p.1.2 0).1 := (abs_le.mp (hp.2.1 false)).1
  have he : -(1 / 4) ≤ (p.1.2 1).1 := (abs_le.mp (hp.2.2.1 1 (by decide) false)).1
  have hd : -(1 / 4) ≤ p.2.1 := (abs_le.mp (hp.2.2.2.2 false)).1
  change 1 + 0 + 0 ≤ P.drift p + P.remainder p + upper p.1 + P.noise p
  rw [frozen, remainder_value, highest_term, upper, base]
  linarith

theorem parking_run : IsJointRunOn (field S) S
    (fun _ ↦ command P.dir (fun _ ↦ 0)) parked parked (Ici 0) := by
  have h : command P.dir (fun _ ↦ 0) = 0 := by simp [command]
  rw [h]
  have hd (t : ℝ) : HasDerivWithinAt parked (field S (parked t) 0) (Ici 0) t := by
    have hv : field S (parked t) 0 = 0 := by simp [field, S, parked]
    rw [hv]
    exact (hasDerivAt_const t ((5, 0) : E)).hasDerivWithinAt
  exact ⟨fun _ _ ↦ mem_univ _, fun t _ ↦ hd t, fun t _ ↦ hd t⟩

theorem parked_inside (t : ℝ) :
    (highObserve (m := 2) P.c parked parked (Ici 0) 0 P.w P.v P.s).Inside t := by
  have he : stateError parked parked = (fun _ ↦ (0 : E)) := funext fun _ ↦ sub_self _
  rw [inside_highObserve_iff, he]
  simp [P, parked]

def still : HighPiece Bool Unit (field S) Prod.fst parked P.α 2 0 (Ici 0) where
  y := parked
  P := parking
  u _ := 0
  R := parkingBound
  out := rfl
  gains := rfl
  bound := parking_bound
  row := by norm_num [parkingBound, bounds, Envelope.row, Robust.robustRow, Robust.signedTerm]
  model _ _ := mem_univ _
  center := rfl
  run := parking_run
  smooth := by
    have he : stateError parked parked = (fun _ ↦ (0 : E)) := funext fun _ ↦ sub_self _
    rw [he]
    exact contDiffOn_const
  consistent _ _ := consistent (5, 0) _ _ _
  strict _ _ _ := by
    left
    norm_num [parkingBound, bounds, Envelope.row, Robust.robustRow, Robust.signedTerm]
  sign _ _ _ hz := hz.le
  zero := rfl
  inside := parked_inside 0

/-- All three physical inequalities, with no successor event. -/
theorem parked_forever : ∀ t ∈ Ici (0 : ℝ), ∀ i ≤ 2,
    0 ≤ physicalLevel (Prod.fst ∘ parked) P.α (Ici 0) i t := by
  apply still.forever (by decide) _ (fun t _ ↦ (parked_inside t).not_hit)
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change (0 : ℝ) ≤ 5
    norm_num
  · change 0 ≤ derivWithin (fun _ ↦ (5 : ℝ)) (Ici 0) 0 + 5
    norm_num

end

end IntegralDemo.HighSequence
