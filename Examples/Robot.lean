module

public import Examples.UnicycleLiftedDegree
public import Examples.UnicycleSafety
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 3.5. Robot parameters and the two obstacle rows

The dynamics use coordinates relative to the obstacle. Its centre is
inferred from Fig. 3.2. The simulation gives five initial coordinates.
For the force integrator we specify the missing sixth coordinate separately.
All row calculations use the linear unit gains of the preceding example.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Examples.Unicycle

namespace Examples.Robot

@[expose] public noncomputable section

def mass : ℝ := 1650
def radiusBound : ℝ := 5
def step : ℝ := 1 / 10
def desiredSpeed : ℝ := 5
def speedMax : ℝ := 5
def yawMax : ℝ := 0.6981
def angularMax : ℝ := 0.3491
def forceMax : ℝ := 3 * mass
def target : ℝ × ℝ := (65, 15)

/-- Centre read from the figure, an explicit modelling choice. -/
def centre : ℝ × ℝ := (40, 15)
def position (z : State) : ℝ × ℝ := (X z + centre.1, Y z + centre.2)
def initial : State := (-35, 0, 0, 0, 0)
/-- We choose zero initial force. The five physical coordinates do not fix it. -/
def initialAug : Aug := (initial, 0)

def stateLimits (z : State) : Prop :=
  V z ∈ Icc 0 speedMax ∧ yaw z ∈ Icc (-yawMax) yawMax

def inputLimits (u : Input) : Prop :=
  u.1 ∈ Icc (-angularMax) angularMax ∧ u.2 ∈ Icc (-forceMax) forceMax

theorem mass_pos : 0 < mass := by norm_num [mass]

/-- The text's sign condition on the minimum yaw rate excludes the
negative lower endpoint in the numerical data. -/
theorem yaw_lower_conflict : ¬ 0 ≤ -yawMax := by norm_num [yawMax]

theorem initial_data :
    position initial = (5, 15) ∧ V initial = 0 ∧ angle initial = 0 ∧ yaw initial = 0 ∧
    stateLimits initial ∧ inputLimits (0, initialAug.2) := by
  norm_num [position, centre, initialAug, initial, stateLimits, inputLimits, X, Y, V, angle, yaw,
    angularMax, forceMax, mass, speedMax, yawMax]

theorem initial_radius : radius initial = 35 := by
  norm_num [radius, X, Y, initial, Real.sqrt_eq_iff_eq_sq]

theorem noncentral : radius initial ≠ 0 := by rw [initial_radius]; norm_num

theorem initial_projection : N initial = -1 := by
  rw [N, initial_radius]
  norm_num [P, X, Y, angle, initial]

/-- No domain containing the given rest point admits the advertised pair.
The same obstruction survives the force integrator. -/
theorem channel_degeneracy {D : Set State} {A : Set Aug}
    (hz : initial ∈ D) (hy : initialAug ∈ A) :
    ¬ (sys mass).HasRelativeDegreeSetOn (margin radiusBound) D directions orders ∧
    ¬ (augmented mass).HasRelativeDegreeSetOn (liftedMargin radiusBound) A directions
      (fun _ ↦ 3) := by
  refine ⟨not_pair_at_rest mass radiusBound hz noncentral rfl, ?_⟩
  intro h
  have ha : (augmented mass).HasChannelDegreeOn (liftedMargin radiusBound) A (1, 0) 3 :=
    h 0
  apply ha.leading initialAug hy
  rw [lifted_row_three mass radiusBound (y := initialAug) noncentral]
  simp [initialAug, V, initial]

/-- The force column nevertheless gives order two, and the new force-rate
column gives the full augmented row order three at this same point. -/
theorem surviving_degrees :
    (sys mass).HasRelativeDegreeOn (margin radiusBound) {initial} 2 ∧
    (augmented mass).HasRelativeDegreeOn (liftedMargin radiusBound) {initialAug} 3 := by
  have hf := (force_degree_iff mass radiusBound mass_pos (singleton_nonempty initial)
    (by simpa using noncentral)).mpr (by simp [initial_projection])
  constructor
  · refine ⟨hf.nonempty, by decide, hf.smooth, ?_, ?_⟩
    · intro i hi z hz
      obtain rfl : i = 0 := by omega
      obtain rfl : z = initial := hz
      exact ContinuousLinearMap.ext fun u ↦ row_one mass radiusBound noncentral u
    · intro z hz he
      exact hf.leading z hz (by rw [he]; rfl)
  · apply (lifted_degree_iff mass radiusBound mass_pos (singleton_nonempty initialAug)
      (by simpa [initialAug] using noncentral)).mpr
    simp [initialAug, initial_projection]

/-- All three initial margins are positive with the chosen initial force. -/
theorem initial_levels (t : ℝ) :
    ∀ i < 3, (augmented mass).hocbfPsi (lifted radiusBound) unitGains i (t, initialAug) = 30 := by
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · norm_num [hocbfPsi_zero, lifted, initialAug, margin, initial_radius, radiusBound]
  · rw [initialAug, first mass radiusBound noncentral]
    norm_num [rate, initial_projection, margin, initial_radius, radiusBound,
      show V initial = 0 by rfl]
  · rw [initialAug, second_level mass radiusBound noncentral]
    norm_num [second, driftTwo, rate, margin, initial_radius, radiusBound,
      show V initial = 0 by rfl]

/-- The ordinary obstacle inequality ignores angular acceleration everywhere
off the centre. This alone does not force the controller to select zero. -/
theorem ordinary_value {z : State} (hr : radius z ≠ 0) (t w s : ℝ) :
    (sys mass).hocbfValue (margin radiusBound ∘ Prod.snd) unitGains 2 (t, z) (w, s) =
      second mass radiusBound z s := by
  rw [original_second mass radiusBound hr, second_level mass radiusBound hr]

theorem initial_rows (t w s ν : ℝ) :
    (sys mass).hocbfValue (margin radiusBound ∘ Prod.snd) unitGains 2 (t, initial) (w, s) =
      30 - s / mass ∧
    (augmented mass).hocbfValue (lifted radiusBound) unitGains 3 (t, initialAug) (w, ν) =
      30 - ν / mass := by
  rw [ordinary_value noncentral, initialAug, full_value mass radiusBound noncentral]
  simp only [second, printed, driftThree, driftTwo, rate, omitted, margin, initial_radius,
    initial_projection, radiusBound, show V initial = 0 by rfl]
  constructor <;> ring

/-- A precise comparison of steering authority. The angular coefficient
vanishes both at rest and on a straight radial approach. -/
theorem angular_effect {z : State} (hr : radius z ≠ 0) (t s ν w v : ℝ) :
    (augmented mass).hocbfValue (lifted radiusBound) unitGains 3 (t, z, s) (w, ν) -
      (augmented mass).hocbfValue (lifted radiusBound) unitGains 3 (t, z, s) (v, ν) =
      V z * K z * (w - v) := by
  rw [full_value mass radiusBound hr, full_value mass radiusBound hr]
  simp only [printed]
  ring

end
end Examples.Robot
