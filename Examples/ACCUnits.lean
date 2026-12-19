module

public import Examples.ACCMargin

/-! # ACC input units in (4.2), (4.3) and (4.28)

Keep one physical force as the actuator input. Dividing by mass and by
weight gives two different scales. Only the acceleration of the vehicle
includes the resistance term. The conversions do not identify the internal
variable used to draw a plot.
-/

open Set

namespace Examples.ACCResistance.Model

@[expose] public noncomputable section

variable (A : Model)

/-- Driving force per unit mass, in m/s². -/
def forcePerMass (u : ℝ) : ℝ := u / A.mass

/-- Driving force as a fraction of the vehicle weight, dimensionless. -/
def forceRatio (u : ℝ) : ℝ := u / (A.mass * A.gravity)

theorem forceRatio_eq (u : ℝ) :
    A.forceRatio u = A.forcePerMass u / A.gravity := by
  rw [forceRatio, forcePerMass, div_mul_eq_div_div]

/-- Both conversions recover the same physical input in newtons. -/
theorem recover_force (u : ℝ) :
    A.forcePerMass u * A.mass = u ∧ A.forceRatio u * (A.mass * A.gravity) = u :=
  ⟨div_mul_cancel₀ u A.mass_pos.ne',
    div_mul_cancel₀ u (mul_pos A.mass_pos A.gravity_pos).ne'⟩

/-- Equation (4.28), including both endpoints and unequal braking and drive limits. -/
theorem input_iff_forcePerMass (u : ℝ) :
    u ∈ A.system.inputs ↔
      A.forcePerMass u ∈ Icc (-A.cd * A.gravity) (A.ca * A.gravity) :=
  A.force_iff u

/-- Convert a mass-normalized bound to a weight-normalized bound. -/
theorem forcePerMass_iff_forceRatio (u : ℝ) :
    A.forcePerMass u ∈ Icc (-A.cd * A.gravity) (A.ca * A.gravity) ↔
      A.forceRatio u ∈ Icc (-A.cd) A.ca := by
  rw [A.forceRatio_eq, mem_Icc, mem_Icc, le_div_iff₀ A.gravity_pos,
    div_le_iff₀ A.gravity_pos]

theorem input_iff_forceRatio (u : ℝ) :
    u ∈ A.system.inputs ↔ A.forceRatio u ∈ Icc (-A.cd) A.ca :=
  (A.input_iff_forcePerMass u).trans (A.forcePerMass_iff_forceRatio u)

/-- The converted limits describe the full image, including both endpoints. -/
theorem forcePerMass_image :
    A.forcePerMass '' A.system.inputs = Icc (-A.cd * A.gravity) (A.ca * A.gravity) := by
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (A.input_iff_forcePerMass u).mp hu
  · intro ha
    have h : A.forcePerMass (a * A.mass) = a := mul_div_cancel_right₀ a A.mass_pos.ne'
    exact ⟨_, (A.input_iff_forcePerMass _).mpr (by rw [h]; exact ha), h⟩

/-- Every value in the dimensionless interval has an admissible force preimage. -/
theorem forceRatio_image :
    A.forceRatio '' A.system.inputs = Icc (-A.cd) A.ca := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (A.input_iff_forceRatio u).mp hu
  · intro hq
    have h : A.forceRatio (q * (A.mass * A.gravity)) = q :=
      mul_div_cancel_right₀ q (mul_pos A.mass_pos A.gravity_pos).ne'
    exact ⟨_, (A.input_iff_forceRatio _).mpr (by rw [h]; exact hq), h⟩

/-- Use the literal resistance from (4.2), including its sign convention. -/
theorem acceleration_eq_forcePerMass (v u : ℝ) :
    A.acceleration v u = A.forcePerMass u - A.resistance v / A.mass :=
  sub_div _ _ _

theorem acceleration_lt_forcePerMass {v : ℝ} (hv : 0 < v) (u : ℝ) :
    A.acceleration v u < A.forcePerMass u := by
  rw [A.acceleration_eq_forcePerMass]
  exact sub_lt_self _ (div_pos (A.resistance_pos hv) A.mass_pos)

/-- The admissible acceleration interval is translated at both ends. -/
theorem input_iff_acceleration (v u : ℝ) :
    u ∈ A.system.inputs ↔ A.acceleration v u ∈
      Icc (-A.cd * A.gravity - A.resistance v / A.mass)
        (A.ca * A.gravity - A.resistance v / A.mass) := by
  rw [A.input_iff_forcePerMass, A.acceleration_eq_forcePerMass, mem_Icc, mem_Icc,
    sub_le_sub_iff_right, sub_le_sub_iff_right]

/-- Adding the resistance back gives an admissible force for each net acceleration. -/
theorem acceleration_image (v : ℝ) :
    A.acceleration v '' A.system.inputs =
      Icc (-A.cd * A.gravity - A.resistance v / A.mass)
        (A.ca * A.gravity - A.resistance v / A.mass) := by
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (A.input_iff_acceleration v u).mp hu
  · intro ha
    have h : A.acceleration v (a * A.mass + A.resistance v) = a := by
      rw [acceleration, add_sub_cancel_right, mul_div_cancel_right₀ _ A.mass_pos.ne']
    exact ⟨_, (A.input_iff_acceleration v _).mpr (by rw [h]; exact ha), h⟩

end
end Examples.ACCResistance.Model
