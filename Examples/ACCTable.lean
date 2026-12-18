module

public import Examples.ACCCandidate
import Mathlib.Tactic.NormNum

/-! # Exact data of Table 4.1

Speeds are in m/s, distances in m and forces in N. The two barrier gains
are varied by the case study and are not fields of this table.
-/

namespace Examples.ACCResistance

@[expose] public noncomputable section

def table : Model where
  mass := 1650
  vp := 1389 / 100
  l₀ := 10
  gravity := 981 / 100
  cd := 2 / 5
  ca := 2 / 5
  f₀ := 1 / 10
  f₁ := 5
  f₂ := 1 / 4
  mass_pos := by norm_num
  lead_nonneg := by norm_num
  distance_pos := by norm_num
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

def initial : ℝ × ℝ := (6, 100)
def desired : ℝ := 24
def rate : ℝ := 10
def penalty : ℝ := 1
def step : ℝ := 1 / 10

theorem positive : 0 < desired ∧ 0 < rate ∧ 0 < penalty ∧ 0 < step := by
  norm_num [desired, rate, penalty, step]

theorem limits : table.lower = -(32373 / 5) ∧ table.upper = 32373 / 5 := by
  norm_num [Model.lower, Model.upper, table]

end
end Examples.ACCResistance
