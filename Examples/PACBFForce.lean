module

public import Examples.ACCTable
public import Examples.ACCUnits
public import ILeanSafeAutonomyCBF.Adaptive.TimedForce
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The force envelope in Section 6.2.3

Reuse the Table 4.1 physical data. The initial speed here is 20 m/s.
The start of the test interval is a local time origin. Figure 6.1
supplies the endpoint coefficients. The one-sample duration is an
explicit stress-test choice, not a duration recovered from the plot.
-/

open Set SafeAutonomyCBF.PACBF Examples.ACCResistance

namespace Examples.PACBFForce

@[expose] public noncomputable section

def start : ℝ × ℝ := (20, 100)

/-- A particular positive, globally Lipschitz continuation of the ramp. -/
def cd (t : ℝ) := max (1 / 5) (37 / 100 - 17 / 10 * max t 0)

theorem cd_bounds (t : ℝ) : cd t ∈ Icc (1 / 5) (37 / 100) := by
  unfold cd
  exact ⟨le_max_left _ _, max_le (by norm_num)
    (sub_le_self _ (mul_nonneg (by norm_num) (le_max_right _ _)))⟩

theorem cd_lip : ∃ K, LipschitzWith K cd := by
  have hl : ∃ K, LipschitzWith K (fun t : ℝ ↦ 17 / 10 * max t 0) :=
    ⟨_, (lipschitzWith_smul (17 / 10 : ℝ)).comp (LipschitzWith.id.max_const 0)⟩
  obtain ⟨K, h⟩ := hl
  exact ⟨_, ((LipschitzWith.const (37 / 100 : ℝ)).sub h).const_max (1 / 5)⟩

theorem cd_anti : Antitone cd := fun _ _ h ↦
  max_le_max le_rfl (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (by norm_num)) _)

theorem ramp {t : ℝ} (ht : t ∈ Icc 0 step) : cd t = 37 / 100 - 17 / 10 * t := by
  rw [cd, max_eq_left ht.1, max_eq_right]
  linarith [show t ≤ 1 / 10 from ht.2]

def limits : ForceBounds where
  mass := table.mass
  gravity := table.gravity
  brake := cd
  drive _ := table.ca
  mass_pos := table.mass_pos
  gravity_pos := table.gravity_pos
  brake_pos t := lt_of_lt_of_le (by norm_num) (cd_bounds t).1
  drive_pos _ := table.ca_pos
  brake_lip := cd_lip
  drive_lip := ⟨_, LipschitzWith.const _⟩

/-- (6.23) with time-varying braking. -/
theorem mem_iff (t u : ℝ) :
    u ∈ (limits.box.atTime t).inputs ↔
      -cd t * table.mass * table.gravity ≤ u ∧ u ≤ table.ca * table.mass * table.gravity :=
  limits.mem_iff _ _

theorem static_of_mem {t u : ℝ} (h : u ∈ (limits.box.atTime t).inputs) :
    u ∈ table.system.inputs := by
  obtain ⟨hl, hu⟩ := (mem_iff t u).mp h
  have hb : cd t ≤ table.cd := (cd_bounds t).2.trans (by norm_num [table])
  exact ⟨le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hb) table.mass_pos.le)
    table.gravity_pos.le) hl, hu⟩

theorem per_mass (t u : ℝ) :
    u ∈ (limits.box.atTime t).inputs ↔
      table.forcePerMass u ∈ Icc (-cd t * table.gravity) (table.ca * table.gravity) := by
  rw [mem_iff, Model.forcePerMass, mem_Icc, le_div_iff₀ table.mass_pos,
    div_le_iff₀ table.mass_pos, mul_right_comm _ table.gravity table.mass,
    mul_right_comm _ table.gravity table.mass]

theorem acceleration (t v u : ℝ) :
    u ∈ (limits.box.atTime t).inputs ↔ table.acceleration v u ∈
      Icc (-cd t * table.gravity - table.resistance v / table.mass)
        (table.ca * table.gravity - table.resistance v / table.mass) := by
  rw [per_mass, table.acceleration_eq_forcePerMass, mem_Icc, mem_Icc,
    sub_le_sub_iff_right, sub_le_sub_iff_right]

def onset : ℝ := limits.lower 0
def corrected : ℝ := limits.lower step

theorem onset_eq : onset = -(1197801 / 200) := by
  norm_num [onset, limits, ForceBounds.lower, cd, table, max_def]

theorem corrected_eq : corrected = -(32373 / 10) := by
  norm_num [corrected, limits, ForceBounds.lower, cd, step, table, max_def]

theorem onset_allowed : onset ∈ (limits.box.atTime 0).inputs := by
  rw [mem_iff, onset_eq]
  norm_num [cd, table, max_def]

theorem holds_iff (u : ℝ) :
    limits.Holds 0 step u ↔ u ∈ Icc corrected table.upper :=
  (limits.holds_iff_end positive.2.2.2.le (cd_anti.antitoneOn _)
    (fun _ _ _ _ _ ↦ le_rfl) u).trans (limits.mem_iff step u)

theorem corrected_allowed : limits.Holds 0 step corrected :=
  (holds_iff corrected).mpr ⟨le_rfl, by
    rw [corrected_eq, Examples.ACCResistance.limits.2]
    norm_num⟩

end
end Examples.PACBFForce
