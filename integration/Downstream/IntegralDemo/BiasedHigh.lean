module

import IntegralDemo.BiasedHighExtrema
import all IntegralDemo.HighHold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Nonzero model error on the first high-order hold

With a constant acceleration offset the physical position is quadratic,
although the estimated position stays fixed. Every derivative, including
at the first contact, uses the closed time domain of this execution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open IntegralDemo.HighHold

namespace IntegralDemo.BiasedHigh

noncomputable section

def F (z : E) (u : ℝ) : E := (z.2, u + 1 / 8)
def x (t : ℝ) : E := (3 + t ^ 2 / 16, t / 8)
def y (_ : ℝ) : E := (3, 0)
def I : Set ℝ := Icc 0 1
def u₀ (_ : Unit) : ℝ := 0
def monitor := highObserve (m := 2) Q.c x y I 0 Q.w Q.v Q.s

theorem degree : MatchesOutput F Q.A Q.b univ univ 2 := by
  have hv : chain F Q.b 1 = Prod.snd := by
    funext z
    change fderiv ℝ Prod.fst z (F z 0) = _
    rw [fderiv_fst]
    rfl
  have model_order : Q.A.HasRelativeDegreeOn Q.b univ 2 := by
    refine ⟨univ_nonempty, by decide, ?_, ?_, matched.2.leading⟩
    · intro i hi
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact matched.2.smooth 0 hi
      · exact matched.2.smooth 1 hi
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact matched.2.lower 0 hi
  refine ⟨⟨univ_nonempty, by decide, ?_, ?_, ?_⟩, model_order⟩
  · intro i hi z _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact differentiableAt_fst
    · rw [hv]
      exact differentiableAt_snd
  · intro i hi z _ u
    obtain rfl : i = 0 := by omega
    change fderiv ℝ Prod.fst z (F z u) = fderiv ℝ Prod.fst z (F z 0)
    rw [fderiv_fst]
    rfl
  · intro z _
    refine ⟨1, ?_⟩
    rw [show 2 - 1 = 1 from rfl, hv, rate, rate, fderiv_snd]
    change (1 : ℝ) + 1 / 8 ≠ 0 + 1 / 8
    norm_num

theorem zero_command : command Q.dir u₀ = 0 := by simp [command, u₀]

theorem unique_diff : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one

theorem pos_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 16) (t / 8) t := by
  convert ((hasDerivAt_id' t).pow 2).div_const 16 using 1
  ring

theorem vel_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s / 8) (1 / 8) t :=
  (hasDerivAt_id' t).div_const 8

theorem joint : IsJointRunOn F Q.A (fun _ ↦ command Q.dir u₀) x y I := by
  rw [zero_command]
  refine ⟨fun _ _ ↦ (show (0 : ℝ) ∈ box.inputs by norm_num [box]), ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt x (t / 8, 0 + 1 / 8) I t
    rw [zero_add]
    exact (((pos_deriv t).const_add 3).prodMk (vel_deriv t)).hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt y (field S (y t) 0) I t
    rw [show field S (y t) 0 = 0 by simp [field, S, y]]
    exact (hasDerivAt_const t (3, (0 : ℝ))).hasDerivWithinAt

theorem error_eq : stateError x y = fun t ↦ (t ^ 2 / 16, t / 8) := by
  funext t
  simp [stateError, x, y]

theorem nonzero {t : ℝ} (ht : 0 < t) : stateError x y t ≠ 0 := by
  rw [error_eq]
  exact fun h ↦ (div_pos ht (by norm_num : (0 : ℝ) < 8)).ne' (congrArg Prod.snd h)

theorem smooth : ContDiffOn ℝ 2 (stateError x y) I := by
  rw [error_eq]
  fun_prop

theorem error_rate : EqOn (iteratedDerivWithin 1 (stateError x y) I)
    (fun t ↦ (t / 8, 1 / 8)) I := by
  intro t ht
  rw [iteratedDerivWithin_one, error_eq]
  exact ((pos_deriv t).prodMk (vel_deriv t)).hasDerivWithinAt.derivWithin (unique_diff t ht)

theorem error_accel {t : ℝ} (ht : t ∈ I) :
    iteratedDerivWithin 2 (stateError x y) I t = (1 / 8, 0) := by
  rw [show 2 = 1 + 1 from rfl, iteratedDerivWithin_succ, derivWithin_congr error_rate (error_rate ht)]
  exact ((vel_deriv t).prodMk (hasDerivAt_const t ((1 : ℝ) / 8))).hasDerivWithinAt.derivWithin
    (unique_diff t ht)

theorem initial_levels : Q.Safe (jetAt 2 x y I 0) := by
  have h : iteratedDerivWithin 1 (stateError x y) I 0 = (0 / 8, 1 / 8) :=
    error_rate (left_mem_Icc.mpr zero_le_one)
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · change 0 ≤ (y 0).1 + (iteratedDerivWithin 0 (stateError x y) I 0).1
    norm_num [y, error_eq]
  · change 0 ≤ (y 0).2 + (iteratedDerivWithin 1 (stateError x y) I 0).1 +
      ((y 0).1 + (iteratedDerivWithin 0 (stateError x y) I 0).1)
    rw [h]
    norm_num [y, error_eq]

theorem interior {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : monitor.Inside t := by
  have ht' : t ∈ I := ⟨ht.1, ht.2.le⟩
  rw [monitor, inside_highObserve_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [error_eq]
    rintro (_ | _)
    · change |t ^ 2 / 16| < 1 / 4
      rw [abs_of_nonneg (by positivity)]
      nlinarith [ht.1, ht.2]
    · change |t / 8| < 1 / 4
      rw [abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
      linarith [ht.2]
  · intro k hk hm
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · rw [error_rate ht']
      rintro (_ | _)
      · change |t / 8| < 1 / 8
        rw [abs_of_nonneg (div_nonneg ht.1 (by norm_num))]
        linarith [ht.2]
      · norm_num [Q, P, coord]
    · rw [error_accel ht']
      rintro (_ | _) <;> norm_num [Q, P, coord]
  · intro i
    simp [y, Q]

theorem contact : FirstAfter monitor.Hit 0 1 := by
  refine ⟨zero_lt_one, Or.inr (Or.inl ⟨1, le_rfl, by decide, false, ?_⟩), ?_⟩
  · change |coord false (iteratedDerivWithin 1 (stateError x y) I 1)| = 1 / 8
    rw [error_rate (show (1 : ℝ) ∈ I from right_mem_Icc.mpr zero_le_one)]
    norm_num [coord]
  · exact fun _ ht ↦ (interior ⟨ht.1.le, ht.2⟩).not_hit

/-- The lower recursion is computed using the drift alone. -/
theorem drift : Q.DriftOn := by
  refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
  · intro p _ i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact baseMap.differentiableAt
    · exact upperMap.differentiableAt
  · intro p _ i hi
    obtain rfl : i = 0 := by omega
    change upper p.1 = fderiv ℝ (⇑baseMap) p.1 (Q.driftVec p.1) + base p.1
    rw [baseMap.hasFDerivAt.fderiv]
    rfl

/-- Check the input column and the highest-error direction separately
over the monitor box, before selecting a command or proving safety. -/
theorem uniform : Q.UniformOn univ := by
  apply drift.uniformOn_of_columns
  · intro u _
    exact ⟨fun _ ↦ u, by simp [command, Q, P]⟩
  · intro p _ i hi j
    obtain rfl : i = 0 := by omega
    change fderiv ℝ (⇑baseMap) p.1 (Q.inputVec p.1 (Q.dir j)) = 0
    rw [baseMap.hasFDerivAt.fderiv]
    exact zero_add _
  · intro p _ i hi
    obtain rfl : i = 0 := by omega
    change fderiv ℝ (⇑baseMap) p.1 (injectLast E 2 p.2) = 0
    rw [baseMap.hasFDerivAt.fderiv]
    exact zero_add _

theorem actual : ∀ t ∈ I, Q.Consistent (jetAt 2 x y I t)
    (command Q.dir u₀) (iteratedDerivWithin 2 (stateError x y) I t) :=
  uniform.on_hold (F := F) (x := x) (y := y) (a := 0) (b := 1)
    (by decide) (mem_univ _) (fun _ _ ↦ mem_univ _) rfl joint smooth
    (interior ⟨le_rfl, zero_lt_one⟩) contact

/-- Direct downstream application of the single-hold theorem. -/
theorem confirmed : ∀ t ∈ I, 0 ≤ Q.b (x t) ∧ Q.Safe (jetAt 2 x y I t) ∧
    0 ≤ Q.terminal (jetAt 2 x y I t) (command Q.dir u₀)
      (iteratedDerivWithin 2 (stateError x y) I t) :=
  theorem72_on_hold (F := F) (x := x) (y := y) (a := 0) (b := 1) (u := u₀)
    (by decide) exact_bounds zero_row (fun _ _ ↦ mem_univ _) rfl joint smooth actual
    (fun _ _ ↦ highest_ne _) (fun _ _ _ hz ↦ hz.le) rfl initial_levels
    (interior ⟨le_rfl, zero_lt_one⟩) contact

/-- The lifted inequalities transfer to all three levels on the physical path. -/
theorem physical_safe {t : ℝ} (ht : t ∈ I) :
    ∀ i ≤ 2, 0 ≤ physicalLevel (Q.b ∘ x) Q.α I i t :=
  (Q.physical_iff (by decide) joint smooth unique_diff actual ht).mpr (confirmed t ht).2

theorem terminal_zero (z : J) (d : E) :
    Q.terminal z 0 d = d.1 + (z.1.2 + (z.2 1).1) + upper z := by
  change P.terminal z 0 d = _
  rw [HighData.terminal, grad]
  norm_num [upper, base, HighData.velocity, HighData.driftVec, HighData.inputVec, injectLast, P, S]

theorem physical_terminal {t : ℝ} (ht : t ∈ I) :
    physicalLevel (Q.b ∘ x) Q.α I 2 t = 3 + t ^ 2 / 16 + t / 4 + 1 / 8 := by
  have h := Q.trace_eq_physical (by decide) joint smooth unique_diff actual (le_refl 2) ht
  rw [← h, HighData.trace, ite_eq_right (lt_irrefl 2)]
  rw [zero_command, error_accel ht, terminal_zero]
  simp only [upper, base, jetAt, Fin.val_one, Fin.val_zero, error_rate ht, iteratedDerivWithin_zero]
  rw [error_eq]
  simp [y]
  ring

/-- Frozen decision with the model centered at the target and unit weights. -/
def event := exact_bounds.program box rfl Q.center zero_lt_one zero_lt_one

theorem feasible : event.point.Feasible (u₀, 0) := by
  rw [event, Program.feasible_iff]
  change command Q.dir u₀ ∈ box.inputs ∧ 0 ≤ (B.withRemainder (-(3 / 8))).row u₀ ∧
    Q.A.clfValue (fun z ↦ ‖z - Q.center‖ ^ 2) 1 Q.center (command Q.dir u₀) ≤ 0
  rw [zero_command]
  refine ⟨by norm_num [box], zero_row, ?_⟩
  have h : Q.A.f Q.center = 0 := rfl
  simp [clfValue, lieF, lieG, h]

theorem optimum : event.point.IsOptimal (u₀, 0) := by
  refine ⟨feasible, ?_⟩
  rintro ⟨u, δ⟩ _
  change ‖command Q.dir u₀‖ ^ 2 + 1 * (0 : ℝ) ^ 2 ≤ ‖command Q.dir u‖ ^ 2 + 1 * δ ^ 2
  rw [zero_command]
  simpa using add_nonneg (sq_nonneg ‖command Q.dir u‖) (sq_nonneg δ)

/-- The same optimal decision is reused by the feasibility-to-hold bridge. -/
theorem from_optimum : ∀ t ∈ I, 0 ≤ Q.b (x t) ∧ Q.Safe (jetAt 2 x y I t) ∧
    0 ≤ Q.terminal (jetAt 2 x y I t) (command Q.dir u₀)
      (iteratedDerivWithin 2 (stateError x y) I t) :=
  exact_bounds.safe_of_feasible (F := F) (x := x) (y := y) (a := 0) (b := 1)
    (box := box) (hb := rfl) (target := Q.center) (hε := zero_lt_one) (hp := zero_lt_one)
    (z := (u₀, 0)) (by decide) optimum.1 (fun u _ ↦ uniform u (mem_univ _))
    (fun _ _ ↦ mem_univ _) rfl joint smooth (fun _ _ ↦ highest_ne _)
    (fun _ _ _ hz ↦ hz.le) rfl initial_levels (interior ⟨le_rfl, zero_lt_one⟩) contact

/-- Reuse the same lower levels for all commands, but deliberately weaken
the comparison lower bound by 3/4. This isolates envelope conservatism. -/
def loose : Envelope Unit := { B with k := 11 / 8 }

theorem common : CommonBound Q (fun _ ↦ Q.level) loose (-(3 / 8)) := by
  have sub : Q.monitorBox ⊆ Q.points := by
    intro q hq
    refine HighData.mem_points_iff_box_safe.mpr ⟨hq, ?_⟩
    obtain ⟨h₀, _, h₁⟩ := monitor_bounds hq
    intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact (by norm_num : (0 : ℝ) ≤ 5 / 2).trans h₀
    · exact (by norm_num : (0 : ℝ) ≤ 17 / 8).trans h₁
  exact ⟨exact_bounds.ordered, fun _ _ q h ↦ exact_bounds.drift.2 ⟨q, sub h, rfl⟩,
    fun _ _ q h ↦ le_trans (show loose.k ≤ B.k by norm_num [loose, B])
      (exact_bounds.comparison.2 ⟨q, sub h, rfl⟩),
    fun _ _ q h ↦ exact_bounds.noise.2 ⟨q, sub h, rfl⟩,
    fun _ _ q h ↦ exact_bounds.remainder.2 ⟨q, sub h, rfl⟩,
    fun _ _ q h i ↦ (exact_bounds.lo i).2 ⟨q, sub h, rfl⟩,
    fun _ _ q h i ↦ (exact_bounds.hi i).2 ⟨q, sub h, rfl⟩⟩

def guarded := common.program box rfl Q.center zero_lt_one zero_lt_one

theorem loose_value (u : ℝ) :
    (loose.withRemainder (-(3 / 8))).row (fun _ ↦ u) = u + 3 / 4 := by
  simp [Envelope.withRemainder, loose, B, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

theorem strict_loss : (fun _ ↦ (-1 : ℝ)) ∈ event.point.hard ∧
    (fun _ ↦ (-1 : ℝ)) ∉ guarded.point.hard := by
  have h : command Q.dir (fun _ ↦ -1) = -1 := by simp [command, Q, P]
  refine ⟨⟨?_, ?_⟩, fun he ↦ ?_⟩
  · change command Q.dir (fun _ ↦ -1) ∈ box.inputs
    rw [h]
    norm_num [box]
  · change 0 ≤ (B.withRemainder (-(3 / 8))).row (fun _ ↦ -1)
    norm_num [row_value]
  · have hrow : 0 ≤ (loose.withRemainder (-(3 / 8))).row (fun _ ↦ -1) := he.2
    norm_num [loose_value] at hrow

theorem positive_row : 0 < (loose.withRemainder (-(3 / 8))).row u₀ := by
  unfold u₀
  norm_num [loose_value]

theorem conservative_optimum : guarded.point.IsOptimal (u₀, 0) := by
  refine ⟨⟨⟨feasible.1.1, positive_row.le⟩, feasible.2⟩, ?_⟩
  intro z hz
  apply optimum.2 z
  exact ⟨⟨hz.1.1, hz.1.2.trans (common.row_le_exact (u := z.1) hz.1.1 exact_bounds)⟩, hz.2⟩

theorem from_common : ∀ t ∈ I, 0 ≤ Q.b (x t) ∧ Q.Safe (jetAt 2 x y I t) ∧
    0 ≤ Q.terminal (jetAt 2 x y I t) (command Q.dir u₀)
      (iteratedDerivWithin 2 (stateError x y) I t) :=
  common.safe_of_feasible (F := F) (x := x) (y := y) (a := 0) (b := 1)
    (box := box) (hb := rfl) (target := Q.center) (hε := zero_lt_one) (hp := zero_lt_one)
    (z := (u₀, 0)) (by decide) conservative_optimum.1 (fun _ _ u _ ↦ uniform u (mem_univ _))
    (fun _ _ ↦ mem_univ _) rfl joint smooth (fun _ _ ↦ .inl positive_row)
    (fun _ _ _ hz ↦ hz.le) rfl initial_levels (interior ⟨le_rfl, zero_lt_one⟩) contact

end

end IntegralDemo.BiasedHigh
