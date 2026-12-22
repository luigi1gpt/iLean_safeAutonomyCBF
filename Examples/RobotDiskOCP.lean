module

public import Examples.RobotDisks
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Section 5.2.6. Two feasible starts for the original robot problem

Both witnesses stay on the horizontal line through the goal. The second one
brakes at the acceleration limit, releases the brake continuously over one
second and then stays at rest. Terminal distance enters the objective.
-/

open Set SafeAutonomyCBF

namespace Examples.RobotDisks

@[expose] public noncomputable section

private theorem axis_solution {p v : ℝ → ℝ} {u : ℝ → Input}
    (hp : ∀ t, HasDerivAt p (v t) t) (hv : ∀ t, HasDerivAt v (u t 1) t)
    (hω : ∀ t, u t 0 = 0) :
    IsSolutionOn (S.closedLoop fun q ↦ u q.1) (fun t ↦ axis (p t) (v t)) (Icc 0 6) := by
  intro t _
  rw [ControlAffineSystem.closedLoop, dynamics]
  have hd := (hp t).prodMk ((hasDerivAt_const t (28 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hv t)))
  simpa only [axis, flow, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, hω] using
    hd.hasDerivWithinAt (s := Icc 0 6)

/-- Coasting from the first start keeps both disks clear over all six seconds. -/
theorem good_feasible : FeasibleStart good := by
  refine ⟨straight, fun _ ↦ 0, by norm_num [straight, good], ?_, ?_⟩
  · apply axis_solution (p := fun t ↦ 1 + 1.5 * t) (v := fun _ ↦ 1.5) (u := fun _ ↦ 0)
    · intro t
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul 1.5).const_add 1
    · exact fun t ↦ hasDerivAt_const t _
    · exact fun _ ↦ rfl
  · intro t ht
    refine ⟨(inputs _).mpr (by norm_num), safe_axis _ _ ?_ (by norm_num)⟩
    linarith only [ht.2]

/-- Remaining time up to a switch, truncated at zero. -/
def remaining (c t : ℝ) : ℝ := max (c - t) 0

private theorem before {c t : ℝ} (h : t ≤ c) : remaining c t = c - t :=
  max_eq_left (sub_nonneg.mpr h)

private theorem after_switch {c t : ℝ} (h : c ≤ t) : remaining c t = 0 :=
  max_eq_right (sub_nonpos.mpr h)

/-- At the switch both one-sided derivatives of each power used below vanish. -/
private theorem remaining_pow (c t : ℝ) (k : ℕ) (hk : k ≠ 0) :
    HasDerivAt (fun s ↦ remaining c s ^ (k + 1)) (-((k + 1 : ℕ) : ℝ) * remaining c t ^ k) t := by
  have hl : HasDerivAt (fun s ↦ (c - s) ^ (k + 1)) (-((k + 1 : ℕ) : ℝ) * (c - t) ^ k) t := by
    convert! ((hasDerivAt_id' t).const_sub c).fun_pow (k + 1) using 1
    simp only [Nat.add_sub_cancel]
    ring
  have hr := hasDerivAt_const t (0 : ℝ)
  rcases lt_trichotomy t c with h | rfl | h
  · rw [before h.le]
    exact hl.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun s hs ↦ by
      simp only [before (le_of_lt hs)])
  · simp only [after_switch (le_refl t), zero_pow hk, mul_zero]
    simp only [sub_self, zero_pow hk, mul_zero] at hl
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
    exact (hl.hasDerivWithinAt.congr_of_mem (fun _ hs ↦ by rw [before hs]) self_mem_Iic).union
      (hr.hasDerivWithinAt.congr_of_mem (fun _ hs ↦ by rw [after_switch hs, zero_pow (by omega)])
        self_mem_Ici)
  · rw [after_switch h.le, zero_pow hk, mul_zero]
    exact hr.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun s hs ↦ by
      simp only [after_switch (le_of_lt hs), zero_pow (Nat.succ_ne_zero k)])

def brakeAccel (t : ℝ) : ℝ := (remaining 2.5 t - remaining 3.5 t) / 2

def brakeSpeed (t : ℝ) : ℝ := (remaining 3.5 t ^ 2 - remaining 2.5 t ^ 2) / 4

def brakeX (t : ℝ) : ℝ :=
  12.5 + 109 / 48 - (remaining 3.5 t ^ 3 - remaining 2.5 t ^ 3) / 12

def brakeInput (t : ℝ) : Input := WithLp.toLp 2 ![0, brakeAccel t]

def braking (t : ℝ) : State := axis (brakeX t) (brakeSpeed t)

theorem braking_continuous : Continuous braking := by
  unfold braking axis brakeX brakeSpeed remaining
  fun_prop

theorem brakeInput_continuous : Continuous brakeInput := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (f := fun t ↦ ![(0 : ℝ), brakeAccel t])
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · change Continuous brakeAccel
    unfold brakeAccel remaining
    fun_prop

private theorem brakeSpeed_deriv (t : ℝ) : HasDerivAt brakeSpeed (brakeAccel t) t := by
  have h (c : ℝ) := remaining_pow c t 1 (by decide)
  convert! ((h 3.5).sub (h 2.5)).div_const 4 using 1
  norm_num [brakeAccel]
  ring

private theorem brakeX_deriv (t : ℝ) : HasDerivAt brakeX (brakeSpeed t) t := by
  have h (c : ℝ) := remaining_pow c t 2 (by decide)
  convert! (((h 3.5).sub (h 2.5)).div_const 12).const_sub (12.5 + 109 / 48) using 1
  norm_num [brakeSpeed]
  ring

theorem braking_solution :
    IsSolutionOn (S.closedLoop fun q ↦ brakeInput q.1) braking (Icc 0 6) :=
  axis_solution (u := brakeInput) brakeX_deriv brakeSpeed_deriv (fun _ ↦ rfl)

theorem braking_full {t : ℝ} (ht : t ≤ 2.5) :
    brakeAccel t = -0.5 ∧ brakeSpeed t = 1.5 - t / 2 := by
  have hu : t ≤ 3.5 := by linarith
  rw [brakeAccel, brakeSpeed, before ht, before hu]
  constructor <;> ring

theorem braking_release {t : ℝ} (ht : t ∈ Icc (2.5 : ℝ) 3.5) :
    brakeAccel t = (t - 3.5) / 2 ∧ brakeSpeed t = (3.5 - t) ^ 2 / 4 := by
  rw [brakeAccel, brakeSpeed, after_switch ht.1, before ht.2]
  constructor <;> ring

theorem braking_stopped {t : ℝ} (ht : 3.5 ≤ t) :
    brakeAccel t = 0 ∧ brakeSpeed t = 0 ∧ brakeX t = 12.5 + 109 / 48 := by
  have hl : 2.5 ≤ t := by linarith
  simp [brakeAccel, brakeSpeed, brakeX, after_switch ht, after_switch hl]

private theorem brake_bounds {t : ℝ} (ht : 0 ≤ t) :
    brakeAccel t ∈ Icc (-0.5) 0.5 ∧ brakeSpeed t ∈ Icc 0 2 := by
  rcases le_total t 2.5 with hl | hl
  · rw [(braking_full hl).1, (braking_full hl).2]
    exact ⟨by norm_num, by constructor <;> linarith⟩
  rcases le_total t 3.5 with hu | hu
  · obtain ⟨ha, hv⟩ := braking_release ⟨hl, hu⟩
    rw [ha, hv]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu) (show 3.5 - t ≤ 1 by linarith) 2
    exact ⟨by constructor <;> linarith, by constructor <;> linarith [sq_nonneg (3.5 - t)]⟩
  · norm_num [(braking_stopped hu).1, (braking_stopped hu).2.1]

theorem brakeX_bound (t : ℝ) : brakeX t ≤ 12.5 + 109 / 48 := by
  have h : remaining 2.5 t ≤ remaining 3.5 t :=
    max_le_max_right 0 (by linarith)
  exact sub_le_self _ (div_nonneg (sub_nonneg.mpr
    (pow_le_pow_left₀ (le_max_right _ _) h 3)) (by norm_num))

/-- The signed clearance bound holds simultaneously for both disks. -/
theorem braking_clearance (j : Bool) (t : ℝ) : 11 / 48 ≤ b j (braking t) := by
  have hc : 22 ≤ (center j).1 := by cases j <;> norm_num [center]
  have h : 11 / 48 + 7 ≤ (center j).1 - brakeX t := by linarith [brakeX_bound t]
  simp only [b, Unicycle.margin, Unicycle.radius, Unicycle.X, Unicycle.Y, geo, braking, axis,
    le_sub_iff_add_le, ← sq]
  apply Real.le_sqrt_of_sq_le
  apply (pow_le_pow_left₀ (by norm_num) h 2).trans
  rw [sub_sq_comm]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The bound is attained at the first disk from the stopping time onwards. -/
theorem braking_closest {t : ℝ} (ht : 3.5 ≤ t) : b false (braking t) = 11 / 48 := by
  norm_num [b, Unicycle.margin, Unicycle.radius, Unicycle.X, Unicycle.Y, geo, braking, axis,
    center, (braking_stopped ht).2.2, sub_eq_iff_eq_add, Real.sqrt_eq_iff_eq_sq]
  rw [show Real.sqrt 120409 = 347 by norm_num [Real.sqrt_eq_iff_eq_sq],
    show Real.sqrt 2304 = 48 by norm_num [Real.sqrt_eq_iff_eq_sq]]

theorem braking_admissible (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 6) :
    brakeInput t ∈ S.inputs ∧ Safe (braking t) := by
  obtain ⟨ha, hv⟩ := brake_bounds ht.1
  refine ⟨(inputs _).mpr ⟨?_, ha⟩, fun j ↦ le_trans (by norm_num) (braking_clearance j t), hv⟩
  change (-0.2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0.2
  norm_num

/-- The second start is feasible for both disk constraints and the speed and input boxes. -/
theorem bad_feasible : FeasibleStart bad := by
  refine ⟨braking, brakeInput, ?_, braking_solution, braking_admissible⟩
  norm_num [braking, brakeX, brakeSpeed, remaining, bad, max_def]

/-- Exact displacement and residual horizontal distance to the goal at (45, 28). -/
theorem braking_terminal :
    (braking 6).1 - bad.1 = 109 / 48 ∧ (109 : ℝ) / 48 < 2.5 ∧
    (braking 6).2.1 = 28 ∧ 45 - (braking 6).1 = 1451 / 48 ∧ 0 < 45 - (braking 6).1 := by
  norm_num [bad, braking, axis, (braking_stopped (t := 6) (by norm_num)).2.2]

end
end Examples.RobotDisks
