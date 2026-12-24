module

import ILeanSafeAutonomyCBF

/-! # Using the Section 6.2.3 interfaces from a separate Lake project

This normalized gap model has unit mass and gravity, zero resistance,
and two independent disturbances in [-1,1], constant on each unit hold.
The robust policy is chosen before both disturbances.
-/

open Set SafeAutonomyCBF.PACBF

namespace IntegralDemo.AdaptiveCruise

noncomputable section

/-- A nonconstant braking envelope. -/
def bounds : ForceBounds where
  mass := 1
  gravity := 1
  brake t := 1 + max t 0
  drive _ := 1
  mass_pos := zero_lt_one
  gravity_pos := zero_lt_one
  brake_pos t := add_pos_of_pos_of_nonneg zero_lt_one (le_max_right t 0)
  drive_pos _ := zero_lt_one
  brake_lip := ⟨_, (LipschitzWith.const 1).add (LipschitzWith.id.max_const 0)⟩
  drive_lip := ⟨_, LipschitzWith.const _⟩

theorem brake (t : ℝ) : (-1 : ℝ) ∈ (bounds.box.atTime t).inputs := by
  rw [bounds.mem_iff, mem_Icc, ForceBounds.lower, ForceBounds.upper]
  simp only [bounds, mul_one]
  constructor <;> linarith [le_max_right t (0 : ℝ)]

/-- A separate restart example. The residual of y' + y/2 is at least 1/2
through time 2. The scalar recovery theorem supplies the first crossing. -/
theorem recovery :
    ∃ s ∈ Icc (0 : ℝ) 2, s - 1 = 0 ∧ (∀ u ∈ Ico 0 s, u - 1 < 0) ∧
      ∀ u ∈ Ioc s (2 : ℝ), 0 < u - 1 := by
  have h : RecoveryOn (fun t ↦ t - 1) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 2 :=
    ⟨fun t _ ↦ ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt,
      continuousOn_const, continuousOn_const⟩
  have hr : ∀ t ∈ Icc (0 : ℝ) 2, 1 / 2 ≤ 1 + 1 / 2 * (t - 1) := by
    intro t ht
    linarith [ht.1]
  simpa using h.crossing (ε := 1 / 2) (by norm_num) (by norm_num)
    (fun _ _ ↦ by norm_num) hr (by norm_num)

abbrev State := ℝ × ℝ
abbrev Cmd := Choice (ℝ × ℝ) 2
abbrev Noise := Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1

def tube : Set State := {x | 0 ≤ x.1 ∧ 1 ≤ x.2}

def Q (k : ℕ) (x : State) : Program (ℝ × ℝ) 2 :=
  RobustGap.program 1 1 x.1 x.2 1 (bounds.lower k) (bounds.upper k)
    id (fun _ ↦ 0) (fun z ↦ z.1.1 ^ 2 + z.1.2 + (z.2.1 - 1) ^ 2)

def policy (_ : ℕ) (_ : State) : Cmd := ((-1, 0), 1, 0)

theorem criterion (k : ℕ) (x : State) :
    (Q k x).IsFeasible ↔ bounds.lower k ≤ bounds.upper k ∧
      (0 < x.1 ∨ 0 < RobustGap.level 1 x.1 x.2 1 ∨
        0 ≤ RobustGap.row 1 1 x.1 x.2 1 (bounds.lower k) (-1) 0) :=
  RobustGap.isFeasible_iff _ _ _ _ _ _ _ _ _ _ monotone_id

theorem margin {x : State} (hx : x ∈ tube) :
    0 ≤ RobustGap.row 1 1 x.1 x.2 1 (-1) 0 1 := by
  unfold RobustGap.row RobustGap.level
  linarith [hx.1, hx.2]

theorem against_all {x : State} (hx : x ∈ tube) :
    ∀ w ∈ Icc (-1 : ℝ) 1, ∀ e ∈ Icc (-1 : ℝ) 1,
      0 ≤ -(-1) - e + 0 * x.1 + 1 * (x.2 + w) + 1 * RobustGap.level 1 x.1 x.2 1 :=
  (RobustGap.row_iff zero_le_one zero_le_one zero_le_one _ _ _ _ _).mp (margin hx)

theorem choose (k : ℕ) (x : State) (hx : x ∈ tube) :
    (Q k x).Feasible (policy k x) := by
  rw [Q, RobustGap.feasible_iff]
  exact ⟨(bounds.mem_iff _ _).mp (brake k), by norm_num [policy], zero_le_one,
    margin hx, fun _ ↦ le_rfl⟩

/-- Exact motion for b' = s + w and s' = -u - e on a constant segment. -/
def path (x : State) (z : Cmd) (ω : Noise) (t : ℝ) : State :=
  (x.1 + (x.2 + ω.1.val) * t + (-z.1.1 - ω.2.val) * t ^ 2 / 2,
    x.2 + (-z.1.1 - ω.2.val) * t)

def flow (_ : ℕ) (x : State) (z : Cmd) (ω : Noise) (f : ℝ → State) : Prop :=
  f = path x z ω

def good (k : ℕ) (z : Cmd) (t : ℝ) (x : State) : Prop :=
  x ∈ tube ∧ z.1.1 ∈ (bounds.box.atTime (k + t)).inputs ∧
    0 ≤ RobustGap.row 1 1 x.1 x.2 1 z.1.1 z.1.2 z.2.1

theorem retained (k : ℕ) {x : State} (hx : x ∈ tube) (ω : Noise)
    {t : ℝ} (ht : 0 ≤ t) : path x (policy k x) ω t ∈ tube := by
  have hs : 0 ≤ x.2 + ω.1.val := by linarith [hx.2, ω.1.property.1]
  have ha : 0 ≤ -(policy k x).1.1 - ω.2.val := by
    change 0 ≤ -(-1) - ω.2.val
    linarith [ω.2.property.2]
  exact ⟨add_nonneg (add_nonneg hx.1 (mul_nonneg hs ht))
    (div_nonneg (mul_nonneg ha (sq_nonneg _)) zero_le_two),
    hx.2.trans (le_add_of_nonneg_right (mul_nonneg ha ht))⟩

theorem run (N : ℕ) : Program.RobustRun Q policy flow good 1 N 0 (0, 1) := by
  apply Program.robustRun_of_tube Q policy flow good 1 (fun _ ↦ tube) choose
  · exact fun _ _ _ _ ↦ ⟨_, rfl⟩
  · rintro k x hx ω f rfl
    exact ⟨by simp [path], fun t ht ↦
      ⟨retained k hx ω ht.1, brake _, margin (retained k hx ω ht.1)⟩,
      retained k hx ω zero_le_one⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Extract the paths for an arbitrary word of sampled disturbances. -/
theorem replay (N : ℕ) (ω : ℕ → Noise) :
    ∃ (x : ℕ → State) (f : ℕ → ℝ → State), x 0 = (0, 1) ∧
      (∀ i < N, f i 0 = x i ∧ f i 1 = x (i + 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (f i t).1) ∧ (Q N (x N)).IsFeasible := by
  obtain ⟨x, f, hx, hh, hN⟩ := Program.RobustRun.paths Q policy flow good 1
    (N := N) (k := 0) (y := (0, 1)) (run N) ω
  refine ⟨x, f, hx, ?_, by simpa using hN⟩
  intro i hi
  obtain ⟨_, _, h₀, h₁, hs⟩ := hh i hi
  exact ⟨h₀, h₁, fun t ht ↦ (hs t ht).1.1⟩

/-- Verify the differential equations for the exact segment used by flow. -/
theorem segment (x : State) (z : Cmd) (ω : Noise) (t : ℝ) :
    HasDerivAt (fun τ ↦ (path x z ω τ).1) ((path x z ω t).2 + ω.1.val) t ∧
    HasDerivAt (fun τ ↦ (path x z ω τ).2) (-z.1.1 - ω.2.val) t := by
  let a := -z.1.1 - ω.2.val
  have ht := hasDerivAt_id' t
  have hs := (ht.const_mul a).const_add x.2
  have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (1 * t + t * 1) t := by
    simp only [pow_two]
    exact ht.mul ht
  have hb := ((ht.const_mul (x.2 + ω.1.val)).const_add x.1).add
    ((hsq.const_mul a).div_const 2)
  constructor
  · convert! hb using 1
    simp only [path, a]
    ring
  · rw [mul_one] at hs
    exact hs

end

end IntegralDemo.AdaptiveCruise
