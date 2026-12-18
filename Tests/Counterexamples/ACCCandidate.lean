module

import Examples.ACCResistance
import ILeanSafeAutonomyCBF.CBF.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 66: the speed cap (4.35) alone does not preserve ACC feasibility

The data are exact test parameters for Example 4.4. A constant legal force
keeps the speed at 8, below the limit 9, while the two initial levels remain
positive throughout [0,1]. Even a selector on the full candidate-safe set
can lose the original row. This tests the speed-only interpretation, with
no assumption of a global HOCBF certificate on the whole intersection.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open Examples.ACC (gap rel output)
open Examples.ACCResistance

namespace ACCCandidate

noncomputable section

def car : Model where
  mass := 1
  vp := 1
  l₀ := 1
  gravity := 10
  cd := 2 / 5
  ca := 2 / 5
  f₀ := 1 / 5
  f₁ := 1 / 50
  f₂ := 1 / 100
  mass_pos := one_pos
  lead_nonneg := zero_le_one
  distance_pos := one_pos
  gravity_pos := by norm_num
  cd_pos := by norm_num
  ca_pos := by norm_num
  coulomb_pos := by norm_num
  viscous_pos := by norm_num
  drag_pos := by norm_num

def path (t : ℝ) : ℝ × ℝ := (8, 16 - 7 * t)

def controller (_ : ℝ × ℝ × ℝ) : ℝ := 1

def B (x : ℝ × ℝ) := car.cap 1 1 x + 4

def hat (x : ℝ × ℝ) := 2 * rel car.vp x + gap car.l₀ x + 4

def aux (x : ℝ × ℝ) := (1 - x.1) + (1 / 2 : ℝ) * (x.2 - 1) + 2

def φ (x : ℝ × ℝ) := (1 / 2 : ℝ) * (1 - x.1) + 4

theorem normalized (x : ℝ × ℝ) : aux x = hat x / 2 := by
  dsimp [aux, hat, gap, rel, car]
  ring

theorem legal : (1 : ℝ) ∈ car.system.inputs := by
  change car.lower ≤ 1 ∧ 1 ≤ car.upper
  norm_num [Model.lower, Model.upper, car]

theorem candidate_row (x : ℝ × ℝ) (u : ℝ) :
    car.system.cbfValue φ id x u = (car.movingResistance x.1 - u) / 2 + φ x := by
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub 1).const_mul (1 / 2 : ℝ)
  rw [cbfValue, lieF, lieG]
  unfold φ
  erw [(hd.add_const 4).fderiv]
  simp [Model.system, car]
  ring

theorem aux_row (x : ℝ × ℝ) (u : ℝ) :
    car.system.cbfValue aux (fun s ↦ 2 * s) x u =
      car.movingResistance x.1 - u + hat x - 4 + φ x := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub 1
  rw [cbfValue, lieF, lieG]
  unfold aux
  erw [((hd.add ((hasFDerivAt_snd.sub_const 1).const_mul (1 / 2 : ℝ))).add_const 2).fderiv]
  simp [Model.system, car, φ, hat, rel, gap]
  ring

/-- The extension is used off the trajectory. On the physical positive-speed
domain this is exactly the row for the signed resistance in (4.2). -/
theorem selects (t : ℝ) (x : ℝ × ℝ) (hx : 0 ≤ φ x) :
    controller (t, x) ∈ car.system.safeInputs φ id x := by
  refine ⟨legal, ?_⟩
  rw [candidate_row, controller]
  unfold φ at hx ⊢
  dsimp [Model.movingResistance, car]
  nlinarith [sq_nonneg (x.1 - 9)]

theorem solution : IsSolution (car.system.closedLoop controller) path := by
  intro t _
  have h : car.system.closedLoop controller (t, path t) = (0, -7) := by
    rw [closedLoop, car.dynamics (x := path t) (by norm_num [path])]
    ext <;> norm_num [path, controller, Model.acceleration, Model.resistance, car, rel,
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 8)]
  rw [h]
  have hv := hasDerivAt_const t (8 : ℝ)
  have hz := ((hasDerivAt_id' t).const_mul 7).const_sub 16
  unfold path
  simpa only [mul_one] using (hv.prodMk hz).hasDerivWithinAt (s := Ici 0)

theorem levels (t : ℝ) :
    gap car.l₀ (path t) = 15 - 7 * t ∧ rel car.vp (path t) + gap car.l₀ (path t) = 8 - 7 * t ∧
    B (path t) = 6 - 7 * t ∧ hat (path t) = 5 - 7 * t ∧ φ (path t) = 1 / 2 := by
  norm_num [B, Model.cap, Model.resistance, hat, φ, car, path, rel, gap,
    Real.sign_of_pos (by norm_num : (0 : ℝ) < 8)]
  repeat' first | constructor | ring1

theorem held (t : ℝ) :
    0 < (path t).1 ∧ (path t).1 < 9 ∧ 0 < φ (path t) ∧
    controller (t, path t) ∈ car.system.safeInputs φ id (path t) := by
  have hp : 0 < φ (path t) := by rw [(levels t).2.2.2.2]; norm_num
  exact ⟨by norm_num [path], by norm_num [path], hp, selects _ _ hp.le⟩

theorem intersection (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    path t ∈ car.system.hocbfRegion (output car.l₀) (gains 1 1) 2 t := by
  rw [car.region_iff, one_mul, (levels t).2.1, (levels t).1]
  constructor <;> linarith [ht.2]

theorem certificate : car.system.IsCBFWith φ id := by
  refine ⟨?_, Or.inr ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩,
    fun x hx ↦ le_iSup_of_le (⟨1, legal⟩ : car.system.inputs)
      (EReal.coe_nonneg.mpr (selects 0 x hx).2), ?_⟩
  · unfold φ
    fun_prop
  · intro x _ hg
    have h := candidate_row x 1
    have k := candidate_row x 0
    rw [cbfValue, hg, zero_apply] at h k
    linarith

/-- The three values at the actual force. The original and auxiliary
rows cease to hold at different times. -/
theorem rows (t : ℝ) :
    car.system.hocbfValue (output car.l₀) (gains 1 1) 2 (t, path t) 1 = 1 - 7 * t ∧
    car.system.cbfValue aux (fun s ↦ 2 * s) (path t) 1 = 3 / 2 - 7 * t ∧
    car.system.cbfValue φ id (path t) 1 = 1 / 2 := by
  have hb : car.cap 1 1 (path t) + 4 = 6 - 7 * t := (levels t).2.2.1
  have hr : car.movingResistance (path t).1 = 1 := by
    norm_num [Model.movingResistance, path, car]
  rw [(car.values 1 1 t (held t).1 1).1, aux_row, candidate_row, hr, (levels t).2.2.2.1,
    (levels t).2.2.2.2, show car.mass = 1 by rfl]
  exact ⟨by linarith, by ring, by ring⟩

theorem feasible (t : ℝ) :
    (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (t, path t)).Nonempty ↔
      t ≤ 6 / 7 := by
  rw [car.feasible_iff 1 1 t (held t).1, show -car.cd * car.gravity = -4 by norm_num [car]]
  have hb : car.cap 1 1 (path t) + 4 = 6 - 7 * t := (levels t).2.2.1
  constructor <;> intro h <;> linarith

theorem start :
    path 0 = (8, 16) ∧ 0 < gap car.l₀ (path 0) ∧
    0 < rel car.vp (path 0) + gap car.l₀ (path 0) ∧
    B (path 0) = 6 ∧ hat (path 0) = 5 ∧ φ (path 0) = 1 / 2 ∧
    car.lower < 1 ∧ 1 < car.upper ∧
    0 < car.system.hocbfValue (output car.l₀) (gains 1 1) 2 (0, path 0) 1 ∧
    0 < car.system.cbfValue aux (fun s ↦ 2 * s) (path 0) 1 ∧
    0 < car.system.cbfValue φ id (path 0) 1 := by
  rw [(rows 0).1, (rows 0).2.1, (rows 0).2.2, (levels 0).2.1, (levels 0).1,
    (levels 0).2.2.1, (levels 0).2.2.2.1, (levels 0).2.2.2.2]
  norm_num [path, car, Model.lower, Model.upper]

/-- The resistance term makes the exact level strictly less restrictive. -/
theorem conservative :
    B (path (3 / 4)) = 3 / 4 ∧ hat (path (3 / 4)) = -1 / 4 ∧
    (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (3 / 4, path (3 / 4))).Nonempty := by
  rw [(levels (3 / 4)).2.2.1, (levels (3 / 4)).2.2.2.1, feasible]
  norm_num

theorem lost :
    gap car.l₀ (path 1) = 8 ∧ rel car.vp (path 1) + gap car.l₀ (path 1) = 1 ∧
    B (path 1) = -1 ∧ hat (path 1) = -2 ∧ φ (path 1) = 1 / 2 ∧
    ¬ (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (1, path 1)).Nonempty ∧
    ¬ (car.system.bookInputs (output car.l₀) (gains 1 1) 2 (1, path 1)).Nonempty := by
  rw [(levels 1).2.1, (levels 1).1, (levels 1).2.2.1, (levels 1).2.2.2.1,
    (levels 1).2.2.2.2, car.inputs_eq 1 1 1 (held 1).1, feasible]
  norm_num

/-- Failure occurs inside the full intersection, unlike counterexample 65.
With a compact force interval it contradicts the global supremum condition. -/
theorem no_global_certificate :
    ¬ car.system.IsHOCBFWith (output car.l₀) (gains 1 1) 2 0 ∧
    ¬ car.system.IsBookHOCBFWith (output car.l₀) (gains 1 1) 2 0 := by
  have hx := intersection 1 (right_mem_Icc.mpr zero_le_one)
  have hc : IsCompact car.system.inputs := isCompact_Icc
  constructor
  · intro h
    obtain ⟨u, hu, _⟩ := h.exists_isMaxOn hc zero_le_one hx
    exact lost.2.2.2.2.2.1 ⟨u, hu⟩
  · intro h
    obtain ⟨u, hu, _⟩ := h.exists_isMaxOn hc zero_le_one hx
    exact lost.2.2.2.2.2.2 ⟨u, hu⟩

/-- A globally admissible candidate selector satisfying all rows initially
and (4.35) forever loses the original feasible force set within one second. -/
theorem counterexample66 :
    car.system.HasRelativeDegreeOn (gap car.l₀) univ 2 ∧
    car.system.IsCBFWith φ id ∧
    LocallyLipschitz controller ∧ IsSolution (car.system.closedLoop controller) path ∧
    (∀ t x, 0 ≤ φ x → controller (t, x) ∈ car.system.safeInputs φ id x) ∧
    (∀ t ≥ 0, 0 < (path t).1 ∧ (path t).1 < 9 ∧ 0 < φ (path t) ∧
      controller (t, path t) ∈ car.system.safeInputs φ id (path t)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, path t ∈ car.system.hocbfRegion (output car.l₀) (gains 1 1) 2 t) ∧
    controller (0, path 0) ∈ car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (0, path 0) ∧
    controller (0, path 0) ∈ car.system.safeInputs aux (fun s ↦ 2 * s) (path 0) ∧
    B (path 1) = -1 ∧
    ¬ (car.system.hocbfInputs (output car.l₀) (gains 1 1) 2 (1, path 1)).Nonempty := by
  exact ⟨car.degree, certificate, (LipschitzWith.const 1).locallyLipschitz, solution, selects,
    fun t _ ↦ held t, intersection, ⟨legal, by rw [controller, (rows 0).1]; norm_num⟩,
    ⟨legal, by rw [controller, (rows 0).2.1]; norm_num⟩, lost.2.2.1, lost.2.2.2.2.2.1⟩

end

end ACCCandidate
