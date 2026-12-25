module

import all Tests.Counterexamples.PACBFContact
import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Synthesis.AdaptiveComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 127: the ordering depends on the multiplier budget

Both programs use the same unrestricted integrator, identity gains and
current physical box. A finite cap on p is an extra hypothesis, not a
feature of (6.22). With no cap the example supports the book's comparison.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.AdaptiveComparison
open Counterexamples.PACBFContact (D A Z)
open Tests.RACBFSelection (data degree scalar_certificate scalar_projection)

namespace Counterexamples.AdaptiveComparison

noncomputable section

abbrev plant := Tests.RACBFSelection.A

def box : PACBF.TimedBox ℝ Unit where
  coord _ := ContinuousLinearMap.id ℝ ℝ
  lower _ _ := -4
  upper _ _ := 0
  lower_lip _ := ⟨_, LipschitzWith.const _⟩
  upper_lip _ := ⟨_, LipschitzWith.const _⟩

def P : PACBF.Design ℝ Z ℝ Unit D where
  order := Nat.one_pos
  plant := plant
  aux := A
  bounds := box
  error := 0
  rate := 0
  rate_pos i := Fin.elim0 i
  objective := ⟨fun s ↦ s ^ 2, 1, 1 / 2, 0, 0, 1 / 2, 16, 0, 0, 1⟩

def R : RACBF.Design ℝ ℝ ℝ Unit (data 1) where
  plant := plant
  aux := plant
  bounds := box
  error r := r - 1
  rate := 1
  rate_pos := zero_lt_one
  C s := s ^ 2
  weight := 1
  weight_pos := zero_lt_one

theorem physical_box (t u : ℝ) :
    u ∈ (box.atTime t).inputs ↔ u ∈ Icc (-4 : ℝ) 0 := ⟨fun h ↦ h (), fun h _ ↦ h⟩

theorem row (y : ℝ × Z) (p : ℝ) (w : ℝ × Z) :
    PACBF.value plant A D y p w = w.1 + p * y.1 := by
  change (PACBF.joint plant A).lieF Prod.fst y +
    (PACBF.joint plant A).lieG Prod.fst y w + p * y.1 = _
  rw [ControlAffineSystem.lieF, ControlAffineSystem.lieG,
    (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).fderiv]
  change 0 + 0 + w.1 + p * y.1 = _
  simp

theorem domain (t x : ℝ) (w : ℝ × Z) :
    w ∈ (P.point t (x, 0)).domain ↔ w.1 ∈ Icc (-4 : ℝ) 0 := by
  refine ⟨fun hw ↦ (physical_box t _).mp hw.2, fun h ↦
    ⟨⟨mem_univ _, mem_univ _, ?_⟩, (physical_box t _).mpr h⟩⟩
  intro j hj
  change j + 1 < 1 at hj
  omega

theorem certificates :
    PACBF.IsPACBFWith plant A D (PACBF.value plant A D) 0 ∧
    RACBF.IsRACBFWith plant plant (data 1) 0 ∧
    ((2 : ℝ), (0 : Z)) ∈ PACBF.safe plant A D 0 ∧
    ((2 : ℝ), (1 : ℝ)) ∈ RACBF.safe plant plant (data 1) 0 := by
  refine ⟨⟨degree, ?_, ?_, ?_, ?_⟩, scalar_certificate zero_lt_one, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · exact fun _ _ ↦ Examples.SingleIntegrator.id_classKOn _
  · intro j hj
    change j + 1 < 1 at hj
    omega
  · intro t _ y hy p hp
    apply PACBF.sup_nonneg_of_mem (D := D) (w := (0, 0))
    refine ⟨⟨mem_univ _, mem_univ _, ?_⟩, ?_⟩
    · intro j hj
      change j + 1 < 1 at hj
      omega
    · rw [row, zero_add]
      exact mul_nonneg hp (hy 0 Nat.one_pos)
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact (by norm_num : (0 : ℝ) ≤ 2)
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact (by norm_num : (0 : ℝ) ≤ 2 - 1)
  · intro i hi
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    exact zero_le_one

abbrev Pen (G : Set ℝ) := penaltyCommands (P.point 0 (2, 0)) G
abbrev Rel := relaxationCommands (R.point 0 (2, 1))

theorem unbounded : Pen univ = Icc (-4) 0 := by
  have hd : (P.point 0 (2, 0)).domain.Nonempty :=
    ⟨(0, 0), (domain _ _ _).mpr (by change (0 : ℝ) ∈ Icc (-4) 0; constructor <;> norm_num)⟩
  rw [Pen, full_box P 0 2 0 (by exact (by norm_num : (0 : ℝ) < 2)) hd]
  ext u
  exact ⟨fun h ↦ (physical_box 0 _).mp h.2, fun h ↦ ⟨mem_univ _, (physical_box 0 _).mpr h⟩⟩

theorem capped {M : ℝ} (hm : 0 ≤ M) :
    Pen (Iic M) = cut (-4) 0 (-(2 * M)) := by
  ext u
  rw [Pen, capped_iff _ _ hm]
  have hoff (ν : Fin (D.m - 1) → ℝ) : (P.point 0 (2, 0)).offset (u, ν) = u := by
    change PACBF.value plant A D (2, 0) 0 (u, ν) = u
    rw [row, zero_mul, add_zero]
  have hs : (P.point 0 (2, 0)).slope = 2 := rfl
  rw [hs, max_eq_left (by norm_num : (0 : ℝ) ≤ 2), cut, mem_Icc, max_le_iff]
  constructor
  · rintro ⟨ν, hν, ht⟩
    obtain ⟨hl, hu⟩ : u ∈ Icc (-4 : ℝ) 0 := (domain _ _ _).mp hν
    rw [hoff] at ht
    exact ⟨⟨hl, by linarith⟩, hu⟩
  · rintro ⟨⟨hl, ht⟩, hu⟩
    exact ⟨0, (domain _ _ _).mpr ⟨hl, hu⟩, by rw [hoff]; linarith⟩

theorem relaxation : Rel = Icc (-2) 0 := by
  ext u
  have row' := scalar_projection zero_lt_one 2 1 u
  constructor
  · rintro ⟨ν, δ, ⟨h, hb⟩, _⟩
    have hu := row'.mp ⟨ν, h⟩
    exact ⟨by linarith, ((physical_box 0 u).mp hb).2⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨ν, hv⟩ := row'.mpr (by linarith)
    exact ⟨ν, (R.point 0 (2, 1)).residual (u, ν),
      ⟨hv, (physical_box 0 u).mpr ⟨by linarith, hu⟩⟩, le_rfl⟩

/-- The full trichotomy includes the saturation of the physical box. -/
theorem ordering {M : ℝ} (hm : 0 ≤ M) :
    (Pen (Iic M) ⊂ Rel ↔ M < 1) ∧
    (Pen (Iic M) = Rel ↔ M = 1) ∧
    (Rel ⊂ Pen (Iic M) ↔ 1 < M) := by
  have hR : Rel = cut (-4) 0 (-2) := by rw [relaxation, cut]; norm_num
  rw [capped hm, hR, cut_strict_iff, cut_eq_iff, cut_strict_iff]
  rw [max_eq_right (by norm_num : (-4 : ℝ) ≤ -2)]
  rcases le_total (-4 : ℝ) (-(2 * M)) with h | h
  · rw [max_eq_right h]
    grind
  · rw [max_eq_left h]
    grind

theorem counterexample127 :
    Rel ⊂ Pen univ ∧ Pen (Iic (1 / 2)) ⊂ Rel ∧
    Pen (Iic 1) = Rel ∧ Rel ⊂ Pen (Iic 2) ∧
    (-3 : ℝ) ∈ Pen univ \ Rel ∧ (-2 : ℝ) ∈ Rel \ Pen (Iic (1 / 2)) := by
  refine ⟨?_, (ordering (by norm_num : (0 : ℝ) ≤ 1 / 2)).1.mpr (by norm_num),
    (ordering zero_le_one).2.1.mpr rfl,
    (ordering (by norm_num : (0 : ℝ) ≤ 2)).2.2.mpr (by norm_num), ?_, ?_⟩
  · rw [relaxation, unbounded]
    exact ⟨Icc_subset_Icc_left (by norm_num), fun h ↦ by
      have := (h (show (-3 : ℝ) ∈ Icc (-4) 0 from by constructor <;> norm_num)).1
      norm_num at this⟩
  · rw [unbounded, relaxation]; norm_num
  · rw [relaxation, capped (by norm_num), cut]; norm_num

/-- Direct use of the abstract theorem on the two physical designs. -/
example : Rel ⊂ Pen univ := by
  have hd : (P.point 0 (2, 0)).domain.Nonempty :=
    ⟨(0, 0), (domain _ _ _).mpr (by change (0 : ℝ) ∈ Icc (-4) 0; constructor <;> norm_num)⟩
  have h := comparison P R 0 2 0 1 rfl rfl (by exact (by norm_num : (0 : ℝ) < 2))
    hd certificates.2.1 le_rfl rfl
  apply h.2.1.mpr
  refine ⟨-3, counterexample127.2.2.2.2.1.1, lt_of_not_ge fun hge ↦ ?_⟩
  apply counterexample127.2.2.2.2.1.2
  exact (R.command_iff 0 (2, 1) certificates.2.1 le_rfl rfl (-3)).mpr
    ⟨⟨mem_univ _, (physical_box 0 _).mpr (by constructor <;> norm_num)⟩, hge⟩

/-- The separating input -3 actually keeps x ≥ 1 throughout a nonzero
interval. A single constant p = 3 suffices for the complete PACBF row. -/
theorem hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    HasDerivAt (fun s : ℝ ↦ 2 - 3 * s) (-3) t ∧ 1 ≤ 2 - 3 * t ∧
    (P.point t (2 - 3 * t, 0)).Feasible ((-3, 0), 3, 0) ∧ (-3 : ℝ) ∉ Rel := by
  refine ⟨?_, by linarith [ht.2], ⟨(domain _ _ _).mpr ?_, ?_, ?_, ?_⟩,
    counterexample127.2.2.2.2.1.2⟩
  · simpa using (((hasDerivAt_id' t).const_mul (3 : ℝ)).const_sub 2)
  · change (-3 : ℝ) ∈ Icc (-4) 0
    constructor <;> norm_num
  · exact (by norm_num : (0 : ℝ) ≤ 3)
  · change 0 ≤ PACBF.value plant A D (2 - 3 * t, 0) 0 (-3, 0) + 3 * (2 - 3 * t)
    rw [row]
    dsimp
    linarith [ht.2]
  · exact fun i ↦ Fin.elim0 i

end

end Counterexamples.AdaptiveComparison
