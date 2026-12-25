module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
public import ILeanSafeAutonomyCBF.Synthesis.RelaxationQP

set_option linter.style.header false

/-! # Section 6.3.2: comparing physical commands

Keep the physical input fixed while existentially eliminating the internal
decisions of each program. A bound on the last multiplier is an additional
hard constraint. Normalization in (6.22) does not impose such a bound.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.AdaptiveComparison

variable {U V : Type*} {n : ℕ}

/-- The admissible last multipliers are further restricted to G.
Take G = univ for (6.22). The program still enforces nonnegativity. -/
def penaltyCommands (P : PACBF.Program (U × V) n) (G : Set ℝ) : Set U :=
  {u | ∃ ν p δ, p ∈ G ∧ P.Feasible ((u, ν), p, δ)}

/-- Physical projection of the frozen problem in (6.33). -/
def relaxationCommands (R : PointProblem (U × ℝ)) : Set U :=
  {u | ∃ ν δ, R.Feasible ((u, ν), δ)}

variable (P : PACBF.Program (U × V) n) (u : U)

/-- Version of Program.isFeasible_iff for a prescribed physical command.
The same auxiliary vector must pass all rows. -/
theorem free_iff :
    u ∈ penaltyCommands P univ ↔
      ∃ ν, (u, ν) ∈ P.domain ∧ (0 ≤ P.offset (u, ν) ∨ 0 < P.slope) := by
  let Q := { P with domain := {w ∈ P.domain | w.1 = u} }
  have h : u ∈ penaltyCommands P univ ↔ Q.IsFeasible := by
    constructor
    · rintro ⟨ν, p, δ, _, hdom, h⟩
      exact ⟨((u, ν), p, δ), ⟨hdom, rfl⟩, h⟩
    · rintro ⟨⟨⟨v, ν⟩, p, δ⟩, ⟨hdom, he⟩, h⟩
      change v = u at he
      subst v
      exact ⟨ν, p, δ, mem_univ _, hdom, h⟩
  rw [h, Q.isFeasible_iff]
  constructor
  · rintro ⟨⟨v, ν⟩, ⟨hdom, he⟩, hv⟩
    change v = u at he
    subst v
    exact ⟨ν, hdom, hv⟩
  · rintro ⟨ν, hdom, hv⟩
    exact ⟨(u, ν), ⟨hdom, rfl⟩, hv⟩

/-- Exact elimination for an additional upper bound. Even for negative
slope the endpoint test is exact, since p = 0 is then best. -/
theorem capped_iff {M : ℝ} (hM : 0 ≤ M) :
    u ∈ penaltyCommands P (Iic M) ↔
      ∃ ν, (u, ν) ∈ P.domain ∧ 0 ≤ P.offset (u, ν) + M * max P.slope 0 := by
  constructor
  · rintro ⟨ν, p, δ, hp, hd, hp₀, hr, _⟩
    exact ⟨ν, hd, hr.trans (add_le_add_right
      ((mul_le_mul_of_nonneg_left (le_max_left P.slope 0) hp₀).trans
        (mul_le_mul_of_nonneg_right hp (le_max_right P.slope 0))) _)⟩
  · rintro ⟨ν, hd, hr⟩
    rcases le_total 0 P.slope with hs | hs
    · rw [max_eq_left hs] at hr
      exact ⟨ν, M, P.soft (u, ν), le_rfl, hd, hM, hr, fun _ ↦ le_rfl⟩
    · rw [max_eq_right hs, mul_zero, add_zero] at hr
      exact ⟨ν, 0, P.soft (u, ν), hM, hd, le_rfl, by simpa, fun _ ↦ le_rfl⟩

section Common

variable {E Z W ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {D : PACBF.Data E Z} {F : RACBF.Data E W}
  (B : PACBF.Design E Z U ι D) (C : RACBF.Design E W U ι F)
  (t : ℝ) (x : E) (z : Z) (w : W)

/-- With a joint witness for the domain, a positive terminal slope removes
the main restriction. This does not select an optimizer. -/
theorem full_box (hs : 0 < (B.point t (x, z)).slope)
    (ha : (B.point t (x, z)).domain.Nonempty) :
    penaltyCommands (B.point t (x, z)) univ =
      B.plant.inputs ∩ (B.bounds.atTime t).inputs := by
  obtain ⟨⟨_, ν⟩, ⟨_, hv⟩, _⟩ := ha
  ext v
  rw [free_iff]
  constructor
  · rintro ⟨μ, ⟨⟨hu, _⟩, hb⟩, _⟩
    exact ⟨hu, hb⟩
  · exact fun h ↦ ⟨ν, ⟨⟨h.1, hv⟩, h.2⟩, Or.inr hs⟩

/-- Compare both designs at one physical state. The acceptable commands
coincide precisely when the combined RACBF row covers the entire box. -/
theorem comparison (hS : B.plant = C.plant) (hb : B.bounds = C.bounds)
    (hs : 0 < (B.point t (x, z)).slope) (ha : (B.point t (x, z)).domain.Nonempty)
    {a : ℝ} (h : RACBF.IsRACBFWith C.plant C.aux F a) (ht : a ≤ t)
    (hf : C.aux.inputs = univ) :
    let A := penaltyCommands (B.point t (x, z)) univ
    let R := relaxationCommands (C.point t (x, w))
    R ⊆ A ∧ (R ⊂ A ↔ ∃ v ∈ A, RACBF.combined C.plant C.aux F t (x, w) v < 0) ∧
      (R = A ↔ ∀ v ∈ A, 0 ≤ RACBF.combined C.plant C.aux F t (x, w) v) := by
  dsimp only
  rw [full_box B t x z hs ha, hS, hb]
  have mem (v : U) := C.command_iff t (x, w) h ht hf v
  have sub : relaxationCommands (C.point t (x, w)) ⊆
      C.plant.inputs ∩ (C.bounds.atTime t).inputs := fun v hv ↦ ((mem v).mp hv).1
  refine ⟨sub, ⟨fun hlt ↦ ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra! hge
    exact hlt.2 (fun v hv ↦ (mem v).mpr ⟨hv, hge v hv⟩)
  · rintro ⟨v, hv, hneg⟩
    exact ⟨sub, fun hsub ↦ hneg.not_ge ((mem v).mp (hsub hv)).2⟩
  · intro he v hv
    exact ((mem v).mp (show v ∈ relaxationCommands _ from he.symm ▸ hv)).2
  · exact fun hge ↦ Set.Subset.antisymm sub (fun v hv ↦ (mem v).mpr ⟨hv, hge v hv⟩)

end Common

/-- Physical box cut by a lower threshold, including incompatible bounds. -/
def cut (l h a : ℝ) := Icc (max l a) h

/-- Larger thresholds shrink a nonempty interval. Empty left intervals
must be handled separately when comparing the two input projections. -/
theorem cut_subset_iff {l h a b : ℝ} :
    cut l h a ⊆ cut l h b ↔ h < max l a ∨ max l b ≤ max l a := by
  constructor
  · intro sub
    exact or_iff_not_imp_left.mpr fun ha ↦ (sub (left_mem_Icc.mpr (le_of_not_gt ha))).1
  · rintro (ha | hab) v hv
    · exact False.elim (ha.not_ge (hv.1.trans hv.2))
    · exact ⟨hab.trans hv.1, hv.2⟩

theorem cut_strict_iff {l h a b : ℝ} :
    cut l h a ⊂ cut l h b ↔ max l b ≤ h ∧ max l b < max l a := by
  change (cut l h a ⊆ cut l h b ∧ ¬ cut l h b ⊆ cut l h a) ↔ _
  rw [cut_subset_iff, cut_subset_iff, not_or, not_lt, not_le]
  exact ⟨And.right, fun h ↦ ⟨Or.inr h.2.le, h⟩⟩

theorem cut_eq_iff {l h a b : ℝ} :
    cut l h a = cut l h b ↔ max l a = max l b ∨ (h < max l a ∧ h < max l b) := by
  rw [Set.Subset.antisymm_iff, cut_subset_iff, cut_subset_iff]
  constructor
  · rintro ⟨ha | hab, hb | hba⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact Or.inr ⟨ha, ha.trans_le hba⟩
    · exact Or.inr ⟨hb.trans_le hab, hb⟩
    · exact Or.inl (le_antisymm hba hab)
  · rintro (he | ⟨ha, hb⟩)
    · exact ⟨Or.inr he.ge, Or.inr he.le⟩
    · exact ⟨Or.inl ha, Or.inl hb⟩

end SafeAutonomyCBF.AdaptiveComparison
