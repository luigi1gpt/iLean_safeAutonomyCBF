module

import all Tests.Counterexamples.CandidateEscapeModel
import all Tests.Counterexamples.CandidateEscapeBound
import all Tests.Counterexamples.CandidateEscapeAux
import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Counterexample 70: pointwise common selectors without a full solution

The same initial condition admits a safe physical trajectory satisfying both
supplementary rows for all times. A constant controller selects all three rows
even on the larger auxiliary safe set. Still, on [0,1/2] no admissible input
can realize the original row. Shorter horizons give a positive control case.
-/

open Set Filter Topology SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

namespace Counterexamples.CandidateEscape

noncomputable section

def problem (T : ℝ) (hT : 0 < T) : OCP State ℝ Unit where
  sys := S
  box := InputBox.scalar (-1) 1
  inputs_eq := by ext u; exact InputBox.mem_scalar.symm
  T := T
  T_pos := hT
  initial := (1, 1)
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := b
  smooth := certificate.smooth

def data (T : ℝ) (hT : 0 < T) : (problem T hT).CBFData where
  α := id
  classK := Or.inr gain
  ε := 1
  ε_pos := one_pos
  form :=
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    fst.smulRight fst + snd.smulRight snd
  pos := by
    intro e he
    change 0 < e.1 * e.1 + e.2 * e.2
    by_cases h : e.1 = 0
    · have h' : e.2 ≠ 0 := fun h₂ ↦ he (Prod.ext h h₂)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h')
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

abbrev P := problem (1 / 2) (by norm_num)
abbrev D : P.CBFData := data (1 / 2) (by norm_num)
abbrev B := S.feasibilityBarrier b id (-1)
abbrev R := S.cbfRow ψ id

def joint (z : State) : Set ℝ :=
  S.safeInputs b id z ∩ S.safeInputs B αf z ∩ S.safeInputs ψ id z

/-- The original physical problem has a safe solution, even on the whole ray. -/
theorem physical : P.Feasible path drive := by
  refine ⟨⟨start, IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self,
    fun t ht ↦ (control t ht.1).1.1⟩, fun t ht ↦ ?_⟩
  exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 8) (level t ht.1)

theorem initial : drive 0 ∈ joint P.initial := by
  change drive 0 ∈ joint (1, 1)
  rw [← start]
  have h := control 0 le_rfl
  refine ⟨⟨⟨h.1.1, ?_⟩, h.1⟩, h.2⟩
  rw [row, start, (early 0 (by norm_num)).1]
  exact sub_nonneg.mpr le_rfl

theorem physical_row (t : ℝ) (ht : t ∈ Icc 0 P.T) :
    S.cbfValue b id (path t) (drive t) = -t := by
  rw [row, (early t ht).2, (early t ht).1]
  simp

theorem zero_joint (z : State) (hz : z ∈ X) : (0 : ℝ) ∈ joint z := by
  have hu := conditions.zero
  change 0 ≤ z.1 at hz
  refine ⟨⟨⟨hu, ?_⟩, hu, ?_⟩, hu, ?_⟩
  · rw [row, sub_zero]; exact hz
  · rw [auxRow]; linarith
  rw [candidateRow]; linarith

theorem pointwise (z : State) (hz : z ∈ X) : (D.pointwiseWithRow R z).IsFeasible := by
  have h := zero_joint z hz
  exact (D.pointwiseWithRow_isFeasible_iff R z).mpr ⟨0, h.1.1, mem_cbfRow_iff.mpr h.2.2⟩

/-- A single locally Lipschitz selection on the entire auxiliary safe set. -/
theorem corner_joint (z : State) (hz : z ∈ safeSet B) : (-1 : ℝ) ∈ joint z := by
  change 0 ≤ S.feasibilityBarrier b id (-1) z at hz
  rw [barrier] at hz
  refine ⟨⟨⟨corner.1, ?_⟩, corner.1, ?_⟩, corner.1, ?_⟩
  · rw [row]; linarith
  · rw [auxRow]; linarith
  rw [candidateRow]; linarith

/-- The obstruction is the original row. It already implies the candidate row. -/
theorem redundant : D.IsFeasibleWithRow R ↔ D.IsFeasible := by
  apply D.isFeasibleWithRow_iff_of_redundant R (show (0 : ℝ) ≤ 1 from zero_le_one)
    (fun _ h ↦ h.le)
  intro z _ u hu
  have h : 0 ≤ S.cbfValue b id z u := hu.2
  apply mem_cbfRow_iff.mpr
  rw [row] at h
  rw [candidateRow]
  linarith

/-- Universal over all controls, including time-only signals and any free slack. -/
theorem infeasible : ¬ D.IsFeasible := by
  rintro ⟨z, u, δ, h⟩
  have hd (t : ℝ) (ht : t ∈ Icc 0 P.T) :
      HasDerivWithinAt z (-u t, 64 * max ((z t).1 - 1 / 4) 0 * (1 - u t) * (z t).2 ^ 2)
        (Icc 0 P.T) t := by
    rw [← field_eq]
    exact h.solution t ht
  refine impossible (fun s ↦ (z s).1) (fun s ↦ (z s).2) u
    (congrArg Prod.fst h.start) (congrArg Prod.snd h.start) ?_ ?_
    (fun t ht ↦ (show u t ∈ Icc (-1) 1 from h.inputs t ht).2) ?_
  · exact fun t ht ↦ (hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t (hd t ht)
  · exact fun t ht ↦ (hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivWithinAt t (hd t ht)
  intro t ht
  rw [← row]
  exact h.barrier t ht

/-- FEAS-022 locates the missing hypothesis for every such selector. -/
theorem incomplete {k : ℝ × State → ℝ} (hk : LocallyLipschitz k)
    (hsel : ∀ t ≥ 0, ∀ z ∈ safeSet B,
      k (t, z) ∈ S.safeInputs b id z ∩ S.safeInputs B αf z) :
    ¬ IsForwardComplete (S.closedLoop k) := by
  intro hc
  apply infeasible
  exact OCP.CBFData.isFeasible_of_common_feedback (D := D) auxCertificate
    (show 0 ≤ B (1, 1) by unfold B; rw [barrier]; norm_num) hk hc hsel

/-- FEAS-023 rules out a full corner solution staying in the domain. -/
theorem no_corner : ¬ ∃ z, z 0 = P.initial ∧
    IsSolutionOn (S.closedLoop fun _ ↦ -1) z (Icc 0 P.T) ∧ ∀ t ∈ Icc 0 P.T, z t ∈ X := by
  rintro ⟨z, he, hy, hx⟩
  have hf : 0 ≤ B (1, 1) := by unfold B; rw [barrier]; norm_num
  have hp : 0 ≤ ψ (1, 1) := by norm_num [ψ]
  obtain ⟨δ, hδ⟩ := OCP.CBFData.exists_slack_of_candidate (D := D) conditions corner he hy hx
    hf hp classicalCandidate.barrier
    (fun _ h ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two h.le) gain
  exact infeasible ⟨z, _, δ, hδ.1⟩

theorem zero_solution :
    IsSolutionOn (S.closedLoop fun _ ↦ 0) zeroPath (Ico (0 : ℝ) (1 / 48)) := by
  intro t ht
  rw [closedLoop, field_eq]
  have he : (zeroPath t).1 = 1 := rfl
  norm_num [he, show max (1 - 1 / 4 : ℝ) 0 = 3 / 4 by norm_num]
  exact zeroPath_deriv t ht

/-- Zero selects the original row on its own safe set. Completeness of
this feedback would already contradict the obstruction at T = 1/2. -/
theorem zero_incomplete : ¬ IsForwardComplete (S.closedLoop fun _ ↦ 0) := by
  intro hc
  apply infeasible
  refine OCP.CBFData.isFeasible_of_common_feedback (D := D) certificate
    (show (0 : ℝ) ≤ 1 from zero_le_one) (LipschitzWith.const 0).locallyLipschitz hc ?_
  intro _ _ z hz
  have h := (zero_joint z hz).1.1
  exact ⟨h, h⟩

/-- The same feedback realizes both rows on every shorter pre-escape interval. -/
theorem short {T : ℝ} (hT : 0 < T) (hlt : T < 1 / 48) :
    (data T hT).IsFeasibleWithRow R := by
  refine ((data T hT).isFeasibleWithRow_iff_realized R).mpr
    ⟨fun _ ↦ 0, zeroPath, zeroPath_start, zero_solution.mono ?_, fun t _ ↦ ?_⟩
  · exact fun _ ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩
  have h := zero_joint (zeroPath t) (show (0 : ℝ) ≤ 1 from zero_le_one)
  exact ⟨h.1.1, mem_cbfRow_iff.mpr h.2.2⟩

/-- One model and initial state. No failure of a particular controller alone
would imply the two final nonexistence statements. -/
theorem counterexample70 :
    S.IsCBFWith b id ∧ S.IsCBFWith B αf ∧ S.IsFeasibilityCorner b X (-1) ∧
    S.CandidateConditions b id (-1) αf X ψ 1 ∧
    S.IsClassicalCandidateOn b id (-1) αf X (fun z _ ↦ ψ z) ∧
    P.IsFeasible ∧ drive 0 ∈ joint P.initial ∧
    LocallyLipschitz drive ∧ path 0 = P.initial ∧ IsSolution (S.closedLoop fun p ↦ drive p.1) path ∧
    (∀ t ≥ 0, 1 / 8 ≤ (path t).1 ∧ drive t ∈ S.safeInputs B αf (path t) ∩
      S.safeInputs ψ id (path t)) ∧
    (∀ z ∈ X, (0 : ℝ) ∈ joint z ∧ (D.pointwiseWithRow R z).IsFeasible) ∧
    (∀ z ∈ safeSet B, (-1 : ℝ) ∈ joint z) ∧
    (¬ IsForwardComplete (S.closedLoop fun _ ↦ -1)) ∧
    zeroPath 0 = P.initial ∧
    IsSolutionOn (S.closedLoop fun _ ↦ 0) zeroPath (Ico (0 : ℝ) (1 / 48)) ∧
    Tendsto (fun t ↦ (zeroPath t).2) (𝓝[<] (1 / 48 : ℝ)) atTop ∧
    (¬ IsForwardComplete (S.closedLoop fun _ ↦ 0)) ∧
    (∀ T (hT : 0 < T), T < 1 / 48 → (data T hT).IsFeasibleWithRow R) ∧
    (¬ D.IsFeasible) ∧ ¬ D.IsFeasibleWithRow R :=
  ⟨certificate, auxCertificate, corner, conditions, classicalCandidate, ⟨path, drive, physical⟩,
    initial, drive_lip, start, solution, fun t ht ↦ ⟨level t ht, control t ht⟩,
    fun z hz ↦ ⟨zero_joint z hz, pointwise z hz⟩, corner_joint,
    incomplete (LipschitzWith.const (-1)).locallyLipschitz (fun _ _ z hz ↦ (corner_joint z hz).1),
    zeroPath_start, zero_solution, zeroPath_escape, zero_incomplete, fun _ ↦ short,
    infeasible, fun h ↦ infeasible (redundant.mp h)⟩

end

end Counterexamples.CandidateEscape
