module

import ILeanSafeAutonomyCBF.Feasibility.Candidate
import ILeanSafeAutonomyCBF.Synthesis.FeasibilityQP
import all Tests.Counterexamples.Candidate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

/-! # Theorems 4.2 and 4.3 on the same plant and initial state as counterexample 62

The constant controller follows the other solution. We use only its initial
state and dynamics to invoke the constructive theorem. The remaining tests
check each row-based interface separately against the explicit solution.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem Counterexamples.Candidate

namespace CandidateTests

theorem conditions : S.CandidateConditions b id (-1) αf X φ 1 where
  residual z _ := residual z
  degree := degree 4
  drift z hz := (alignment z hz).1
  pos := one_pos
  parallel z hz := (alignment z hz).2
  zero := ⟨neg_one_lt_zero.le, zero_le_one⟩

example : S.IsCandidateOn b id (-1) αf X (fun z _ ↦ φ z) := conditions.candidate

theorem gain : ClassKOn id (Ici 0) :=
  ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, fun _ _ _ _ h ↦ h, rfl⟩

theorem sign (r : ℝ) (hr : r < 0) : αf r ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos zero_le_two hr.le

theorem smooth (k : ℝ) : ContDiff ℝ 1 (level k) :=
  (contDiff_fst.add (contDiff_const.mul contDiff_snd)).sub contDiff_const

theorem regularF : ContDiff ℝ 1 (S.feasibilityBarrier b id (-1)) := by
  rw [barrier]
  exact smooth 2

theorem initialF : 0 ≤ S.feasibilityBarrier b id (-1) (other 0) := by
  rw [common.1]
  exact start.2.2.1.ge

theorem initialφ : 0 ≤ φ (other 0) := by
  rw [common.1]
  exact start.2.1.ge

theorem initialK : (S.safeInputs b id (other 0)).Nonempty :=
  (corner.feasible_iff (x := other 0) (show (0 : ℝ) ≤ 0 from le_rfl)).mpr initialF

/-- At the boundary both margins vanish. All three rows share one witness. -/
example : ∃ u ∈ S.safeInputs b id (other 0) ∩ S.safeInputs φ id (other 0),
    u ∈ S.safeInputs (S.feasibilityBarrier b id (-1)) αf (other 0) :=
  conditions.common_input corner (show (0 : ℝ) ≤ 0 from le_rfl) initialF initialφ gain

variable {T : ℝ}

theorem trajectory : IsSolutionOn (S.closedLoop fun _ ↦ -1) other (Icc 0 T) :=
  IsSolutionOn.mono (T := Ici 0) common.2.1 Icc_subset_Ici_self

theorem domain (t : ℝ) (ht : t ∈ Icc 0 T) : other t ∈ X := ht.1

/-- Construct the common controller without assuming its row inequalities. -/
theorem fixed (t : ℝ) (ht : t ∈ Icc 0 T) :
    0 ≤ φ (other t) ∧
    (-1 : ℝ) ∈ S.safeInputs b id (other t) ∩ S.safeInputs φ id (other t) ∧
    (-1 : ℝ) ∈ S.safeInputs (S.feasibilityBarrier b id (-1)) αf (other t) :=
  conditions.corner_solution corner trajectory domain initialF initialφ
    (fun _ _ ↦ regularF.differentiable (by decide) _) sign gain t ht

/-- The selected-input version instead takes K and U_s as hypotheses. -/
example : ∀ t ∈ Icc 0 T, 0 ≤ φ (other t) ∧ 0 ≤ S.feasibilityBarrier b id (-1) (other t) :=
  conditions.preserve corner trajectory domain initialK initialφ regularF (smooth 4)
    sign (fun _ h ↦ h.le) (fun t ht ↦ by
      obtain ⟨_, _, hk, _, hu⟩ := common.2.2 t ht.1
      exact ⟨hk, hu⟩)

example : ∀ t ∈ Icc 0 T, (S.safeInputs b id (other t)).Nonempty :=
  safeInputs_nonempty_on_of_feasibilityBarrier corner trajectory domain initialK regularF sign
    (fun t ht ↦ (common.2.2 t ht.1).2.2.2.1.2)

example : ∀ t ∈ Icc 0 T, other t ∈ safeSet (S.feasibilityBarrier b id (-1)) :=
  feasible_on_of_residual corner trajectory domain initialK regularF sign
    (fun t ht ↦ (common.2.2 t ht.1).2.2.1.2) (fun t ht ↦ by
      rw [← Counterexamples.Candidate.residual]
      exact (fixed t ht).1)

/-- On the failing trajectory, the candidate row cannot replace the
feasibility row in Theorem 4.2 even over the first quarter unit of time. -/
example : ¬ ∀ t ∈ Icc (0 : ℝ) (1 / 4),
    0 ≤ S.cbfValue (S.feasibilityBarrier b id (-1)) αf (path t) (controller (t, path t)) := by
  intro h
  have hi : (S.safeInputs b id (path 0)).Nonempty := by
    rw [start.1, ← common.1]
    exact initialK
  exact lost (safeInputs_nonempty_on_of_feasibilityBarrier corner
    (IsSolutionOn.mono (T := Ici 0) solution Icc_subset_Ici_self)
    (fun _ ht ↦ ht.1) hi regularF sign h _ (right_mem_Icc.mpr (by norm_num)))

/-! Compare (2.20) at the original initial state with a restart at t=1/4.
Only the initial state changes. In particular both horizons have length one. -/

noncomputable section

def problem (z : State) : OCP State ℝ Unit where
  sys := S
  box := InputBox.scalar (-1) 1
  inputs_eq := by ext u; exact InputBox.mem_scalar.symm
  T := 1
  T_pos := one_pos
  initial := z
  target := 0
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := b
  smooth := contDiff_fst

def data (z : State) : (problem z).CBFData where
  α := id
  classK := gains.1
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
    · have hh : e.2 ≠ 0 := fun h₂ ↦ he (Prod.ext h h₂)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hh)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

theorem original :
    (data initial).IsFeasible ∧
    ∃ δ, (data initial).FeasibleWithRow (S.cbfRow φ id) other (fun _ ↦ -1) δ := by
  obtain ⟨δ, h⟩ := OCP.CBFData.exists_slack_of_candidate (D := data initial)
    conditions corner common.1 trajectory domain start.2.2.1.ge start.2.1.ge
    (fun _ _ ↦ regularF.differentiable (by decide) _) sign gain
  exact ⟨⟨_, _, δ, h.1⟩, δ, h⟩

def suffix (t : ℝ) := path (t + 1 / 4)

def control (t : ℝ) := signal (t + 1 / 4)

/-- Even with a positive safety output and a nonnegative state candidate,
restarting from the reached state admits no feasible (2.20) trajectory. -/
theorem restart :
    let z := path (1 / 4)
    0 < b z ∧ 0 ≤ φ z ∧
    (problem z).Feasible suffix control ∧
    (∀ t ≥ 0, control t ∈ S.safeInputs φ id (suffix t)) ∧
    ¬ ((data z).pointwise z).IsFeasible ∧ ¬ (data z).IsFeasible := by
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t + 1 / 4 := add_nonneg ht (by norm_num)
  have hs (t : ℝ) (ht : 0 ≤ t) : control t ∈ S.safeInputs φ id (suffix t) :=
    admissible (hp t ht)
  have hn : ¬ ((data (path (1 / 4))).pointwise (path (1 / 4))).IsFeasible :=
    fun h ↦ lost (((data _).pointwise_isFeasible_iff _).mp h)
  refine ⟨(levels (by norm_num)).1, (levels (by norm_num)).2,
    ⟨⟨?_, ?_, fun t ht ↦ (hs t ht.1).1⟩, fun t ht ↦ (levels (hp t ht.1)).1.le⟩,
    hs, hn, ?_⟩
  · change path (0 + 1 / 4) = path (1 / 4)
    rw [zero_add]
  · intro t _
    have ht := (hasDerivAt_id' t).add_const (1 / 4 : ℝ)
    have h := ((velocity (t + 1 / 4)).comp t ht).prodMk ht
    change HasDerivWithinAt suffix (S.closedLoop (fun p ↦ control p.1) (t, suffix t)) _ _
    rw [dynamics]
    rw [mul_one] at h
    exact h.hasDerivWithinAt
  · rintro ⟨x, u, δ, h⟩
    apply hn
    have hi := h.pointwise_feasible (t := 0) (left_mem_Icc.mpr (problem _).T_pos.le)
    rw [h.start] at hi
    exact ⟨_, hi⟩

end

end CandidateTests
