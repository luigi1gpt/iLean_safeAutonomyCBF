module

import ILeanSafeAutonomyCBF.Learning.SearchPriority
import ILeanSafeAutonomyCBF.Learning.ReplayDiagnosis
import all Tests.Offline
import all Tests.Online
import all Tests.Counterexamples.SearchPriority
import all Tests.ReplayDiagnosis
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.NormNum

/-! # Algorithm 1: priority and boundary cases -/

open Set SafeAutonomyCBF.Learning OfflineTests SearchPriorityTests

namespace StrictSearchTests

noncomputable section

def axis (_ : Unit) : ℝ := 1

def perturb (_ : ℕ) (_ : ℝ) (_ : Unit) : ℝ := -2

theorem stopped : (search (some 0)).AlgorithmOne A axis perturb
    (fun _ : Fin 1 ↦ 3) (fun _ ↦ 0) (fun _ : Fin 1 ↦ 2) (fun _ ↦ 1 / 2)
    1 (3, 1) (3, 1) :=
  ⟨balanced.1, balanced.2.1, incumbent, .stationary measured_zero rfl⟩

/-- Counterexample 107 ceases to have two outcomes under strict priority. -/
theorem only_old :
    (search (some 0)).Run A 1 (3, 1) (2, 0) ∧
    ¬ (search (some 0)).StrictRun A axis perturb 1 (3, 1) (2, 0) := by
  refine ⟨moves, fun h ↦ ?_⟩
  have he := h.zero_result rfl
  norm_num at he

example : A.Verified (3, 1) ∧ (1 : ℝ) ≤ 1 := stopped.verified

example : (search (some 0)).Run A 1 (3, 1) (3, 1) := stopped.run.toRun

theorem measured_flat (g : ℝ →L[ℝ] ℝ)
    (h : (search (some g)).UsesSecants A axis (perturb 1 3) 1 (3, 1)) : g = 0 := by
  refine (h.flat_iff (g := g) rfl ?_).mpr (fun _ s ↦ (slope_iff s).mp)
  intro f hf
  ext
  exact hf ()

example : ¬ (search none).UsesSecants A axis (perturb 1 3) 1 (3, 1) :=
  fun m ↦ m.none_iff.mp rfl ⟨(), 0, secant_zero⟩

example : ¬ (search (some 0)).UsesSecants A axis (fun _ ↦ 2) 1 (2, 0) :=
  fun m ↦ unavailable.none_iff.mp rfl
    (by obtain ⟨i, hs⟩ := (m.components (g := 0) rfl).1; exact ⟨i, 0, hs⟩)

/-- A genuinely two-dimensional partial estimate. Only the horizontal
perturbation remains in the domain. Empty LPs consume one round. -/
def plane : Offline (ℝ × ℝ) where
  domain := {p | p.2 = 0}
  success := fun _ ↦ True
  observe := fun p ↦ A.observe p.1

def basis : Bool → ℝ × ℝ
  | true => (1, 0)
  | false => (0, 1)

def first : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ

def emptyBox : Search (ℝ × ℝ) :=
  ⟨fun _ ↦ 1, id, ∅, 1, zero_lt_one, fun _ _ ↦ some first⟩

theorem horizontal : Secant plane ((2, 0), 0) (basis true) 1 1 := by
  refine ⟨one_ne_zero, 1, ?_, by norm_num⟩
  norm_num [basis]
  exact ⟨rfl, trivial, incumbent.2.2⟩

theorem vertical : ¬ ∃ s, Secant plane ((2, 0), 0) (basis false) 1 s := by
  rintro ⟨_, _, _, h, _⟩
  have hv := h.1
  norm_num [plane, basis] at hv

theorem partial_data : emptyBox.UsesSecants plane basis (fun _ ↦ 1) 1 ((2, 0), 0) := by
  refine ⟨⟨true, 1, horizontal⟩, ?_⟩
  rintro (_ | _)
  · exact .inr ⟨vertical, rfl⟩
  · exact .inl horizontal

theorem blocked : emptyBox.StrictRun plane basis (fun _ _ _ ↦ 1) 1 ((2, 0), 0) ((2, 0), 0) := by
  refine .blocked (g := first) partial_data rfl ?_ ?_ (.done _)
  · intro h
    exact one_ne_zero (DFunLike.congr_fun h (basis true))
  · rintro ⟨_, _, _, _, hm, _⟩
    exact hm.1.1

/-- A nonzero slope can lead to an acceptable tie despite a negative
classifier at the new point. -/
def forward (step : ℝ) (hp : 0 < step) : Search ℝ :=
  { search (some (ContinuousLinearMap.id ℝ ℝ)) with step, positive := hp }

theorem nonzero : ContinuousLinearMap.id ℝ ℝ ≠ 0 :=
  fun h ↦ one_ne_zero (DFunLike.congr_fun h 1)

theorem guided_three :
    (forward 2 (by norm_num)).CheckedProposal A 1 3 1 := by
  refine .guided (g := ContinuousLinearMap.id ℝ ℝ) (v := -1) rfl
    ⟨guided.1, isMinOn_iff.mpr (fun _ hv ↦ hv.1.1)⟩ ?_ ?_ ?_ <;>
    norm_num [forward, search, A]

theorem tied :
    (forward 2 (by norm_num)).StrictRun A axis (fun _ _ _ ↦ -1) 1 (3, 1) (1, 1) := by
  have hs : Secant A (3, 1) 1 (-1) 1 := by
    refine ⟨by norm_num, 0, ?_, by norm_num⟩
    norm_num
    exact retained.1
  exact .update (g := ContinuousLinearMap.id ℝ ℝ) (y := (1, 1))
    ⟨⟨(), 1, hs⟩, fun _ ↦ .inl hs⟩ rfl nonzero guided_three ⟨perturbed.1, le_rfl⟩ (.done _)

theorem worse : Search.Rejection A (2, 0) 3 :=
  .worse incumbent zero_lt_one

example : ¬ ∃ d, Search.Improves A (2, 0) (3, d) := Search.rejection_iff.mp worse

example : Search.Rejection A (2, 0) 4 := .outside (by norm_num [A])

/-- A successful guided replay at 1. Its score is read only after the LP.
Both variants have identical measurements at the incumbent and at 3. -/
def descent : Search ℝ := { forward 1 zero_lt_one with H := fun _ ↦ 1 }

theorem stop_at_two {B : Offline ℝ} (ok : B.Verified (2, 0)) (trial : B.Verified (3, 1))
    (dom : (1 : ℝ) ∈ B.domain) (pass : B.success 1) (reject : Search.Rejection B (2, 0) 1) :
    B.Verified (2, 0) ∧ descent.StrictRun B axis (fun _ _ _ ↦ 1) 1 (2, 0) (2, 0) := by
  have hs : Secant B (2, 0) 1 1 1 := by
    refine ⟨one_ne_zero, 1, ?_, by norm_num⟩
    norm_num
    exact trial
  have he : (2 : ℝ) + descent.step • (-1 : ℝ) = 1 := by norm_num [descent, forward]
  refine ⟨ok, .stop (p := 1) (g := ContinuousLinearMap.id ℝ ℝ)
    ⟨⟨(), 1, hs⟩, fun _ ↦ .inl hs⟩ rfl nonzero
    (.guided (v := -1) (g := ContinuousLinearMap.id ℝ ℝ) rfl ?_
      (he.symm ▸ dom) (he.symm ▸ pass) he.symm) reject⟩
  have hc := hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (2 : ℝ)
  refine ⟨⟨by norm_num [descent, forward, search], hc.differentiableAt, ?_⟩,
    isMinOn_iff.mpr (fun _ hv ↦ hv.1.1)⟩
  norm_num [descent, forward, search]

theorem stop_worse : descent.StrictRun A axis (fun _ _ _ ↦ 1) 1 (2, 0) (2, 0) :=
  (stop_at_two retained.1 incumbent perturbed.1.1 perturbed.1.2.1
    (.worse perturbed.1 zero_lt_one)).2

def absent : Offline ℝ :=
  { A with observe := fun p ↦
      if p = 1 then ⟨Icc 0 1, fun _ ↦ 1, id⟩ else A.observe p }

theorem stop_unscored : descent.StrictRun absent axis (fun _ _ _ ↦ 1) 1 (2, 0) (2, 0) := by
  have ok : absent.Verified (2, 0) :=
    ⟨retained.1.1, retained.1.2.1, by simpa [absent] using retained.1.2.2⟩
  have trial : absent.Verified (3, 1) :=
    ⟨incumbent.1, incumbent.2.1, by simpa [absent] using incumbent.2.2⟩
  refine (stop_at_two ok trial perturbed.1.1 perturbed.1.2.1
    (.unscored perturbed.1.1 perturbed.1.2.1 ?_)).2
  rintro ⟨d, hd⟩
  exact missing d (by simpa [absent] using hd)

open OnlineChecks ReplayDiagnosisTests

/-- Missing scores justify rejection, but cannot by themselves enable GD. -/
example :
    let B := (O 4).offline () (fun _ ↦ run 4) (fun _ ↦ 1) univ false
    Search.Rejection B (θ, 1) θ ∧ θ ∈ B.domain ∧ B.success θ := by
  obtain ⟨dom, ok, none⟩ := Online.diagnosis_noScore_iff.mp unscored.1
  exact ⟨.unscored dom ok none, dom, ok⟩

/-- Missing the specified terminal target can trigger a retry even though
all the original online QPs were solved. -/
example :
    let B := (O 4).offline () (fun _ ↦ run 4) (fun _ ↦ 1) {0} false
    ¬ (θ ∈ B.domain ∧ B.success θ) :=
  Online.retry_iff.mpr (.inr ⟨_, missed_target.1, trivial⟩)

end
end StrictSearchTests
