module

import ILeanSafeAutonomyCBF.Learning.StateLabels
import ILeanSafeAutonomyCBF.Learning.CertifiedRegion
import all Tests.Counterexamples.HighOrderDegree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 88. An exact pointwise classifier with a missing initial level

The plant of counterexample 64 has its input direction reversed here, with 0 ≤ u ≤ 1.
The original row from b = x − v is 4x − u ≥ 0. Thus H = x classifies feasibility
of (5.3) exactly. For H the two identity gains reduce (5.21) to u ≥ 0.
The zero controller satisfies that inequality everywhere. It even minimizes the
original QP wherever feasible. Its trajectory from (1, −2) starts with ψ₁ = −1
and loses pointwise feasibility while b is still positive.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.Learning SafeAutonomyCBF.SampledData
open Counterexamples.HighOrderDegree (State gains)

namespace Counterexamples.LearnedInitial

noncomputable section

def S : ControlAffineSystem State ℝ where
  f := HighOrderDegree.S.f
  g _ := ContinuousLinearMap.inr ℝ ℝ ℝ
  inputs := (InputBox.scalar 0 1).inputs
  closed_inputs := (InputBox.scalar 0 1).isClosed_inputs
  drift_lip := HighOrderDegree.S.drift_lip
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def H : State → ℝ := Prod.fst
def b (z : State) := z.1 - z.2
def feedback (_ : ℝ × State) : ℝ := 0
def initial : State := (1, -2)
def path (t : ℝ) : State := ((1 - t) * Real.exp (-t), (t - 2) * Real.exp (-t))
def flow (z : State) (t : ℝ) : State :=
  ((z.1 + t * (z.1 + z.2)) * Real.exp (-t), (z.2 - t * (z.1 + z.2)) * Real.exp (-t))

theorem zero : (0 : ℝ) ∈ S.inputs := InputBox.mem_scalar.mpr ⟨le_rfl, zero_le_one⟩

theorem dynamics (k : ℝ × State → ℝ) (p : ℝ × State) :
    S.closedLoop k p = (p.2.2, -p.2.1 - 2 * p.2.2 + k p) := by
  change (p.2.2 + 0, -p.2.1 - 2 * p.2.2 + k p) = _
  rw [add_zero]

theorem start : path 0 = initial := by norm_num [path, initial]

theorem flow_start (z : State) : flow z 0 = z := by simp [flow]

theorem flow_solution (z : State) : IsSolution (S.closedLoop feedback) (flow z) := by
  intro t _
  have ht := hasDerivAt_id' t
  have he := ht.neg.exp
  have ha := ht.mul_const (z.1 + z.2)
  rw [dynamics]
  convert! (((ha.const_add z.1).mul he).prodMk ((ha.const_sub z.2).mul he)).hasDerivWithinAt
    using 1
  ext <;> dsimp [feedback, flow] <;> ring

theorem complete : IsForwardComplete (S.closedLoop feedback) :=
  fun z ↦ ⟨flow z, flow_solution z, flow_start z⟩

theorem solution : IsSolution (S.closedLoop feedback) path := by
  have he : path = flow initial := by
    funext t
    ext <;> dsimp [path, flow, initial] <;> ring
  rw [he]
  exact flow_solution initial

theorem lost {t : ℝ} (ht : 1 < t) : H (path t) < 0 :=
  mul_neg_of_neg_of_pos (sub_neg.mpr ht) (Real.exp_pos _)

theorem safe_until {t : ℝ} (ht : t ≤ 5 / 4) : 0 < b (path t) := by
  change 0 < (1 - t) * Real.exp (-t) - (t - 2) * Real.exp (-t)
  rw [← sub_mul]
  exact mul_pos (by linarith) (Real.exp_pos _)

/-- Flipping the input direction leaves every drift iterate unchanged. -/
theorem reverse_row (c : State → ℝ) (z : State) :
    S.lieG c z = -HighOrderDegree.S.lieG c z := by
  ext
  simp [lieG, S, HighOrderDegree.S]

theorem degree : S.HasRelativeDegreeOn H univ 2 := by
  refine ⟨univ_nonempty, by decide, ?_, ?_, ?_⟩
  · intro i hi z hz
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact HighOrderDegree.degree.smooth 0 (by decide) z hz
    · exact HighOrderDegree.degree.smooth 1 (by decide) z hz
  · intro i hi z _
    obtain rfl : i = 0 := by omega
    rw [iteratedLieF_zero, reverse_row, show H = HighOrderDegree.b from rfl,
      HighOrderDegree.lower, neg_zero]
  · intro z hz
    rw [reverse_row]
    exact neg_ne_zero.mpr (HighOrderDegree.degree.leading z hz)

theorem first : S.hocbfPsi (H ∘ Prod.snd) gains 1 = fun p ↦ p.2.2 + p.2.1 := by
  rw [hocbfPsi_autonomous]
  exact congrArg (· ∘ Prod.snd) HighOrderDegree.first_eq

theorem chain : S.HasHOCBFChain (H ∘ Prod.snd) gains 2 0 := by
  have h := HighOrderDegree.chain 0
  refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr (degree.mono (subset_univ _)
    ((nonempty_Ici.prod univ_nonempty).image _)), h.smooth, ?_, ?_, ?_, ?_⟩
  · intro i _
    exact Or.inr ⟨⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩,
      strictMono_id.strictMonoOn _, rfl⟩, differentiable_id.differentiableOn⟩
  · intro i hi t ht z
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.regular 0 hi t ht z
    · exact h.regular 1 hi t ht z
  · intro i hi t _ z
    obtain rfl : i = 0 := by omega
    exact degree.lower 0 hi z (mem_univ _)
  · intro t _ z
    rw [hocbfPsi_autonomous, iteratedTotalF_autonomous, timeLieG, timeLieG,
      reverse_row, reverse_row]
    exact congrArg Neg.neg (HighOrderDegree.row z)

theorem recursive (t : ℝ) (z : State) (u : ℝ) :
    S.hocbfValue (H ∘ Prod.snd) gains 2 (t, z) u = u := by
  have h := HighOrderDegree.recursive t z (-u)
  rw [hocbfValue, timeLieG, map_neg, neg_neg] at h
  rw [hocbfValue, timeLieG, reverse_row, neg_apply]
  exact h

theorem printed (t : ℝ) (z : State) (u : ℝ) :
    S.bookValue (H ∘ Prod.snd) gains 2 (t, z) u = u := by
  have h := HighOrderDegree.printed t z (-u)
  rw [bookValue, map_neg, neg_neg] at h
  rw [bookValue, reverse_row, neg_apply]
  exact h

theorem selected (t : ℝ) (z : State) :
    feedback (t, z) ∈ S.bookInputs (H ∘ Prod.snd) gains 2 (t, z) ∧
    feedback (t, z) ∈ S.hocbfInputs (H ∘ Prod.snd) gains 2 (t, z) :=
  ⟨⟨zero, by rw [printed]; exact le_rfl⟩, ⟨zero, by rw [recursive]; exact le_rfl⟩⟩

theorem book_certificate : S.IsBookHOCBFWith (H ∘ Prod.snd) gains 2 0 := by
  apply isBookHOCBFWith_of_inputs chain
  · have h := (HighOrderDegree.book_certificate 0).regular
    constructor
    · intro i hi t ht z
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact h.output 0 hi t ht z
      · exact h.output 1 hi t ht z
    · intro i hi j hj t ht z
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact h.gains 0 hi 0 hj t ht z
  · exact fun _ _ z _ ↦ degree.leading z (mem_univ _)
  · exact fun t _ z _ ↦ ⟨_, (selected t z).1⟩

theorem certificate : S.IsHOCBFWith (H ∘ Prod.snd) gains 2 0 :=
  isHOCBFWith_of_inputs chain fun t _ z _ ↦ ⟨_, (selected t z).2⟩

def V (z : State) := z.1 ^ 2 + 1 / 2 * (z.1 + z.2) ^ 2

/-- Original point problems (5.3), with one obstacle and free CLF slack. -/
def O : Online Unit State ℝ Unit where
  S := S
  τ := Schedule.periodic 0 (1 / 4) (by norm_num)
  steps := 1
  initial := initial
  b := fun _ ↦ b ∘ Prod.snd
  Family := Unit
  kind := id
  order := fun _ ↦ 1
  scale := fun _ _ _ ↦ 3
  exponent := fun _ _ _ ↦ 1
  V := V
  rate := 1 / 2
  C := fun v ↦ v ^ 2
  weight := 1
  weight_nonneg := zero_le_one

theorem qp (p : ℝ × State) :
    (O.problem () p).IsQuadraticProgram ((Unit × Bool) ⊕ Option Unit) :=
  Online.isQP_box (InputBox.scalar 0 1) rfl isQuadraticObjective_norm_sq

theorem db (z : State) :
    fderiv ℝ b z = ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_fst.sub hasFDerivAt_snd).fderiv

theorem original_degree : S.HasRelativeDegreeOn b univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun _ _ ↦ differentiableAt_fst.sub differentiableAt_snd, ?_⟩
  intro z _ h
  have h₁ := DFunLike.congr_fun h 1
  simp [lieG, db, S] at h₁

theorem original_value (t : ℝ) (z : State) (u : ℝ) :
    O.value () () (t, z) u = 4 * H z - u := by
  change S.hocbfValue (b ∘ Prod.snd) (fun _ ↦ powerGain 3 1) 1 (t, z) u = _
  have hp : powerGain 3 1 (b z) = 3 * b z := by
    unfold powerGain
    split <;> simp
  rw [hocbfValue, hocbfPsi_autonomous]
  change S.lieF b z + powerGain 3 1 (b z) + S.lieG b z u = _
  rw [hp, lieF, lieG, db]
  simp [S, HighOrderDegree.S, b, H]
  ring

/-- Exact on the whole state space, even at b < 0, for the pointwise QP. -/
theorem exact_classifier (t : ℝ) (z : State) :
    (O.problem () (t, z)).IsFeasible ↔ 0 ≤ H z := by
  rw [Online.isFeasible_iff]
  constructor
  · rintro ⟨u, hu, hr⟩
    have h := hr ()
    rw [original_value] at h
    linarith [(InputBox.mem_scalar.mp hu).1]
  · intro h
    refine ⟨0, zero, ?_⟩
    rintro ⟨⟩
    rw [original_value]
    linarith

theorem decay (z : State) : S.clfValue V (1 / 2) z 0 ≤ 0 := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have hd := (hx.pow 2).add (((hx.add hasFDerivAt_snd).pow 2).const_mul (1 / 2 : ℝ))
  rw [clfValue, map_zero, add_zero, lieF]
  erw [hd.fderiv]
  simp [S, HighOrderDegree.S, V]
  nlinarith only [sq_nonneg (z.1 - z.2), sq_nonneg z.2]

/-- Zero effort and zero slack are jointly optimal whenever the original QP is feasible. -/
theorem optimal_iff (t : ℝ) (z : State) :
    (O.problem () (t, z)).IsOptimal (0, 0) ↔ 0 ≤ H z := by
  refine ⟨fun h ↦ (exact_classifier t z).mp ⟨_, h.1⟩, fun h ↦ ?_⟩
  refine ⟨Online.feasible_iff.mpr ⟨zero, ?_, decay z⟩, ?_⟩
  · rintro ⟨⟩
    rw [original_value]
    exact sub_nonneg.mpr (mul_nonneg (by norm_num) h)
  · intro w _
    change ‖(0 : ℝ)‖ ^ 2 + 1 * 0 ^ 2 ≤ ‖w.1‖ ^ 2 + 1 * w.2 ^ 2
    simpa using add_nonneg (sq_nonneg ‖w.1‖) (sq_nonneg w.2)

theorem optimal_on_path (t : ℝ) : (O.problem () (t, path t)).IsOptimal (0, 0) ↔ t ≤ 1 := by
  rw [optimal_iff]
  exact (mul_nonneg_iff_of_pos_right (Real.exp_pos (-t))).trans sub_nonneg

theorem exact_labels : FitsStates id H (O.HasQPPath () 1) univ :=
  fun z _ ↦ ((Online.hasQPPath_one_iff).trans (exact_classifier _ z)).symm

def C : StateClassifier State Unit where
  H := fun _ ↦ H
  order := fun _ ↦ 2
  gain := fun _ ↦ gains

theorem regular : C.Regular S := by
  refine ⟨fun _ ↦ chain, ?_, fun _ _ _ _ hr ↦ hr.le⟩
  intro _ i l h
  change i + l + 1 < 2 at h
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
  exact differentiable_fst

theorem exact_joint : C.Exact {z | O.HasQPPath () 1 z} := by
  apply Set.ext
  intro z
  exact ⟨fun hz ↦ (exact_labels z (mem_univ _)).mp (hz ()),
    fun hz _ ↦ (exact_labels z (mem_univ _)).mpr hz⟩

theorem common (t : ℝ) (z : State) : feedback (t, z) ∈ C.jointInputs S z := by
  refine ⟨zero, fun j ↦ ?_⟩
  rw [C.inputs_eq_bookInputs S j (show 0 < 2 by decide) t]
  exact (selected t z).1

theorem core_iff (z : State) : z ∈ C.core S ↔ 0 ≤ z.1 ∧ 0 ≤ z.1 + z.2 := by
  have h₁ : S.autonomousPsi H gains 1 z = z.1 + z.2 := by
    change HighOrderDegree.first z = _
    rw [HighOrderDegree.first_eq]
    exact add_comm _ _
  constructor
  · intro h
    rw [← h₁]
    exact ⟨(h ()).2 0 (by decide), (h ()).2 1 (by decide)⟩
  · intro h _
    refine ⟨show 0 < 2 by decide, fun i hi ↦ ?_⟩
    change i < 2 at hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact h.1
    exact h.2.trans h₁.ge

/-- For this closed loop, the missing level is necessary as well as sufficient
for pointwise QP feasibility along *all* solutions for all future times. -/
theorem preserved_iff (z : State) :
    (∀ x, IsSolution (S.closedLoop feedback) x → x 0 = z →
      ∀ t ≥ 0, (O.problem () (t, x t)).IsFeasible) ↔ 0 ≤ z.1 ∧ 0 ≤ z.1 + z.2 := by
  constructor
  · intro h
    have test (t : ℝ) (ht : 0 ≤ t) : 0 ≤ z.1 + t * (z.1 + z.2) :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos (-t))).mp
        ((exact_classifier _ _).mp (h _ (flow_solution z) (flow_start z) t ht))
    have hx : 0 ≤ z.1 := by simpa using test 0 le_rfl
    refine ⟨hx, ?_⟩
    by_contra! hn
    let t := (-1 - z.1) / (z.1 + z.2)
    have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hn.le
    have he : t * (z.1 + z.2) = -1 - z.1 := div_mul_cancel₀ _ hn.ne
    have hb := test t ht
    rw [he] at hb
    linarith
  · intro h x hx he t ht
    have hs := ((C.exact_iff _).mp exact_joint).1
    have hi : x 0 ∈ C.core S := he.symm ▸ (core_iff z).mpr h
    have hp := regular.feasible_along hs hx hi (fun s _ ↦ common s _) t ht
    exact (exact_classifier _ _).mpr ((exact_labels _ (mem_univ _)).mpr hp)

theorem missing_level :
    H (path 0) = 1 ∧ S.hocbfPsi (H ∘ Prod.snd) gains 1 (0, path 0) = -1 ∧
      path 0 ∉ S.hocbfRegion (H ∘ Prod.snd) gains 2 0 := by
  rw [start, first]
  refine ⟨rfl, by norm_num [initial], fun h ↦ ?_⟩
  have h₁ := mem_hocbfRegion_iff.mp h 1 (by decide)
  rw [first] at h₁
  norm_num [initial] at h₁

theorem not_invariant :
    ¬ IsFeasibilityForwardInvariant (S.closedLoop feedback) {z | O.HasQPPath () 1 z} := by
  intro h
  have hf := (exact_labels (path 0) (mem_univ _)).mp
    (show 0 ≤ H (path 0) by rw [missing_level.1]; exact zero_le_one)
  have ht := h path solution hf (5 / 4) (by norm_num)
  exact (lost (by norm_num : (1 : ℝ) < 5 / 4)).not_ge
    ((exact_labels (path (5 / 4)) (mem_univ _)).mpr ht)

theorem counterexample88 :
    S.HasRelativeDegreeOn H univ 2 ∧
    S.IsBookHOCBFWith (H ∘ Prod.snd) gains 2 0 ∧ S.IsHOCBFWith (H ∘ Prod.snd) gains 2 0 ∧
    C.Regular S ∧ C.Exact {z | O.HasQPPath () 1 z} ∧
    (∀ t z, feedback (t, z) ∈ C.jointInputs S z) ∧
    (∀ t z, (O.problem () (t, z)).IsFeasible ↔ 0 ≤ H z) ∧
    LipschitzWith 0 feedback ∧ IsForwardComplete (S.closedLoop feedback) ∧
    IsSolution (S.closedLoop feedback) path ∧
    (∀ t z, feedback (t, z) ∈ S.bookInputs (H ∘ Prod.snd) gains 2 (t, z) ∧
      feedback (t, z) ∈ S.hocbfInputs (H ∘ Prod.snd) gains 2 (t, z)) ∧
    H (path 0) = 1 ∧ S.hocbfPsi (H ∘ Prod.snd) gains 1 (0, path 0) = -1 ∧
    (∀ t, (O.problem () (t, path t)).IsOptimal (0, 0) ↔ t ≤ 1) ∧
    (O.problem () (0, path 0)).IsFeasible ∧ (∀ t ≤ 5 / 4, 0 < b (path t)) ∧
    (∀ t > 1, H (path t) < 0 ∧ ¬ (O.problem () (t, path t)).IsFeasible) ∧
    ¬ IsFeasibilityForwardInvariant (S.closedLoop feedback) {z | O.HasQPPath () 1 z} := by
  refine ⟨degree, book_certificate, certificate, regular, exact_joint, common, exact_classifier,
    LipschitzWith.const _,
    complete, solution, selected, missing_level.1, missing_level.2.1, optimal_on_path, ?_,
    fun _ ht ↦ safe_until ht, ?_, not_invariant⟩
  · rw [exact_classifier, missing_level.1]
    exact zero_le_one
  · intro t ht
    exact ⟨lost ht, fun h ↦ (lost ht).not_ge ((exact_classifier t _).mp h)⟩

end

end Counterexamples.LearnedInitial
