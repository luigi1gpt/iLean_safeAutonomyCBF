module

import all Tests.Counterexamples.PACBFRatio
import all Tests.RACBFSelection
import ILeanSafeAutonomyCBF.Adaptive.ComparisonTrajectory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # Finite and infinite horizons on the path of counterexample 120

The RACBF certificate has unrestricted static inputs. Along execution we
impose exactly the same physical box as in the PACBF example. The auxiliary
integrator uses half the physical trajectory, with a positive initial value.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem SafeAutonomyCBF.AdaptiveComparison
open SafeAutonomyCBF.RACBF
open Counterexamples.PACBFRatio (x u positive derivative input_bound input_derivative)
open Counterexamples.PACBFContact (S)
open Tests.RACBFSelection (A degree gap main_degree aux_certificate)

namespace Tests.AdaptiveTrajectory

noncomputable section

def model (α β : ℝ → ℝ) : Data ℝ ℝ := ⟨1, id, id, fun _ ↦ α, fun _ ↦ β⟩

def linear (c : ℝ) := model (fun z ↦ c * z) (fun z ↦ c * z)

theorem main_row (α β : ℝ → ℝ) (t y r v ν : ℝ) :
    value A A (model α β) t (y, r) (v, ν) = v - ν + α (y - r) := by
  have hd : DifferentiableAt ℝ (gap ∘ Prod.snd) (t, y, r) :=
    differentiableAt_snd.fst.sub differentiableAt_snd.snd
  change (joint A A).hocbfValue (gap ∘ Prod.snd) (fun _ ↦ α) 1 (t, y, r) (v, ν) = _
  rw [hocbfValue_one_eq_bookValue _ _ hd, bookValue_one_autonomous]
  unfold cbfValue lieF lieG gap
  erw [((hasFDerivAt_fst (𝕜 := ℝ) (p := (y, r))).sub hasFDerivAt_snd).fderiv]
  simp [joint, augment, A, Examples.SingleIntegrator.integrator]

theorem actual_iff (α β : ℝ → ℝ) (t y r v ν : ℝ) :
    (v, ν) ∈ inputs A A (model α β) t (y, r) ↔
      0 ≤ v - ν + α (y - r) ∧ 0 ≤ ν + β r := by
  have aux : A.hocbfValue (id ∘ Prod.snd) (fun _ ↦ β) 1 (t, r) ν = ν + β r := by
    rw [hocbfValue_one_eq_bookValue _ _ (differentiableAt_id.comp _ differentiableAt_snd),
      bookValue_one_autonomous]
    simp [cbfValue, lieF, lieG, A, Examples.SingleIntegrator.integrator, fderiv_id]
  change (_ ∧ 0 ≤ value A A (model α β) t (y, r) (v, ν)) ↔ _
  rw [main_row]
  exact ⟨fun h ↦ ⟨h.2, aux ▸ (show 0 ≤ A.hocbfValue (id ∘ Prod.snd)
    (fun _ ↦ β) 1 (t, r) ν from h.1.2.2)⟩, fun h ↦
    ⟨⟨mem_univ _, mem_univ _, h.2.trans aux.ge⟩, h.1⟩⟩

theorem certificate {c : ℝ} (hc : 0 < c) : IsRACBFWith A A (linear c) 0 := by
  refine ⟨degree, aux_certificate hc, ?_, ?_, ?_⟩
  · exact Tests.RACBFSelection.chain_one (main_degree A) (contDiff_fst.sub contDiff_snd)
      (γ := fun _ z ↦ c * z) (fun _ ↦
        ⟨classKOn_linearGain hc _, differentiable_id.const_mul c⟩)
  · intro i hi
    change i + 1 < 1 at hi
    omega
  · intro t _ y _
    apply sup_nonneg_of_mem (w := (-(c * y.1), -(c * y.2)))
    exact (actual_iff _ _ _ _ _ _ _).mpr ⟨by linarith, by linarith⟩

def path (t : ℝ) := (x t, (1 / 2 : ℝ) * x t)

def control (z : ℝ × ℝ × ℝ) := (u z.1, (1 / 2 : ℝ) * u z.1)

theorem solution : IsSolution ((joint A A).closedLoop control) path := by
  intro t _
  change HasDerivWithinAt path (0 + 0 + u t, 0 + (1 / 2) * u t) (Ici 0) t
  rw [zero_add, zero_add, zero_add]
  exact ((derivative t).prodMk ((derivative t).const_mul _)).hasDerivWithinAt

theorem safe_level (c t : ℝ) : path t ∈ safe A A (linear c) t := by
  constructor <;> intro i hi <;> change i < 1 at hi <;> obtain rfl : i = 0 := by omega
  · change 0 ≤ x t - (1 / 2) * x t
    linarith [positive t]
  · change 0 ≤ (1 / 2) * x t
    linarith [positive t]

/-- Exact cutoff for a common fixed slope, both for an arbitrary admissible
lift and for the explicit half-output solution. -/
theorem finite_threshold {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c) :
    IsRACBFWith A A (linear c) 0 ∧ IsSolution ((joint A A).closedLoop control) path ∧
    (RelaxationTrace (Icc 0 T) x u (fun z ↦ c * z) (fun z ↦ c * z) ↔ 2 * T ≤ c) ∧
    ((∀ t ∈ Icc 0 T, u t ∈ S.inputs ∧ path t ∈ safe A A (linear c) t ∧
       control (t, path t) ∈ inputs A A (linear c) t (path t)) ↔ 2 * T ≤ c) := by
  have row (t : ℝ) : 0 ≤ u t + c * x t ↔ 2 * t ≤ c := by
    rw [← Counterexamples.PACBFRatio.ratio t, div_le_iff₀ (positive t)]
    constructor <;> intro h <;> linarith
  refine ⟨certificate hc, solution, ?_, ?_⟩
  · rw [linear_trace_iff]
    exact ⟨fun h ↦ (row T).mp (h T (right_mem_Icc.mpr hT)).2.2,
      fun h t ht ↦ ⟨(derivative t).hasDerivWithinAt, (positive t).le,
        (row t).mpr (by linarith [ht.2])⟩⟩
  · constructor
    · intro h
      have hq := (h T (right_mem_Icc.mpr hT)).2.2
      unfold control path linear at hq
      rw [actual_iff] at hq
      exact (row T).mp (by linarith [hq.1, hq.2])
    · intro h t ht
      refine ⟨input_bound t ht.1, safe_level c t, ?_⟩
      unfold control path linear
      rw [actual_iff]
      have hh := (row t).mpr (by linarith [ht.2])
      constructor <;> linarith

theorem unbounded_horizon :
    PenaltyTrace (Ici 0) x u ∧
    (∀ t ≥ (0 : ℝ), 0 ≤ 2 * t ∧ Counterexamples.PACBFRatio.k
      (t, Counterexamples.PACBFRatio.path t) ∈ PACBF.inputs S Counterexamples.PACBFContact.A
        Counterexamples.PACBFContact.D
        (PACBF.value S Counterexamples.PACBFContact.A Counterexamples.PACBFContact.D)
        t (Counterexamples.PACBFRatio.path t) (2 * t)) ∧
    ¬ ∃ α β, ClassKOn α (Ici 0) ∧ ClassKOn β (Ici 0) ∧ RelaxationTrace (Ici 0) x u α β := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (u t) (Ici 0) t :=
    fun t _ ↦ (derivative t).hasDerivWithinAt
  refine ⟨(penalty_iff_positive (positive 0) hd
    (fun t _ ↦ (input_derivative t).continuousAt.continuousWithinAt)).mpr
      (fun t _ ↦ positive t), ?_, ?_⟩
  · intro t ht
    obtain ⟨hp, ha, _⟩ := Counterexamples.PACBFRatio.variable_weight t ht
    exact ⟨hp, ha⟩
  · rw [relaxation_iff_bounded_penalty hd (fun t _ ↦ (positive t).le)]
    rintro ⟨p, M, h⟩
    apply Counterexamples.PACBFRatio.no_bounded_gain_choice
      (Examples.SingleIntegrator.id_classKOn _)
    exact ⟨p, M, fun t ht ↦ ⟨(h t ht).1.1, (h t ht).1.2, (h t ht).2⟩⟩

/-- Starting in both chains suffices to exclude all full executions on
this fixed physical path, even if the auxiliary feedback observes x. -/
theorem no_fixed_solution {α β : ℝ → ℝ}
    (hα : ClassKOn α (Ici 0)) (hβ : ClassKOn β (Ici 0))
    (hc : IsRACBFWith A A (model α β) 0) (hs : Signs (model α β)) :
    ¬ ∃ (r : ℝ → ℝ) (f : ℝ × ℝ × ℝ → ℝ × ℝ),
      IsSolution ((joint A A).closedLoop f) (fun t ↦ (x t, r t)) ∧
      (x 0, r 0) ∈ safe A A (model α β) 0 ∧
      ∀ t ≥ (0 : ℝ), (f (t, x t, r t)).1 = u t ∧
        f (t, x t, r t) ∈ inputs A A (model α β) t (x t, r t) := by
  rintro ⟨r, f, hy, h₀, hf⟩
  let y := fun t ↦ (x t, r t)
  have hr : IsSolutionOn (A.closedLoop (auxFeedback f y)) r (Ici 0) :=
    solutionOn_augment_snd (S := A) (A := A) (Un := A.inputs) (hUn := A.closed_inputs)
      (R := ContinuousLinearMap.id ℝ ℝ) (J := 0) (T := Ici 0) (y := y) hy
  apply unbounded_horizon.2.2
  refine ⟨α, β, hα, hβ, fun t _ ↦ (derivative t).hasDerivWithinAt,
    r, fun t ↦ (f (t, x t, r t)).2, ?_⟩
  intro t ht
  have hder := hr t ht
  change HasDerivWithinAt r (0 + (f (t, x t, r t)).2) (Ici 0) t at hder
  rw [zero_add] at hder
  have hm := hc.mem_on (k := f) (y := y) hs
    (IsSolutionOn.mono (T := Ici 0) hy Icc_subset_Ici_self) h₀
    (fun s hst ↦ (hf s hst.1).2) t (right_mem_Icc.mpr ht)
  obtain ⟨hr₀, hxr, _⟩ := safe_outputs (D := model α β) Nat.one_pos hm
  refine ⟨hder, ⟨hr₀, hxr⟩, ?_⟩
  rw [← (hf t ht).1]
  exact (actual_iff α β t _ _ _ _).mp (hf t ht).2

/-- The gain may depend on the horizon. This also covers the singleton
prefix, where the threshold is zero but a class K slope must be positive. -/
theorem each_prefix {T : ℝ} (hT : 0 ≤ T) :
    PenaltyTrace (Icc 0 T) x u ∧
    ∃ c : ℝ, 0 < c ∧ 2 * T ≤ c ∧ IsRACBFWith A A (linear c) 0 ∧
      ∀ t ∈ Icc 0 T, u t ∈ S.inputs ∧ path t ∈ safe A A (linear c) t ∧
        control (t, path t) ∈ inputs A A (linear c) t (path t) := by
  obtain ⟨hp, hr⟩ := finite_comparison (d := T) (u := u) (positive 0)
    (fun t _ ↦ (derivative t).hasDerivWithinAt)
    (fun t _ ↦ (input_derivative t).continuousAt.continuousWithinAt)
  obtain ⟨c, hc, h⟩ := hr.mpr (fun t _ ↦ positive t)
  obtain ⟨cert, _, h₁, h₂⟩ := finite_threshold hT hc
  exact ⟨hp.mpr (fun t _ ↦ positive t), c, hc, h₁.mp h, cert, h₂.mpr (h₁.mp h)⟩

end

end Tests.AdaptiveTrajectory
