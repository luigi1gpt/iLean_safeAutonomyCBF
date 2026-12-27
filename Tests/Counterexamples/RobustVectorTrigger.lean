module

import all Tests.Counterexamples.VectorTrigger
import ILeanSafeAutonomyCBF.EventDriven.Envelope
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 147. A robust row with a missed event

The nonlinear plant agrees with the earlier trajectory at the held command 1.
At command 2 it also admits a global safety certificate for the first coordinate.
The literal vector trigger still waits until time 2 on this single hold.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven
open Counterexamples.VectorTrigger

namespace Counterexamples.RobustVectorTrigger

noncomputable section

def plant : ControlAffineSystem State ℝ where
  f z := (-2 * z.2 - z.2 ^ 2, 0)
  g z := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 + z.2 ^ 2, 1)
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := by
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    fun_prop
  gain_lip := by
    have h : ContDiff ℝ 1 (fun z : State ↦ (1 + z.2 ^ 2, (1 : ℝ))) := by fun_prop
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ State (ContinuousLinearMap.id ℝ ℝ)
    exact (L.contDiff.comp h).locallyLipschitz

def model : ControlAffineSystem State ℝ where
  f _ := 0
  g _ := (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  inputs := Icc (-2) 2
  closed_inputs := isClosed_Icc
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

theorem plant_field (z : State) (u : ℝ) :
    field plant z u = (u - 2 * z.2 + (u - 1) * z.2 ^ 2, u) := by
  apply Prod.ext
  · change -2 * z.2 - z.2 ^ 2 + u * (1 + z.2 ^ 2) = _
    dsimp
    ring
  · change 0 + u * 1 = u
    ring

theorem model_field (z : State) (u : ℝ) : field model z u = (u, u) := zero_add _

theorem plant_degree (i : Bool) : plant.HasRelativeDegreeOn (coord i) univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩
  intro z _ h
  rw [lieG, (coord i).hasFDerivAt.fderiv] at h
  have hu := DFunLike.congr_fun h 1
  cases i
  · change 1 * (1 + z.2 ^ 2) = 0 at hu
    nlinarith [sq_nonneg z.2]
  · change (1 : ℝ) * 1 = 0 at hu
    norm_num at hu

theorem both_coordinates :
    CoordinatesMatch (field plant) model coord univ univ (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, coordinates.1.basis,
    fun i ↦ hasInputDegreeOn_field_iff.mpr (plant_degree i)⟩, ?_⟩
  intro i
  refine hasRelativeDegreeOn_one_iff.mpr
    ⟨univ_nonempty, fun z _ ↦ (coord i).differentiableAt, ?_⟩
  intro z _ h
  rw [lieG, (coord i).hasFDerivAt.fderiv] at h
  have hu := DFunLike.congr_fun h 1
  cases i <;> exact one_ne_zero hu

theorem both_output : MatchesOutput (field plant) model Prod.fst univ univ 1 :=
  both_coordinates.output false

/-- Check the actual order-one certificate, including the uniform relative degree. -/
theorem certificate (S : ControlAffineSystem State ℝ)
    (hd : S.HasRelativeDegreeOn (coord false) univ 1)
    (hu : (2 : ℝ) ∈ S.inputs) (hf : ∀ z, 0 ≤ (field S z 2).1) :
    S.IsHOCBFWith (Prod.fst ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  have hk : ClassKOn id (Ici (0 : ℝ)) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  apply isHOCBFWith_of_inputs
  · refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have he : Prod.snd '' (Ici (0 : ℝ) ×ˢ (univ : Set State)) = univ :=
        eq_univ_of_forall fun z ↦ ⟨(0, z), ⟨le_rfl, mem_univ _⟩, rfl⟩
      rw [he]
      exact hd
    · intro t _ z
      exact (contDiff_fst.comp contDiff_snd).contDiffAt
    · exact fun _ _ ↦ Or.inr ⟨hk, differentiableOn_id⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      change DifferentiableAt ℝ (Prod.fst ∘ Prod.snd) (t, z)
      exact differentiableAt_fst.comp _ differentiableAt_snd
    · intro i hi
      omega
    · exact fun _ _ _ ↦ rfl
  · intro t _ z hz
    refine ⟨2, ?_⟩
    rw [hocbfInputs_one_autonomous]
    refine ⟨hu, ?_⟩
    change 0 ≤ S.lieF (coord false) z + S.lieG (coord false) z 2 + z.1
    rw [lieF, lieG, (coord false).hasFDerivAt.fderiv]
    exact add_nonneg (hf z) (hz 0 Nat.one_pos)

theorem plant_hocbf : plant.IsHOCBFWith (Prod.fst ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply certificate plant (plant_degree false) (by change (2 : ℝ) ∈ Icc (-2) 2; norm_num)
  intro z
  rw [plant_field]
  dsimp
  nlinarith [sq_nonneg (z.2 - 1)]

theorem model_hocbf : model.IsHOCBFWith (Prod.fst ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  apply certificate model (both_coordinates.2 false) (by change (2 : ℝ) ∈ Icc (-2) 2; norm_num)
  intro z
  rw [model_field]
  norm_num

theorem plant_deriv (t : ℝ) : HasDerivAt x (field plant (x t) 1) t := by
  rw [show field plant (x t) 1 = field (system 2) (x t) 1 by
    rw [plant_field]
    change (1 - 2 * t + (1 - 1) * t ^ 2, (1 : ℝ)) = (-2 * t + 1, (0 : ℝ) + 1)
    apply Prod.ext <;> dsimp <;> ring]
  exact dx t

theorem model_deriv (t : ℝ) : HasDerivAt y (field model (y t) 1) t := by
  rw [model_field]
  exact (hasDerivAt_id' t).prodMk (hasDerivAt_id' t)

theorem joint_run : IsJointRunOn (field plant) model (fun _ ↦ 1) x y (Ici 0) :=
  ⟨fun _ _ ↦ by change (1 : ℝ) ∈ Icc (-2) 2; norm_num,
    fun t _ ↦ (plant_deriv t).hasDerivWithinAt, fun t _ ↦ (model_deriv t).hasDerivWithinAt⟩

theorem actual_monitor :
    observe coord (field plant) model x y 1 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) = M := by
  have he : (fun t i ↦ coord i (errorRate (field plant) model (x t) (y t) 1)) =
      (fun t i ↦ coord i (deriv (fun s ↦ x s - y s) t)) := by
    funext t i
    rw [((plant_deriv t).fun_sub (model_deriv t)).deriv]
    rfl
  unfold observe M
  rw [he]
  rfl

/-- (7.12)–(7.15) use the safe part of the box centered at the actual reset. -/
def C : Cell State Bool := ⟨coord, univ, y 0, M.w, M.v, M.s, coord false⟩

def R : Envelope Unit := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩

/-- The same point realizes every extremum, so no loss from splitting the
minimizations is needed for this counterexample. -/
theorem tight : Exact C model id (fun _ ↦ 1) R := by
  let p : State × State × State := (0, 0, (-1, 0))
  have hp : p ∈ C.points := by
    refine ⟨⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
    · rintro (_ | _) <;> norm_num [C, p, y, M, coord]
    · rintro (_ | _) <;> norm_num [C, p, M, coord]
    · norm_num [C, p, coord]
    · rintro (_ | _) <;> norm_num [C, p, M, coord]
  have hf (q : State × State × State) : C.drift model q = 0 := by
    change fderiv ℝ C.b _ (0 : State) = _
    exact map_zero _
  have hn (q : State × State × State) : C.noise q = q.2.2.1 := by
    unfold Cell.noise
    rw [show C.b = coord false from rfl, (coord false).hasFDerivAt.fderiv]
    rfl
  have hg (q : State × State × State) : C.col model 1 q = 1 := by
    unfold Cell.col
    rw [show C.b = coord false from rfl, (coord false).hasFDerivAt.fderiv]
    rfl
  refine ⟨⟨⟨p, hp, hf p⟩, ?_⟩, ⟨⟨p, hp, ?_⟩, ?_⟩, ⟨⟨p, hp, hn p⟩, ?_⟩,
    fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩, fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · norm_num [Cell.comparison, C, p, coord, R]
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.1
  · rintro _ ⟨q, hq, rfl⟩
    rw [hn]
    exact (abs_le.mp (hq.2.2.2 false)).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).le

theorem row_value (u : ℝ) : R.row (fun _ ↦ u) = u - 1 := by
  simp [R, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

/-- Among the box inputs satisfying (7.16), holding 1 minimizes squared effort. -/
theorem minimum_effort :
    (1 : ℝ) ∈ model.inputs ∧ R.row (fun _ ↦ 1) = 0 ∧
    ∀ u ∈ Icc (-2 : ℝ) 2, 0 ≤ R.row (fun _ ↦ u) → 1 ^ 2 ≤ u ^ 2 := by
  refine ⟨joint_run.admissible 0 le_rfl, (row_value _).trans (sub_self _), ?_⟩
  intro u _ hu
  rw [row_value] at hu
  exact pow_le_pow_left₀ zero_le_one (sub_nonneg.mp hu) _

/-- At the second zero of the output the velocity error alone is out of bounds,
and the actual CBF expression (7.6) has become strictly negative. -/
theorem boundary_exit :
    (x 1).1 = 0 ∧ y 1 ∈ modelBox C.c C.X C.center C.s ∧
    (∀ i, |M.e 1 i| ≤ M.w i) ∧ M.de 1 false = -2 ∧
    modelCBFValue model C.b id (y 1) (stateError x y 1)
      (errorRate (field plant) model (x 1) (y 1) 1) 1 = -1 := by
  refine ⟨by norm_num [x], ⟨mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · rintro (_ | _) <;> norm_num [C, M, coord, y]
  · rintro (_ | _) <;> norm_num [M, coord, x, y]
  · rw [(traces 1).2.2.1, mul_one]
  · rw [stateError, modelCBFValue_errorRate, rate, plant_field, show C.b = coord false from rfl,
      (coord false).hasFDerivAt.fderiv]
    norm_num [coord, x]

/-- A single held command, even the minimum-effort feasible choice, violates
safety under simultaneous vector triggering. Stopping at the first component
hit uses only the safe prefix. No trajectory after an earlier re-solve is asserted. -/
theorem counterexample147 :
    plant.inputs = model.inputs ∧
    CoordinatesMatch (field plant) model coord univ univ (fun _ ↦ 1) ∧
    MatchesOutput (field plant) model C.b univ univ 1 ∧
    plant.IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 ∧
    model.IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 ∧
    IsJointRunOn (field plant) model (fun _ ↦ 1) x y (Ici 0) ∧
    x 0 = 0 ∧ y 0 = 0 ∧ C.b (x 0) = 0 ∧
    observe C.c (field plant) model x y 1 0 C.w C.v C.s = M ∧ M.Inside 0 ∧
    Exact C model id (fun _ ↦ 1) R ∧
    (1 : ℝ) ∈ model.inputs ∧ R.row (fun _ ↦ 1) = 0 ∧
    (∀ u ∈ Icc (-2 : ℝ) 2, 0 ≤ R.row (fun _ ↦ u) → 1 ^ 2 ≤ u ^ 2) ∧
    FirstAfter M.Hit 0 (1 / 2) ∧ FirstAfter M.VectorHit 0 2 ∧
    (∀ t ≥ 0, M.Within t ↔ t ≤ 1 / 2) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ C.b (x t)) ∧
    (∀ t ∈ Ioo (1 : ℝ) 2, C.b (x t) < 0 ∧ 0 < C.b (y t)) := by
  refine ⟨rfl, both_coordinates, both_output, plant_hocbf, model_hocbf, joint_run,
    initial.1, initial.2.1, by norm_num [C, coord, x], actual_monitor, initial.2.2, tight,
    minimum_effort.1, minimum_effort.2.1, minimum_effort.2.2, first_component, first_vector,
    fun _ ht ↦ within_iff ht, ?_, ?_⟩
  · intro t ht
    exact (safe_iff ht.1).mpr (ht.2.trans (by norm_num))
  · intro t ht
    have ht0 := zero_lt_one.trans ht.1
    exact ⟨lt_of_not_ge fun h ↦ ht.1.not_ge ((safe_iff ht0.le).mp h), ht0⟩

end

end Counterexamples.RobustVectorTrigger
