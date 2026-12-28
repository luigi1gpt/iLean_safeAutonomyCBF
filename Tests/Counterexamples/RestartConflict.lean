module

import ILeanSafeAutonomyCBF.EventDriven.Program
import ILeanSafeAutonomyCBF.HOCBF.Book
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Counterexample 152. A frozen optimum that cannot restart

The scalar model and plant have opposite input directions. Synchronization
and the old zero innovation are exact. Every command passing (7.16)
immediately violates even the closed error-rate bound. Continuing to wait for
an equality in (7.18) loses safety strictly before the first scalar contact.
-/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem
open SafeAutonomyCBF.ModelMatching SafeAutonomyCBF.EventDriven

namespace Counterexamples.RestartConflict

noncomputable section

def system (g : ℝ →L[ℝ] ℝ) : ControlAffineSystem ℝ ℝ where
  f _ := 0
  g _ := g
  inputs := (InputBox.scalar (-2) 2).inputs
  closed_inputs := InputBox.isClosed_inputs _
  drift_lip := (LipschitzWith.const _).locallyLipschitz
  gain_lip := (LipschitzWith.const _).locallyLipschitz

def plant := system (-(ContinuousLinearMap.id ℝ ℝ))
def model := system (ContinuousLinearMap.id ℝ ℝ)

def C : Cell ℝ Unit where
  c _ := ContinuousLinearMap.id ℝ ℝ
  X := univ
  center := 0
  w _ := 1
  v _ := 1
  s _ := 1
  b := id

def R : Envelope Unit := ⟨0, 0, -1, fun _ ↦ 1, fun _ ↦ 1⟩

def Q : Program ℝ ℝ Unit where
  model := model
  y := C.center
  target := 0
  ε := 1
  ε_pos := one_pos
  box := InputBox.scalar (-2) 2
  inputs_eq := rfl
  dir _ := 1
  R := R
  ordered _ := le_rfl
  p := 1
  p_pos := one_pos

theorem degree (g : ℝ →L[ℝ] ℝ) (hg : g 1 ≠ 0) :
    (system g).HasRelativeDegreeOn id univ 1 := by
  refine hasRelativeDegreeOn_one_iff.mpr ⟨univ_nonempty, fun _ _ ↦ differentiableAt_id, ?_⟩
  intro z _ he
  rw [lieG, fderiv_id] at he
  exact hg (DFunLike.congr_fun he 1)

theorem coordinates : CoordinatesMatch (field plant) model C.c univ univ (fun _ ↦ 1) := by
  refine ⟨⟨inferInstance, inferInstance, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun _ _ h ↦ congrFun h ()
  · exact fun f ↦ ⟨f (), funext fun i ↦ by cases i; rfl⟩
  · intro _
    exact hasInputDegreeOn_field_iff.mpr (degree _ (by simp))
  · exact fun _ ↦ degree _ one_ne_zero

theorem matched : MatchesOutput (field plant) model C.b univ univ 1 :=
  coordinates.output ()

/-- Each system separately admits the zero input at every safe point. -/
theorem certificate (g : ℝ →L[ℝ] ℝ) (hg : g 1 ≠ 0) :
    (system g).IsHOCBFWith (id ∘ Prod.snd) (fun _ ↦ id) 1 0 := by
  have hk : ClassKOn id (Ici (0 : ℝ)) :=
    ⟨⟨1, LipschitzWith.id.lipschitzOnWith⟩, strictMono_id.strictMonoOn _, rfl⟩
  apply isHOCBFWith_of_inputs
  · refine ⟨hasTimeRelativeDegreeOn_autonomous_iff.mpr ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have he : Prod.snd '' (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) = univ :=
        eq_univ_of_forall fun z ↦ ⟨(0, z), ⟨le_rfl, mem_univ _⟩, rfl⟩
      rw [he]
      exact degree _ hg
    · exact fun _ _ _ ↦ contDiff_snd.contDiffAt
    · exact fun _ _ ↦ Or.inr ⟨hk, differentiableOn_id⟩
    · intro i hi t _ z
      obtain rfl : i = 0 := by omega
      exact differentiableAt_snd
    · intro i hi
      omega
    · exact fun _ _ _ ↦ rfl
  · intro t _ z hz
    refine ⟨0, ?_⟩
    rw [hocbfInputs_one_autonomous]
    refine ⟨by norm_num [system], ?_⟩
    change 0 ≤ (system g).lieF id z + (system g).lieG id z 0 + z
    rw [lieF, map_zero, show (system g).f z = 0 from rfl, map_zero, zero_add, zero_add]
    exact hz 0 Nat.one_pos

/-- All extrema in (7.12)–(7.15) occur at one point in the safe search box. -/
theorem tight : Exact C model id (fun _ ↦ 1) R := by
  let p : ℝ × ℝ × ℝ := (0, 0, -1)
  have hp : p ∈ C.points := by norm_num [Cell.points, C, p, modelBox]
  have hf (q : ℝ × ℝ × ℝ) : C.drift model q = 0 :=
    map_zero (fderiv ℝ id (q.1 + q.2.1))
  have hn (q : ℝ × ℝ × ℝ) : C.noise q = q.2.2 := by simp [Cell.noise, C, fderiv_id]
  have hg (q : ℝ × ℝ × ℝ) : C.col model 1 q = 1 := by
    simp [Cell.col, C, model, system, fderiv_id]
  refine ⟨⟨⟨p, hp, hf p⟩, ?_⟩, ⟨⟨p, hp, ?_⟩, ?_⟩, ⟨⟨p, hp, hn p⟩, ?_⟩,
    fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩, fun _ ↦ ⟨⟨p, hp, hg p⟩, ?_⟩⟩
  · rintro _ ⟨q, _, rfl⟩
    exact (hf q).ge
  · exact zero_add _
  · rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2.1
  · rintro _ ⟨q, hq, rfl⟩
    rw [hn]
    exact (abs_le.mp (hq.2.2.2 ())).1
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).ge
  · rintro _ ⟨q, _, rfl⟩
    exact (hg q).le

theorem physical (u : Unit → ℝ) : command Q.dir u = u () := by
  simp [command, Q, smul_eq_mul]

theorem row (u : Unit → ℝ) : R.row u = u () - 1 := by
  simp [R, Envelope.row, Robust.robustRow, Robust.signedTerm]
  ring

theorem hard_iff (u : Unit → ℝ) : u ∈ Q.point.hard ↔ 1 ≤ u () ∧ u () ≤ 2 := by
  change (command Q.dir u ∈ (InputBox.scalar (-2) 2).inputs ∧ 0 ≤ R.row u) ↔ _
  rw [physical, InputBox.mem_scalar, row, sub_nonneg]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨le_trans (by norm_num) h.1, h.2⟩, h.1⟩⟩

theorem feasible : Q.point.Feasible (fun _ ↦ 1, 0) := by
  refine ⟨(hard_iff _).mpr ⟨le_rfl, by norm_num⟩, ?_⟩
  norm_num [Program.point, Q, C, model, system, clfValue, lieF, lieG, command]

theorem cost (u : Unit → ℝ) (δ : ℝ) : Q.point.cost (u, δ) = u () ^ 2 + δ ^ 2 := by
  change ‖command Q.dir u‖ ^ 2 + 1 * δ ^ 2 = _
  rw [physical, Real.norm_eq_abs, sq_abs, one_mul]

theorem optimum : Q.point.IsOptimal (fun _ ↦ 1, 0) := by
  refine ⟨feasible, ?_⟩
  rintro ⟨u, δ⟩ hu
  rw [cost, cost]
  nlinarith [((hard_iff u).mp hu.1).1, sq_nonneg δ]

theorem unique (z : (Unit → ℝ) × ℝ) : Q.point.IsOptimal z ↔ z = (fun _ ↦ 1, 0) := by
  refine ⟨?_, fun h ↦ h.symm ▸ optimum⟩
  obtain ⟨u, δ⟩ := z
  intro h
  have hcost := h.2 _ feasible
  rw [cost, cost] at hcost
  have hu := ((hard_iff u).mp h.1.1).1
  have hu' : u () = 1 := by nlinarith [sq_nonneg δ]
  have hδ : δ = 0 := by nlinarith
  exact Prod.ext (funext fun i ↦ by cases i; exact hu') hδ

theorem mismatch (u : ℝ) : errorRate (field plant) model 0 0 u = -2 * u := by
  simp [errorRate, field, plant, model, system]
  ring

/-- Even the weaker closed rate bound rejects every hard-feasible input. -/
theorem outside (u : Unit → ℝ) (hu : u ∈ Q.point.hard) :
    C.v () < |C.c () (errorRate (field plant) model 0 0 (command Q.dir u))| := by
  rw [physical, mismatch]
  change 1 < |(-2 : ℝ) * u ()|
  exact lt_of_lt_of_le (by linarith [((hard_iff u).mp hu).1]) (neg_le_abs _)

theorem restart_iff (u : ℝ) :
    |errorRate (field plant) model 0 0 u| < 1 ↔ u ∈ Ioo (-(1/2)) (1/2) := by
  rw [mismatch, abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem reset (k : ℕ) : IsModelReset model model 0 0 0 (driftSum (fun _ ↦ 0) k) := by
  refine ⟨rfl, ?_⟩
  simp [driftSum]

def x (t : ℝ) : ℝ := -t
def y (t : ℝ) : ℝ := t
def M := observe C.c (field plant) model x y 1 0 C.w C.v C.s

theorem joint_run : IsJointRunOn (field plant) model (fun _ ↦ 1) x y (Ici 0) := by
  refine ⟨fun _ _ ↦ by norm_num [model, system], ?_, ?_⟩
  · intro t _
    change HasDerivWithinAt x ((0 : ℝ) + -1) _ t
    rw [zero_add]
    exact (hasDerivAt_id' t).neg.hasDerivWithinAt
  · intro t _
    change HasDerivWithinAt y ((0 : ℝ) + 1) _ t
    rw [zero_add]
    exact (hasDerivAt_id' t).hasDerivWithinAt

theorem values (t : ℝ) :
    M.e t () = -2 * t ∧ M.de t () = -2 ∧ M.shift t () = t := by
  simp [M, C, observe, stateError, errorRate, field, plant, model, system, x, y]
  constructor <;> ring

theorem never_within (t : ℝ) : ¬ M.Within t := by
  intro h
  have h' := h.2.1 ()
  rw [(values t).2.1] at h'
  change |(-2 : ℝ)| ≤ 1 at h'
  norm_num at h'

theorem first : FirstAfter M.Hit 0 (1/2) := by
  refine ⟨by norm_num, Or.inl ⟨(), ?_⟩, ?_⟩
  · rw [(values _).1]
    change |(-2 : ℝ) * (1/2)| = 1
    norm_num
  intro t ht
  obtain ⟨he, hd, hs⟩ := values t
  rintro (⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩)
  · rw [he, abs_of_neg (mul_neg_of_neg_of_pos (by norm_num) ht.1)] at h
    change -((-2 : ℝ) * t) = 1 at h
    linarith [ht.2]
  · rw [hd] at h
    change |(-2 : ℝ)| = 1 at h
    norm_num at h
  · rw [hs, abs_of_pos ht.1] at h
    change t = 1 at h
    linarith [ht.2]

/-- The conflict precedes contact, even in dimension one where vector
equality and individual face equality coincide. -/
theorem counterexample152 :
    plant.inputs = model.inputs ∧
    CoordinatesMatch (field plant) model C.c univ univ (fun _ ↦ 1) ∧
    MatchesOutput (field plant) model C.b univ univ 1 ∧
    plant.IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 ∧
    model.IsHOCBFWith (C.b ∘ Prod.snd) (fun _ ↦ id) 1 0 ∧
    plant.IsCBFWith C.b id ∧ model.IsCBFWith C.b id ∧
    errorRate (field plant) model 0 0 0 = 0 ∧
    (∀ k, IsModelReset model model 0 0 0 (driftSum (fun _ ↦ 0) k)) ∧
    Exact C model id Q.dir Q.R ∧
    (∀ z, Q.point.IsOptimal z ↔ z = (fun _ ↦ 1, 0)) ∧
    (∀ u ∈ Q.point.hard,
      C.v () < |C.c () (errorRate (field plant) model 0 0 (command Q.dir u))|) ∧
    IsJointRunOn (field plant) model (fun _ ↦ 1) x y (Ici 0) ∧
    x 0 = 0 ∧ y 0 = 0 ∧ C.b (x 0) = 0 ∧
    (∀ t, M.de t () = -2 ∧ ¬ M.Within t) ∧
    FirstAfter M.Hit 0 (1/2) ∧ FirstAfter M.VectorHit 0 (1/2) ∧
    ∀ t ∈ Ioo (0 : ℝ) (1/2), C.b (x t) < 0 ∧ 0 < C.b (y t) := by
  have hp := certificate (-(ContinuousLinearMap.id ℝ ℝ)) (by simp)
  have hm := certificate (ContinuousLinearMap.id ℝ ℝ) one_ne_zero
  refine ⟨rfl, coordinates, matched, hp, hm, hp.toCBFWith, hm.toCBFWith,
    by rw [mismatch, mul_zero], reset, tight, unique, outside, joint_run, neg_zero, rfl,
    neg_zero, fun t ↦ ⟨(values t).2.1, never_within t⟩, first, ?_,
    fun _ ht ↦ ⟨neg_neg_of_pos ht.1, ht.1⟩⟩
  refine ⟨first.1, Or.inl ?_, fun t ht h ↦ first.2.2 t ht h.hit⟩
  rintro ⟨⟩
  rw [(values _).1]
  change |(-2 : ℝ) * (1/2)| = 1
  norm_num

end

end Counterexamples.RestartConflict
