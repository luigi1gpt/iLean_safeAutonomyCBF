module

import ILeanSafeAutonomyCBF
import Examples.SingleIntegrator
import Mathlib.Tactic.NormNum

/-! # Finite-interval interfaces and classical recovery with a discontinuous control -/

open Set SafeAutonomyCBF SafeAutonomyCBF.SampledData

section

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : OCP E U ι} {D : P.CBFData}
  {τ : Schedule} {N : ℕ} {x : ℕ → ℝ → E} {u : ℕ → ℝ → U} {δ : ℕ → ℝ → ℝ}

example (h : D.PiecewiseFeasible τ N x u δ) (h₀ : 0 ≤ P.b P.initial)
    (hα : ∀ r : ℝ, r < 0 → D.α r ≤ 0) :
    P.PiecewiseFeasible τ N x u :=
  h.toOCP h₀ hα

example (h : D.PiecewiseFeasible τ N x u δ) (hm : P.MatchingVelocities τ N x u) :
    D.Feasible (τ.prefixStitch N x) (τ.prefixStitch N u) (τ.prefixStitch N δ) :=
  h.toClassical hm

-- A single piece has no internal switch, regardless of later traces.
example (h : P.PiecewiseFeasible τ 0 x u) :
    P.Feasible (τ.prefixStitch 0 x) (τ.prefixStitch 0 u) :=
  h.toClassical fun _ hi ↦ (Nat.not_lt_zero _ hi).elim

example (h : P.PiecewiseAdmissible τ N x u) :
    ContinuousOn (τ.prefixStitch N x) (Icc 0 P.T) ∧
    (∀ t ∈ Icc 0 P.T, τ.prefixStitch N u t ∈ P.sys.inputs) :=
  ⟨h.continuousOn, h.inputs_stitch⟩

example {F : ℝ × E → E} {y : ℝ → E} {a b c : ℝ}
    (hl : IsSolutionOn F y (Icc a b)) (hr : IsSolutionOn F y (Icc b c))
    (hab : a ≤ b) (hbc : b ≤ c) : IsSolutionOn F y (Icc a c) :=
  hl.union_Icc hr hab hbc

end

namespace VelocityMatch

open SafeAutonomyCBF.ControlAffineSystem Examples.SingleIntegrator

noncomputable section

-- The two commands differ, but the input gain annihilates their difference.
def P : OCP ℝ ℝ Unit where
  box := InputBox.scalar (-1) 1
  sys := { integrator with
    g := fun _ ↦ 0
    gain_lip := (LipschitzWith.const _).locallyLipschitz
    inputs := (InputBox.scalar (-1) 1).inputs
    closed_inputs := (InputBox.scalar (-1) 1).isClosed_inputs }
  inputs_eq := rfl
  T := 2
  T_pos := zero_lt_two
  initial := 0
  target := 0
  b := id
  smooth := contDiff_id
  running := id
  increasing := strictMono_id.strictMonoOn _
  weight := 1
  weight_nonneg := zero_le_one

def D : P.CBFData where
  α := id
  classK := Or.inr (id_classKOn _)
  ε := 1
  ε_pos := zero_lt_one
  form := ContinuousLinearMap.mul ℝ ℝ
  pos := fun _ h ↦ mul_self_pos.mpr h

def τ := Schedule.periodic 0 1 zero_lt_one
def u (i : ℕ) (_ : ℝ) : ℝ := if i = 0 then -1 else 1
def δ (i : ℕ) (_ : ℝ) : ℝ := if i = 0 then 3 else 0

theorem pieces : D.PiecewiseFeasible τ 1 0 u δ := by
  refine ⟨⟨by simp [τ, Schedule.periodic], by norm_num [τ, Schedule.periodic, P],
    rfl, fun _ _ ↦ rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro i _ t _
    simpa [P, closedLoop, integrator] using!
      (hasDerivWithinAt_const (x := t) (s := Icc (τ.tick i) (τ.tick (i + 1))) (0 : ℝ))
  · intro i _ t _
    change u i t ∈ (InputBox.scalar (-1) 1).inputs
    cases i <;> norm_num [InputBox.mem_scalar, u]
  · intro i _ t _
    simp [P, D, cbfValue, lieF, lieG, integrator]
  · intro i _ t _
    have hz : D.V 0 = 0 := D.V_eq_zero_iff.mpr rfl
    change P.sys.clfValue D.V D.ε 0 (u i t) ≤ δ i t
    simp only [clfValue, hz, mul_zero, add_zero]
    cases i <;> norm_num [P, integrator, lieF, lieG, δ]

theorem matched : P.MatchingVelocities τ 1 0 u := by
  intro i _
  simp [closedLoop, P]

theorem classical_despite_jump :
    u 0 1 ≠ u 1 1 ∧ τ.prefixStitch 1 u 1 = 1 ∧ τ.prefixStitch 1 δ 1 = 0 ∧
    P.Feasible (τ.prefixStitch 1 0) (τ.prefixStitch 1 u) ∧
    D.Feasible (τ.prefixStitch 1 0) (τ.prefixStitch 1 u) (τ.prefixStitch 1 δ) := by
  have hs : (1 : ℝ) ∈ Ico (τ.tick 1) (τ.tick (1 + 1)) := by norm_num [τ, Schedule.periodic]
  rw [τ.prefixStitch_eq (x := u) le_rfl hs, τ.prefixStitch_eq (x := δ) le_rfl hs]
  exact ⟨by norm_num [u], rfl, rfl,
    (pieces.toOCP le_rfl (fun _ hr ↦ hr.le)).toClassical matched, pieces.toClassical matched⟩

end

end VelocityMatch
