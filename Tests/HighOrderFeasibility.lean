module

import ILeanSafeAutonomyCBF
import all Tests.Counterexamples.HighOrderDegree
import all Tests.Counterexamples.HighOrderPlant
import all Tests.Counterexamples.HighOrderCandidate
import all Tests.HighOrderControl
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Both branches of (4.27) on the systems of counterexamples 64 and 65 -/

open Set SafeAutonomyCBF SafeAutonomyCBF.ControlAffineSystem

noncomputable section

namespace Counterexamples.HighOrderDegree

theorem direct (z : State) (u : ℝ) :
    S.highFeasibilityResidual b gains 1 (-1) id z u = 1 + u := by
  change S.cbfValue B id z u - S.cbfValue first (gains 1) z u = _
  rw [constant, reduced]
  simp [cbfValue, lieF, lieG]

example : S.IsCandidateOn first (gains 1) (-1) id univ (fun _ u ↦ 1 + u) := by
  refine ⟨fun z _ u ↦ (direct z u).symm, Or.inl fun _ _ ↦ ⟨0, 1, ?_⟩⟩
  norm_num

example (z : State) (u : ℝ) :
    u ∈ (S.residualRow (S.autonomousPsi b gains 1) (gains 1) (-1) id z).inputs ↔ -1 ≤ u := by
  rw [mem_highResidualRow_iff, direct]
  constructor <;> intro h <;> linarith

end Counterexamples.HighOrderDegree

open HighOrderPlant HighOrderCandidate HighOrderControlTests

namespace HighOrderFeasibilityTests

def problem (z : State) : OCP State ℝ Unit where
  sys := S
  box := InputBox.scalar (-1) 1
  inputs_eq := by ext u; exact InputBox.mem_scalar.symm
  T := 1
  T_pos := one_pos
  initial := z
  target := initial
  running := fun r ↦ r ^ 2
  increasing := fun _ ha _ hb hab ↦ (sq_lt_sq₀ ha hb).mpr hab
  weight := 1
  weight_nonneg := zero_le_one
  b := b
  smooth := contDiff_fst

def data (z : State) : (problem z).CBFData where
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
    · have hh : e.2 ≠ 0 := fun h₂ ↦ he (Prod.ext h h₂)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hh)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

def rows (z : State) (_ : Unit) : AffineConstraint ℝ := S.cbfRow φ id z

/-- A joint equilibrium actually minimizes (4.27) for this choice of target. -/
theorem optimum :
    (data initial).HighOptimal α 1 rows (fun _ ↦ initial) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ rfl, ⟨⟨rfl, rest, fun _ _ ↦ zero⟩, fun t ht ↦
    (equilibrium.2 t ht.1).2.1, fun t ht _ ↦ mem_cbfRow_iff.mpr
      (equilibrium.2 t ht.1).2.2.2.2, ?_⟩, intervalIntegrable_const, ?_⟩
  · intro _ _
    change S.clfValue (data initial).V 1 initial 0 ≤ 0
    have hf : S.f initial = 0 := by ext <;> norm_num [S, initial]
    simp [clfValue, lieF, OCP.CBFData.V, problem, hf]
  · intro _ v η _ _
    have hz : (data initial).cost (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
      simp [OCP.CBFData.cost, problem]
    rw [hz]
    exact intervalIntegral.integral_nonneg (problem initial).T_pos.le fun t _ ↦
      add_nonneg (sq_nonneg ‖v t‖) (mul_nonneg (problem initial).weight_nonneg (sq_nonneg (η t)))

example : (problem initial).Feasible (fun _ ↦ initial) (fun _ ↦ 0) :=
  (optimum.2.1.safe (chain 0) start.2.1 gain_sign).1

example : ((data initial).highPointwise α 1 rows initial).Feasible (0, 0) :=
  optimum.2.1.pointwise (left_mem_Icc.mpr (problem initial).T_pos.le)

example : ((data initial).highPointwise α 1 rows initial).IsQuadraticProgram
    ((Unit × Bool) ⊕ Option (Option Unit)) :=
  OCP.CBFData.highPointwise_isQP α 1 (data initial) rows initial

example : ∃ δ, (data initial).HighFeasible α 1 rows extreme (fun _ ↦ -1) δ :=
  OCP.CBFData.exists_highSlack_of_candidate (D := data initial)
    candidate highCorner extreme_start extreme_solution (fun _ _ ↦ mem_univ _)
    initialB initialφ (fun _ _ ↦ smooth.differentiable_one _) sign gain

/-- No solution of (4.27), even with arbitrary slack, can start at this state. -/
theorem restart :
    ¬ ((data (path τ)).highPointwise α 1 rows (path τ)).IsFeasible ∧
    ¬ ∃ z u δ, (data (path τ)).HighFeasible α 1 rows z u δ := by
  have h : ¬ ((data (path τ)).highPointwise α 1 rows (path τ)).IsFeasible := by
    rw [OCP.CBFData.highPointwise_isFeasible_iff _ _ _ _ τ]
    rintro ⟨u, hu, _⟩
    exact lost.2.1 ⟨u, hu⟩
  refine ⟨h, ?_⟩
  rintro ⟨z, u, δ, hf⟩
  have he : z 0 = path τ := hf.start
  have hp := hf.pointwise (left_mem_Icc.mpr (problem (path τ)).T_pos.le)
  rw [he] at hp
  exact h ⟨_, hp⟩

/-- One feedback works at every state in the feasible halfspace. -/
theorem joint (t : ℝ) (z : State) (hz : 0 ≤ B z) :
    (-1 : ℝ) ∈ S.safeInputs B αf z ∧
    (-1 : ℝ) ∈ S.hocbfInputs (b ∘ Prod.snd) α 2 (t, z) ∧
    ∀ i, (-1 : ℝ) ∈ (rows z i).inputs := by
  change 0 ≤ z.2 + 1 at hz
  refine ⟨⟨corner.1, ?_⟩, ⟨corner.1, ?_⟩, fun _ ↦ mem_cbfRow_iff.mpr ?_⟩
  · rw [feasibility_row]; linarith
  · rw [value, sub_neg_eq_add]; exact hz
  · rw [candidate_row]; linarith

theorem compatible (A : Set State) :
    IsConflictFreeOn (A ∩ safeSet (S.highFeasibilityBarrier b α 1 (-1)))
      (fun z ↦ S.hocbfInputs (b ∘ Prod.snd) α 2 (0, z))
      (fun z i ↦ (rows z i).inputs) := by
  rw [level, isConflictFreeOn_iff]
  exact fun z hz ↦ ⟨-1, (joint 0 z hz.2).2⟩

example : ∀ _ ∈ Icc 0 (problem initial).T,
    ((data initial).highPointwise α 1 rows initial).IsFeasible :=
  OCP.CBFData.highPointwise_on_of_highBarrier (D := data initial) (y := fun _ ↦ initial)
    highCorner rest (fun _ _ ↦ mem_univ _) initialInput smooth sign
    (by erw [level]; exact fun t ht ↦ (equilibrium.2 t ht.1).2.2.1.2)
    (compatible X)

/-- An actual one-second hold certifies the equilibrium self-loop. -/
example : IsFeasibilityConstraintOn {initial}
    (fun z ↦ ((data initial).highPointwise α 1 rows z).IsFeasible)
    Eq (S.highFeasibilityBarrier b α 1 (-1)) := by
  refine OCP.CBFData.highPointwise_successor_of_holds (D := data initial)
    ⟨corner.1, fun z _ ↦ highCorner.2 z (mem_univ _)⟩ smooth sign
    (compatible {initial}) (fun z _ _ ↦ ⟨z, rfl⟩) ?_
  rintro z hz _ _ rfl
  rw [mem_singleton_iff] at hz
  subst z
  erw [level]
  exact ⟨1, one_pos, 0, zero, fun _ ↦ initial, rfl, rfl, rest, fun t ht ↦
    ⟨mem_singleton _, (equilibrium.2 t ht.1).2.2.1.2⟩⟩

/-- Construct the solution for every starting state, including those outside B ≥ 0. -/
theorem complete : IsForwardComplete (S.closedLoop fun _ ↦ -1) := by
  intro z
  refine ⟨fun t ↦ (6 * t + (6 * z.2 - 36) + (z.1 - 6 * z.2 + 36) * r t, z.2 + t), ?_, ?_⟩
  · intro t _
    have hr : HasDerivAt r (r t * (-1 / 6)) t :=
      ((hasDerivAt_id' t).neg.div_const 6).exp
    have hx := (((hasDerivAt_id' t).const_mul 6).add_const (6 * z.2 - 36)).add
      (hr.const_mul (z.1 - 6 * z.2 + 36))
    rw [dynamics]
    convert! (hx.prodMk ((hasDerivAt_id' t).const_add z.2)).hasDerivWithinAt using 1
    ext <;> dsimp <;> ring
  · ext <;> simp [r]

example : ∃ y u δ, (data initial).HighFeasible α 1 rows y u δ :=
  OCP.CBFData.exists_highFeasible_of_common_feedback (D := data initial)
    barrier_certificate (by erw [start.2.2.1]; norm_num)
    (LipschitzWith.const _).locallyLipschitz complete (fun t _ z hz ↦ joint t z hz)

example (y : ℝ → State) (u δ : ℝ → ℝ) :
    (data initial).HighFeasible (fun _ ↦ id) 0 (fun _ (i : Empty) ↦ nomatch i) y u δ ↔
      (data initial).Feasible y u δ :=
  OCP.CBFData.highFeasible_one_iff rfl

end HighOrderFeasibilityTests

end
