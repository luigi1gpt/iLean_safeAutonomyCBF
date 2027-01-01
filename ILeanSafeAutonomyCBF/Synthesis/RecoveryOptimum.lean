module

public import ILeanSafeAutonomyCBF.Synthesis.RecoveryQP
import ILeanSafeAutonomyCBF.Constraints.InputGeometry
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Rate saturation, tradeoffs and attainment for the recovery decision

A positive reward always saturates the growth variable at the chosen
input. It does not in general maximize growth over all inputs. A fixed
positive floor gives a separate closed problem with an attainment theorem.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery.Program

variable {U : Type*} (Q : Program U)

/-- The modified requirement c ≥ ε is additional to the strict row. -/
def Guarded (ε : ℝ) (z : (U × ℝ) × ℝ) : Prop := Q.Feasible z ∧ ε ≤ z.2

def GuardedOptimal (ε : ℝ) (z : (U × ℝ) × ℝ) : Prop :=
  Q.Guarded ε z ∧ ∀ y, Q.Guarded ε y → Q.cost z ≤ Q.cost y

theorem guarded_iff {ε : ℝ} (hε : 0 < ε) :
    (∃ z, Q.Guarded ε z) ↔ ∃ u ∈ Q.base.hard, ε ≤ Q.rate u := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact ⟨z.1.1, hz.1.1, he.trans hz.2.2⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨_, (Q.canonical_iff u).mpr ⟨hu, hε.trans_le he⟩, he⟩

theorem reduced_le {z : (U × ℝ) × ℝ} (hk : 0 ≤ Q.K) (h : Q.Feasible z) :
    Q.reduced z.1.1 ≤ Q.cost z :=
  sub_le_sub (Q.base.reducedCost_le h.1.2) (mul_le_mul_of_nonneg_left h.2.2 hk)

theorem canonical_optimal_iff (hk : 0 ≤ Q.K) (u : U) :
    Q.IsOptimal (Q.canonical u) ↔ u ∈ Q.positive ∧ IsMinOn Q.reduced Q.positive u := by
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨(Q.canonical_iff _).mp h, isMinOn_iff.mpr fun v hv ↦
      hm _ ((Q.canonical_iff v).mpr hv)⟩
  · rintro ⟨hu, hm⟩
    refine ⟨(Q.canonical_iff u).mpr hu, fun z hz ↦ ?_⟩
    exact (isMinOn_iff.mp hm z.1.1 ⟨hz.1.1, hz.2.1.trans_le hz.2.2⟩).trans
      (Q.reduced_le hk hz)

theorem IsOptimal.saturates {Q : Program U} {z : (U × ℝ) × ℝ}
    (h : Q.IsOptimal z) (hk : 0 < Q.K) : z.2 = Q.rate z.1.1 := by
  have he := h.2 (z.1, Q.rate z.1.1) ⟨h.1.1, h.1.2.1.trans_le h.1.2.2, le_rfl⟩
  change Q.base.cost z.1 - Q.K * z.2 ≤ Q.base.cost z.1 - Q.K * Q.rate z.1.1 at he
  exact le_antisymm h.1.2.2 (le_of_mul_le_mul_left (by linarith only [he]) hk)

/-- Exact test for a proposed input, in particular for a rate maximizer.
The reward for changing inputs cannot exceed the extra reduced cost. -/
theorem reward_gap_iff (hk : 0 ≤ Q.K) {u : U} (hu : u ∈ Q.positive) :
    Q.IsOptimal (Q.canonical u) ↔ ∀ v ∈ Q.positive,
      Q.K * (Q.rate v - Q.rate u) ≤ Q.base.reducedCost v - Q.base.reducedCost u := by
  rw [Q.canonical_optimal_iff hk, and_iff_right hu, isMinOn_iff]
  refine forall_congr' fun v ↦ forall_congr' fun _ ↦ ?_
  rw [reduced, reduced, mul_sub]
  constructor <;> intro h <;> linarith only [h]

theorem guarded_attainment [TopologicalSpace U] {ε : ℝ} (hε : 0 < ε)
    (hk : 0 ≤ Q.K) (hc : IsCompact Q.base.hard) (hr : Continuous Q.rate)
    (hf : Continuous Q.reduced) (hne : ∃ z, Q.Guarded ε z) :
    ∃ z, Q.GuardedOptimal ε z := by
  have hset : IsCompact (Q.base.hard ∩ {u | ε ≤ Q.rate u}) :=
    hc.inter_right (isClosed_le continuous_const hr)
  obtain ⟨v, hv, he⟩ := (Q.guarded_iff hε).mp hne
  obtain ⟨u, hu, hm⟩ := hset.exists_isMinOn ⟨v, hv, he⟩ hf.continuousOn
  refine ⟨Q.canonical u, ⟨(Q.canonical_iff u).mpr ⟨hu.1, hε.trans_le hu.2⟩, hu.2⟩, ?_⟩
  rintro z ⟨hz, hfloor⟩
  exact (isMinOn_iff.mp hm z.1.1 ⟨hz.1.1, hfloor.trans hz.2.2⟩).trans (Q.reduced_le hk hz)

/-- Several simultaneous violations with one common positive requested
rate. The finitely many rates are compared at a single physical input. -/
theorem common_rate_iff {ι : Type*} [Finite ι] [Nonempty ι] (B : PointProblem U)
    (r : ι → U → ℝ) :
    (∃ u δ c, B.Feasible (u, δ) ∧ 0 < c ∧ ∀ i, c ≤ r i u) ↔
      ∃ u ∈ B.hard, ∀ i, 0 < r i u := by
  constructor
  · rintro ⟨u, δ, c, h, hc, hr⟩
    exact ⟨u, h.1, fun i ↦ hc.trans_le (hr i)⟩
  · rintro ⟨u, hu, h⟩
    let := Fintype.ofFinite ι
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i ↦ r i u)
      Finset.univ_nonempty
    exact ⟨u, B.bestSlack u, r i u, ⟨hu, le_max_right _ _⟩, h i, fun k ↦
      hi k (Finset.mem_univ _)⟩

end SafeAutonomyCBF.Recovery.Program

namespace SafeAutonomyCBF.FreeOCP.Tracking

variable {E U ι κ σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {P : FreeOCP E U ι κ σ}
  (D : P.Tracking) (C : OCBFSpec E σ κ) (j : HardRow σ κ) (K t : ℝ) (x : E)

private theorem recovery_compact (hc : IsCompact P.sys.inputs) :
    IsCompact (D.recoveryQP C j K t x).base.hard := by
  have he : (D.recoveryQP C j K t x).base.hard =
      P.sys.inputs ∩ ⋂ i, ⋂ (_ : i ≠ j), (hardRow P C t x i).inputs := by
    ext u
    simp only [mem_inter_iff, mem_iInter]
    rfl
  rw [he]
  exact hc.inter_right (isClosed_iInter fun i ↦
    isClosed_iInter fun _ ↦ (hardRow P C t x i).isClosed_inputs)

private theorem recovery_continuous : Continuous (D.recoveryQP C j K t x).rate :=
  (fderiv ℝ (P.hardBarrier j) x).continuous.comp
    (continuous_const.add (P.sys.g x).continuous)

/-- A largest strictly positive nominal rate exists on a compact input
box if at least one positive decision is available. -/
theorem recovery_max_rate (hc : IsCompact P.sys.inputs)
    (hne : ∃ z, (D.recoveryQP C j K t x).Feasible z) :
    ∃ z, (D.recoveryQP C j K t x).Feasible z ∧
      ∀ y, (D.recoveryQP C j K t x).Feasible y → y.2 ≤ z.2 := by
  let Q := D.recoveryQP C j K t x
  obtain ⟨z, hz⟩ := hne
  obtain ⟨u, hu, hm⟩ := (D.recovery_compact C j K t x hc).exists_isMaxOn
    ⟨z.1.1, hz.1.1⟩ (D.recovery_continuous C j K t x).continuousOn
  refine ⟨Q.canonical u, (Q.canonical_iff u).mpr ⟨hu, ?_⟩, fun y hy ↦ ?_⟩
  · exact hz.2.1.trans_le (hz.2.2.trans (isMaxOn_iff.mp hm _ hz.1.1))
  · exact hy.2.2.trans (isMaxOn_iff.mp hm _ hy.1.1)

theorem recovery_guarded_optimum (hc : IsCompact P.sys.inputs) (hk : 0 < K)
    {ε : ℝ} (hε : 0 < ε) (hne : ∃ z, (D.recoveryQP C j K t x).Guarded ε z) :
    ∃ z, (D.recoveryQP C j K t x).GuardedOptimal ε z := by
  let Q := D.recoveryQP C j K t x
  have hr := D.recovery_continuous C j K t x
  apply Q.guarded_attainment hε hk.le (D.recovery_compact C j K t x hc) hr _ hne
  have hs : Continuous Q.base.residual :=
    (softRow P C t x).linear.continuous.sub continuous_const
  have he : Continuous Q.base.effort := (continuous_id.sub continuous_const).norm.pow 2
  have hf : Continuous Q.base.reducedCost :=
    he.add (continuous_const.mul (((continuous_const (y := (0 : ℝ))).sup hs).pow 2))
  exact hf.sub (continuous_const.mul hr)

end SafeAutonomyCBF.FreeOCP.Tracking
