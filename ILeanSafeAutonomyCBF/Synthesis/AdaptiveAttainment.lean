module

public import ILeanSafeAutonomyCBF.Synthesis.AdaptiveQP
public import ILeanSafeAutonomyCBF.Adaptive.ObjectiveSublevel
import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-! # Attainment at a frozen PACBF decision

The linear penalty in (6.22) needs a lower bound on each auxiliary command.
At zero terminal weight we select the least feasible terminal gain continuously
in the commands, keeping the time and state fixed throughout.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.PACBF

namespace Program

variable {X : Type*} {n : ℕ} (P : Program X n)

/-- Any optimizer would give a finite lower bound on all feasible costs. -/
theorem no_optimal_of_not_bddBelow (h : ¬ BddBelow (P.cost '' {z | P.Feasible z})) :
    ¬ ∃ z, P.IsOptimal z := by
  rintro ⟨z, hz⟩
  apply h
  refine ⟨P.cost z, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hz.2 w hw

/-- Least nonnegative terminal gain when there is a feasible gain. -/
def leastTerminal (w : X) : ℝ :=
  if 0 < P.slope then max 0 (-P.offset w / P.slope) else 0

/-- For fixed commands and slacks with a feasible completion, the minimum
terminal gain is attained even for zero or negative slope. -/
theorem isLeast_terminal {z : Choice X n} (hz : P.Feasible z) :
    IsLeast {r : ℝ | P.Feasible (z.1, r, z.2.2)} (P.leastTerminal z.1) := by
  unfold leastTerminal
  split_ifs with hs
  · refine ⟨⟨hz.1, le_max_left _ _, ?_, hz.2.2.2⟩, fun r hr ↦
      max_le hr.2.1 ((div_le_iff₀ hs).mpr (neg_le_iff_add_nonneg'.mpr hr.2.2.1))⟩
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ hs).mp (le_max_right _ _))
  · refine ⟨⟨hz.1, le_rfl, ?_, hz.2.2.2⟩, fun _ hr ↦ hr.2.1⟩
    simpa only [zero_mul, add_zero] using
      hz.2.2.1.trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hz.2.1 (le_of_not_gt hs)))

end Program

namespace Design

variable {E Z U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {D : Data E Z} (B : Design E Z U ι D) {t : ℝ} {y : E × Z} {L : Fin (D.m - 1) → ℝ}

private theorem continuous_offset (t : ℝ) (y : E × Z) :
    Continuous (B.point t y).offset :=
  (continuous_const.add ((joint B.plant B.aux).lieG _ y).continuous).add continuous_const

private theorem closed_domain (t : ℝ) (y : E × Z) :
    IsClosed (B.point t y).domain := by
  refine IsClosed.inter ?_ ((B.bounds.atTime t).isClosed_inputs.preimage continuous_fst)
  rw [decisions, ofPred_and, ofPred_and]
  refine IsClosed.inter (B.plant.closed_inputs.preimage continuous_fst)
    (IsClosed.inter (B.aux.closed_inputs.preimage continuous_snd) ?_)
  rw [ofPred_forall]
  refine isClosed_iInter fun j ↦ ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun _ ↦ IsClosed.preimage continuous_snd ?_
  exact B.aux.closed_inputs.inter (isClosed_le continuous_const
    (continuous_const.add (B.aux.timeLieG _ _).continuous))

/-- All affine rows are continuous in the decision at a fixed time and state.
No regularity in the state or compactness of the input sets is needed. -/
theorem isClosed_feasible (t : ℝ) (y : E × Z) :
    IsClosed {z | (B.point t y).Feasible z} := by
  have hs (i : Fin (D.m - 1)) : Continuous (fun w ↦ (B.point t y).soft w i) :=
    (continuous_const.add ((B.aux.lieG _ _).continuous.comp continuous_snd)).add continuous_const
  simp only [Program.Feasible, ofPred_and]
  refine IsClosed.inter ((B.closed_domain t y).preimage continuous_fst) (IsClosed.inter
    (isClosed_le continuous_const continuous_snd.fst) (IsClosed.inter
    (isClosed_le continuous_const (((B.continuous_offset t y).comp continuous_fst).add
      (continuous_snd.fst.mul continuous_const))) ?_))
  rw [ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le ((hs i).comp continuous_fst)
    ((continuous_apply i).comp continuous_snd.snd)

private theorem physical_mem {z} (hz : (B.point t y).Feasible z) :
    z.1.1 ∈ B.plant.inputs ∩ (B.bounds.atTime t).inputs :=
  ⟨hz.1.1.1, hz.1.2⟩

/-- With a positive terminal penalty, every feasible sublevel is compact.
The individual lower bounds may be supplied by any of the hard constraints. -/
theorem isCompact_sublevel_of_lower (hv : B.objective.Valid) (hQ : 0 < B.objective.Q)
    (hC : ContinuousOn B.objective.C (Ici 0))
    (hK : IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs))
    (hl : ∀ z, (B.point t y).Feasible z → ∀ i, L i ≤ z.1.2 i) (M : ℝ) :
    IsCompact {z | (B.point t y).Feasible z ∧ (B.point t y).cost z ≤ M} := by
  apply (hv.isCompact_sublevel hQ hK hC L M).of_isClosed_subset
  · rw [ofPred_and]
    have hc : Continuous (B.point t y).cost := B.objective.continuous_normalized hC
    exact (B.isClosed_feasible t y).inter (isClosed_le hc continuous_const)
  · exact fun z hz ↦ ⟨B.physical_mem hz.1, hl z hz.1, hz.2⟩

private theorem continuous_terminal (t : ℝ) (y : E × Z) :
    Continuous (B.point t y).leastTerminal := by
  unfold Program.leastTerminal
  by_cases hs : 0 < (B.point t y).slope
  · simp only [ite_eq_left hs]
    exact continuous_const.max ((B.continuous_offset t y).neg.div_const _)
  · simp only [ite_eq_right hs]
    exact continuous_const

private theorem cost_replace {z : Choice (U × (Fin (D.m - 1) → ℝ)) (D.m - 1)}
    (hQ : B.objective.Q = 0) (r : ℝ) :
    (B.point t y).cost (z.1, r, z.2.2) = (B.point t y).cost z := by
  simp only [point, atPoint, Objective.normalized, hQ, zero_mul]

/-- At zero terminal weight the full sublevel need not be bounded. Its
section at the least feasible gain is compact and retains every cost. -/
theorem isCompact_least_sublevel (hv : B.objective.Valid) (hQ : B.objective.Q = 0)
    (hC : ContinuousOn B.objective.C (Ici 0))
    (hK : IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs))
    (hl : ∀ z, (B.point t y).Feasible z → ∀ i, L i ≤ z.1.2 i) (M : ℝ) :
    IsCompact {z | (B.point t y).Feasible z ∧
      z.2.1 = (B.point t y).leastTerminal z.1 ∧ (B.point t y).cost z ≤ M} := by
  let P := B.point t y
  let lift := fun z : Choice (U × (Fin (D.m - 1) → ℝ)) (D.m - 1) ↦
    (z.1, P.leastTerminal z.1, z.2.2)
  have hc : Continuous lift := continuous_fst.prodMk
    (((B.continuous_terminal t y).comp continuous_fst).prodMk continuous_snd.snd)
  have hk := hv.isCompact_sublevel_of_mem hK hC L M (isCompact_singleton (x := (0 : ℝ)))
  apply (hk.image hc).of_isClosed_subset
  · have hcost : Continuous P.cost := B.objective.continuous_normalized hC
    rw [ofPred_and, ofPred_and]
    exact (B.isClosed_feasible t y).inter ((isClosed_eq continuous_snd.fst
      ((B.continuous_terminal t y).comp continuous_fst)).inter (isClosed_le hcost continuous_const))
  · rintro z ⟨hz, hr, hm⟩
    refine ⟨(z.1, 0, z.2.2), ⟨B.physical_mem (z := z) hz,
      hl z hz, rfl, ?_⟩, ?_⟩
    · exact (B.cost_replace (t := t) (y := y) (z := z) hQ 0).trans_le hm
    · exact Prod.ext rfl (Prod.ext hr.symm rfl)

/-- Existence under one-sided lower bounds on the signed auxiliary
commands. For Q = 0 optimize on a compact section and transfer the minimum
back to the original feasible set without changing the objective. -/
theorem exists_optimal_of_lower (hv : B.objective.Valid)
    (hC : ContinuousOn B.objective.C (Ici 0))
    (hK : IsCompact (B.plant.inputs ∩ (B.bounds.atTime t).inputs))
    (hl : ∀ z, (B.point t y).Feasible z → ∀ i, L i ≤ z.1.2 i)
    (hf : (B.point t y).IsFeasible) : ∃ z, (B.point t y).IsOptimal z := by
  obtain ⟨z, hz⟩ := hf
  let P := B.point t y
  have hc : Continuous P.cost := B.objective.continuous_normalized hC
  rcases hv.Q_nonneg.eq_or_lt with hQ | hQ
  · have hk := B.isCompact_least_sublevel hv hQ.symm hC hK hl (P.cost z)
    let pick := fun w : Choice (U × (Fin (D.m - 1) → ℝ)) (D.m - 1) ↦
      (w.1, P.leastTerminal w.1, w.2.2)
    have he (w) : P.cost (pick w) = P.cost w := B.cost_replace (z := w) hQ.symm _
    have hm (w) (hw : P.Feasible w) (hlw : P.cost w ≤ P.cost z) :
        P.Feasible (pick w) ∧ (pick w).2.1 = P.leastTerminal (pick w).1 ∧
          P.cost (pick w) ≤ P.cost z :=
      ⟨(P.isLeast_terminal hw).1, rfl, (he w).trans_le hlw⟩
    obtain ⟨u, hu, hmin⟩ := hk.exists_isMinOn ⟨pick z, hm z hz le_rfl⟩ hc.continuousOn
    refine ⟨u, hu.1, fun w hw ↦ ?_⟩
    rcases le_total (P.cost w) (P.cost z) with h | h
    · exact (hmin (hm w hw h)).trans_eq (he w)
    · exact hu.2.2.trans h
  · exact P.exists_optimal hz (B.isCompact_sublevel_of_lower hv hQ hC hK hl _) hc.continuousOn

end Design

end SafeAutonomyCBF.PACBF
