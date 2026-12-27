module

public import ILeanSafeAutonomyCBF.EventDriven.HighJet
public import ILeanSafeAutonomyCBF.EventDriven.Program

set_option linter.style.header false

/-!
# The high-order event problem (7.30)

The extra minimum in (7.27) enters the hard row exactly once. The running
cost, the relaxed model CLF, and the distinction between an event decision
and a fixed-duration integral are the same as in (7.17).
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ}
  {P : HighData E U ι κ m} {R : Envelope κ} {r : ℝ}

namespace HighExact

/-- The exact extrema of (7.28) have ordered endpoints. -/
theorem ordered (h : HighExact P R r) (i : κ) : R.lo i ≤ R.hi i :=
  (h.lo i).2 (h.hi i).1

/-- Freeze model and bounds at this event, retaining the physical input
box, target and strictly positive slack penalty. -/
def program (h : HighExact P R r) (box : InputBox U κ) (hbox : P.A.inputs = box.inputs)
    (target : E) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) : Program E U κ where
  model := P.A
  y := P.center
  target := target
  ε := ε
  ε_pos := hε
  box := box
  inputs_eq := hbox
  dir := P.dir
  R := R.withRemainder r
  ordered := h.ordered
  p := p
  p_pos := hp

end HighExact

variable [Fintype κ]

namespace Program

variable (Q : Program E U κ)

/-- The auxiliary variables need not form a compact set. Their elimination
preserves attainment in both directions. -/
theorem lifted_hasOptimum_iff : Q.lifted.HasOptimum ↔ Q.point.HasOptimum := by
  constructor
  · rintro ⟨⟨⟨u, v⟩, δ⟩, h⟩
    exact ⟨(u, δ), (Q.lifted_optimal_iff u δ).mp ⟨v, h⟩⟩
  · rintro ⟨⟨u, δ⟩, h⟩
    obtain ⟨v, hv⟩ := (Q.lifted_optimal_iff u δ).mpr h
    exact ⟨((u, v), δ), hv⟩

/-- Compactness is required only for input coordinates. Continuity at a
change of sign follows from the minimum of the two endpoint products. -/
theorem hasOptimum_iff_of_compact (hc : IsCompact {u | command Q.dir u ∈ Q.box.inputs}) :
    Q.point.HasOptimum ↔ Q.point.IsFeasible := by
  refine ⟨fun ⟨z, h⟩ ↦ ⟨z, h.1⟩, fun hf ↦ ?_⟩
  have hu : Continuous (command Q.dir) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hr : Continuous Q.R.row := by
    unfold Envelope.row Robust.robustRow
    apply continuous_const.add
    refine continuous_finsetSum _ fun i _ ↦ ?_
    simp only [Robust.signedTerm_eq_min (Q.ordered i)]
    exact (continuous_const.mul (continuous_apply i)).min
      (continuous_const.mul (continuous_apply i))
  apply Q.point.hasOptimum_of_compact hf
  · exact hc.inter_right (isClosed_le continuous_const hr)
  · exact (hu.norm.pow 2).continuousOn
  · let V : E → ℝ := fun z ↦ ‖z - Q.target‖ ^ 2
    exact ((continuous_const.add ((Q.model.lieG V Q.y).continuous.comp hu)).add
      continuous_const).continuousOn

end Program

namespace HighExact

variable (h : HighExact P R r) (box : InputBox U κ) (hbox : P.A.inputs = box.inputs)
  (target : E) {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)

/-- Free CLF slack leaves exactly the box and (7.29) to be checked. -/
theorem program_isFeasible_iff :
    (h.program box hbox target hε hp).point.IsFeasible ↔
      ∃ u, command P.dir u ∈ box.inputs ∧ 0 ≤ (R.withRemainder r).row u :=
  (h.program box hbox target hε hp).isFeasible_iff

/-- With actual box coordinates, feasibility is equivalent to attainment
for the event problem. This does not assert attainment for a trajectory OCP. -/
theorem program_hasOptimum_iff
    (hcoord : ∀ u i, box.coord i (command P.dir u) = u i) :
    (h.program box hbox target hε hp).point.HasOptimum ↔
      ∃ u, command P.dir u ∈ box.inputs ∧ 0 ≤ (R.withRemainder r).row u := by
  refine Iff.trans ((h.program box hbox target hε hp).hasOptimum_iff_of_compact ?_)
    (h.program_isFeasible_iff box hbox target hε hp)
  change IsCompact {u | command P.dir u ∈ box.inputs}
  have heq : {u | command P.dir u ∈ box.inputs} = Icc box.lower box.upper := by
    ext u
    change (∀ i, box.lower i ≤ box.coord i (command P.dir u) ∧
      box.coord i (command P.dir u) ≤ box.upper i) ↔
      (∀ i, box.lower i ≤ u i) ∧ ∀ i, u i ≤ box.upper i
    simp only [hcoord, forall_and]
  rw [heq]
  exact isCompact_Icc

end HighExact

end SafeAutonomyCBF.EventDriven
