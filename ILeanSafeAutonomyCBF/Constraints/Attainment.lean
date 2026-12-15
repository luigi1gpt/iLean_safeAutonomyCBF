module

public import ILeanSafeAutonomyCBF.CBF.Basic
public import ILeanSafeAutonomyCBF.CLF.Basic
public import Mathlib.Topology.Order.Compact

set_option linter.style.header false

/-! # Attainment of the input bounds in (2.13) and (2.16)

At a fixed state the row is continuous in the input, and its certificate
excludes the empty input set. Each conclusion supplies a pointwise extremizer
for a single row, without asserting that the two choices agree.
-/

public section

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {S : ControlAffineSystem E U}
  {b V : E → ℝ} {α : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}

/-- On a compact input set the supremum in (2.13) is attained by a safe input
at every safe state. The safe set itself may be empty. -/
theorem IsCBFWith.exists_isMaxOn (hb : S.IsCBFWith b α) (hc : IsCompact S.inputs)
    {x : E} (hx : x ∈ safeSet b) :
    ∃ u ∈ S.safeInputs b α x, IsMaxOn (S.cbfValue b α x) S.inputs u := by
  have hs := hb.sup_nonneg x hx
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hcont : Continuous (S.cbfValue b α x) :=
    (continuous_const.add (S.lieG b x).continuous).add continuous_const
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨w, w.property⟩ hcont.continuousOn
  exact ⟨u, ⟨hu, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun v : S.inputs ↦
      EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property)))⟩, hm⟩

/-- On a compact input set the infimum in (2.16) is attained by an input
meeting the hard CLF inequality with the very same decay rate. -/
theorem IsCLFWith.exists_isMinOn (hV : S.IsCLFWith V c₁ c₂ c₃) (hc : IsCompact S.inputs)
    (x : E) : ∃ u ∈ S.clfInputs V c₃ x, IsMinOn (S.clfValue V c₃ x) S.inputs u := by
  have hi := hV.inf_nonpos x
  obtain ⟨w, _⟩ := iInf_lt_iff.mp (hi.trans_lt EReal.zero_lt_top)
  have hcont : Continuous (S.clfValue V c₃ x) :=
    (continuous_const.add (S.lieG V x).continuous).add continuous_const
  obtain ⟨u, hu, hm⟩ := hc.exists_isMinOn ⟨w, w.property⟩ hcont.continuousOn
  exact ⟨u, ⟨hu, EReal.coe_nonpos.mp
    ((le_iInf fun v : S.inputs ↦
      EReal.coe_le_coe_iff.mpr (isMinOn_iff.mp hm v v.property)).trans hi)⟩, hm⟩

end SafeAutonomyCBF.ControlAffineSystem
