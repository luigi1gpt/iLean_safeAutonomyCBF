module

public import ILeanSafeAutonomyCBF.Dynamics.ConstantInput
public import ILeanSafeAutonomyCBF.Feasibility.Recursive

set_option linter.style.header false

/-! # Certificates for a specified hold in Definition 4.1

The input and path are data of the proposition. The row at the right
endpoint uses the input of this piece, even if the next command differs.
-/

public section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The specified legal constant input drives this trace for the positive
duration d − a. Both the domain and the auxiliary row are checked throughout. -/
structure IsCertifiedHoldOn (S : ControlAffineSystem E U) (B : E → ℝ) (αf : ℝ → ℝ)
    (X : Set E) (a d : ℝ) (u : U) (y : ℝ → E) : Prop where
  lt : a < d
  input : u ∈ S.inputs
  solution : IsSolutionOn (S.closedLoop fun _ ↦ u) y (Icc a d)
  domain : ∀ t ∈ Icc a d, y t ∈ X
  row : ∀ t ∈ Icc a d, 0 ≤ S.cbfValue B αf (y t) u

variable {S : ControlAffineSystem E U} {B : E → ℝ} {αf : ℝ → ℝ}
  {X : Set E} {a d : ℝ} {u : U} {y z : ℝ → E} {p q : E}

/-- Preserve the domain and the auxiliary level along this very trace. -/
theorem IsCertifiedHoldOn.along (h : S.IsCertifiedHoldOn B αf X a d u y)
    (hs : ContDiff ℝ 1 B) (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hi : 0 ≤ B (y a)) :
    ∀ t ∈ Icc a d, y t ∈ X ∧ 0 ≤ B (y t) :=
  fun t ht ↦ ⟨h.domain t ht, h.solution.safe_of_cbf hs hn hi h.row t ht⟩

/-- Read the terminal state of the specified piece. -/
theorem IsCertifiedHoldOn.endpoint (h : S.IsCertifiedHoldOn B αf X a d u y)
    (hs : ContDiff ℝ 1 B) (hn : ∀ r : ℝ, r < 0 → αf r ≤ 0) (hi : 0 ≤ B (y a)) :
    y d ∈ X ∧ 0 ≤ B (y d) :=
  h.along hs hn hi d (right_mem_Icc.mpr h.lt.le)

/-- Transfer to a second solution with the same initial state and input.
Neither agreement outside the interval nor a terminal equality is required. -/
theorem IsCertifiedHoldOn.of_same_initial (h : S.IsCertifiedHoldOn B αf X a d u y)
    (hz : IsSolutionOn (S.closedLoop fun _ ↦ u) z (Icc a d)) (hi : y a = z a) :
    S.IsCertifiedHoldOn B αf X a d u z := by
  have he := constantInput_unique h.solution hz hi
  refine ⟨h.lt, h.input, hz, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← he ht]
    exact h.domain t ht
  · rw [← he ht]
    exact h.row t ht

/-- The local clock keeps the original duration, input and trace. -/
theorem IsCertifiedHoldOn.shift (h : S.IsCertifiedHoldOn B αf X a d u y) :
    S.IsCertifiedHoldOn B αf X 0 (d - a) u (fun t ↦ y (a + t)) := by
  have hm (t) (ht : t ∈ Icc 0 (d - a)) : a + t ∈ Icc a d :=
    ⟨le_add_of_nonneg_right ht.1, (add_comm _ _).le.trans (le_sub_iff_add_le.mp ht.2)⟩
  exact ⟨sub_pos.mpr h.lt, h.input, constantInput_shift h.solution,
    fun t ht ↦ h.domain _ (hm t ht), fun t ht ↦ h.row _ (hm t ht)⟩

/-- Forget the execution data to use the existing endpoint interface. -/
theorem IsCertifiedHoldOn.forget (h : S.IsCertifiedHoldOn B αf X a d u y) :
    S.HasCertifiedHold B αf X (y a) (y d) :=
  ⟨d - a, h.shift.lt, u, h.input, fun t ↦ y (a + t), congrArg y (add_zero a),
    by simp only [add_sub_cancel], h.shift.solution,
    fun t ht ↦ ⟨h.shift.domain t ht, h.shift.row t ht⟩⟩

/-- Precisely the information retained by the original endpoint relation. -/
theorem hasCertifiedHold_iff_exists :
    S.HasCertifiedHold B αf X p q ↔
      ∃ τ u y, S.IsCertifiedHoldOn B αf X 0 τ u y ∧ y 0 = p ∧ y τ = q := by
  constructor
  · rintro ⟨τ, hτ, v, hv, w, hi, hf, hw, hr⟩
    exact ⟨τ, v, w, ⟨hτ, hv, hw, fun t ht ↦ (hr t ht).1, fun t ht ↦ (hr t ht).2⟩, hi, hf⟩
  · rintro ⟨τ, v, w, hw, rfl, rfl⟩
    exact hw.forget

/-- For an actual solution it suffices to match a witness at the specified
duration and input. The starting state then determines the trace by uniqueness. -/
theorem isCertifiedHoldOn_iff_aligned
    (hy : IsSolutionOn (S.closedLoop fun _ ↦ u) y (Icc a d)) :
    S.IsCertifiedHoldOn B αf X a d u y ↔
      ∃ w, S.IsCertifiedHoldOn B αf X 0 (d - a) u w ∧ w 0 = y a := by
  constructor
  · intro h
    exact ⟨_, h.shift, by rw [add_zero]⟩
  · rintro ⟨w, hw, hi⟩
    have h := hw.of_same_initial (constantInput_shift hy) (by rw [add_zero, hi])
    have hm (t) (ht : t ∈ Icc a d) : t - a ∈ Icc 0 (d - a) :=
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
    refine ⟨sub_pos.mp hw.lt, hw.input, hy, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa only [add_sub_cancel] using h.domain _ (hm t ht)
    · simpa only [add_sub_cancel] using h.row _ (hm t ht)

end SafeAutonomyCBF.ControlAffineSystem
