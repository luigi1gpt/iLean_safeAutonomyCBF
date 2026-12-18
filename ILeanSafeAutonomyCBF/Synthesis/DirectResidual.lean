module

public import ILeanSafeAutonomyCBF.Synthesis.HighOrderFeasibility
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # The direct residual constraint in (4.27)

The residual is the auxiliary value minus the original high-order value.
Requiring a nonnegative difference can exclude inputs satisfying both
rows. Keep the physical input, the free CLF slack and the trajectory
quantifiers separate.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace ControlAffineSystem

/-- Admissible inputs satisfying the high-order row and its direct
residual at the same time, state and control. -/
def highResidualInputs (S : ControlAffineSystem E U) (b : E → ℝ) (α : ℕ → ℝ → ℝ)
    (n : ℕ) (lo : U) (αf : ℝ → ℝ) (t : ℝ) (x : E) : Set U :=
  S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩
    (S.residualRow (S.autonomousPsi b α n) (α n) lo αf x).inputs

variable {S : ControlAffineSystem E U} {b : E → ℝ} {α : ℕ → ℝ → ℝ}
  {n : ℕ} {lo u : U} {αf : ℝ → ℝ} {t : ℝ} {x : E}

/-- The additional requirement is the ordering of the two row values. -/
theorem mem_highResidualInputs_iff :
    u ∈ S.highResidualInputs b α n lo αf t x ↔
      u ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∧
      S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u ≤
        S.cbfValue (S.highFeasibilityBarrier b α n lo) αf x u := by
  rw [highResidualInputs, mem_inter_iff, mem_highResidualRow_iff,
    ← hocbfValue_add_highResidual (t := t), le_add_iff_nonneg_right]

/-- The direct constraint suffices for the original and auxiliary rows. -/
theorem highResidualInputs_subset_auxiliary :
    S.highResidualInputs b α n lo αf t x ⊆
      S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩
        S.safeInputs (S.highFeasibilityBarrier b α n lo) αf x := by
  intro u hu
  obtain ⟨h, hle⟩ := mem_highResidualInputs_iff.mp hu
  exact ⟨h, h.1, h.2.trans hle⟩

/-- Strict conservatism relative to enforcing both rows occurs exactly
when some common witness has a smaller auxiliary value. -/
theorem highResidualInputs_ssubset_auxiliary_iff :
    S.highResidualInputs b α n lo αf t x ⊂
      S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ∩
        S.safeInputs (S.highFeasibilityBarrier b α n lo) αf x ↔
    ∃ u ∈ S.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x),
      S.cbfValue (S.highFeasibilityBarrier b α n lo) αf x u ∈
        Ico 0 (S.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u) := by
  constructor
  · intro h
    obtain ⟨u, ⟨hu, ha⟩, hn⟩ := not_subset.mp h.2
    exact ⟨u, hu, ha.2, lt_of_not_ge fun he ↦ hn (mem_highResidualInputs_iff.mpr ⟨hu, he⟩)⟩
  · rintro ⟨u, hu, ha, hlt⟩
    exact ⟨highResidualInputs_subset_auxiliary, fun h ↦
      hlt.not_ge (mem_highResidualInputs_iff.mp (h ⟨hu, hu.1, ha⟩)).2⟩

section Scalar

variable {A : ControlAffineSystem E ℝ} {v l h r s : ℝ}

/-- With rows r − u and s − 2u, the residual adds the bound u ≤ s − r.
An inconsistent interval is allowed and denotes the empty set. -/
theorem highResidualInputs_eq_Icc (hbox : A.inputs = Icc l h)
    (hH : ∀ u, A.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u = r - u)
    (hF : ∀ u, A.cbfValue (A.highFeasibilityBarrier b α n v) αf x u = s - 2 * u) :
    A.highResidualInputs b α n v αf t x = Icc l (min (min h r) (s - r)) := by
  ext u
  rw [mem_highResidualInputs_iff, mem_hocbfInputs_iff, hbox, hH, hF,
    mem_Icc, mem_Icc, le_min_iff, le_min_iff, sub_nonneg]
  constructor
  · rintro ⟨⟨⟨hl, hh⟩, hr⟩, hf⟩
    exact ⟨hl, ⟨hh, hr⟩, by linarith⟩
  · rintro ⟨hl, ⟨hh, hr⟩, hf⟩
    exact ⟨⟨⟨hl, hh⟩, hr⟩, by linarith⟩

/-- The lower box endpoint is a witness whenever any input works. -/
theorem highResidualInputs_nonempty_iff (hbox : A.inputs = Icc l h)
    (hH : ∀ u, A.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u = r - u)
    (hF : ∀ u, A.cbfValue (A.highFeasibilityBarrier b α n v) αf x u = s - 2 * u) :
    (A.highResidualInputs b α n v αf t x).Nonempty ↔ l ≤ h ∧ l ≤ r ∧ l ≤ s - r := by
  rw [highResidualInputs_eq_Icc hbox hH hF, nonempty_Icc, le_min_iff, le_min_iff, and_assoc]

/-- Strict loss relative to the unaugmented input set, including the
case where the residual removes every feasible input. -/
theorem highResidualInputs_ssubset_iff (hbox : A.inputs = Icc l h)
    (hH : ∀ u, A.hocbfValue (b ∘ Prod.snd) α (n + 1) (t, x) u = r - u)
    (hF : ∀ u, A.cbfValue (A.highFeasibilityBarrier b α n v) αf x u = s - 2 * u) :
    A.highResidualInputs b α n v αf t x ⊂ A.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) ↔
      l ≤ min h r ∧ s - r < min h r := by
  have hbase : A.hocbfInputs (b ∘ Prod.snd) α (n + 1) (t, x) = Icc l (min h r) := by
    ext u
    rw [mem_hocbfInputs_iff, hbox, hH, sub_nonneg, mem_Icc, mem_Icc, le_min_iff, and_assoc]
  rw [highResidualInputs_eq_Icc hbox hH hF, hbase]
  constructor
  · intro hs
    obtain ⟨u, hu, hnu⟩ := not_subset.mp hs.2
    exact ⟨hu.1.trans hu.2, lt_of_not_ge fun he ↦ hnu ⟨hu.1, le_min hu.2 (hu.2.trans he)⟩⟩
  · rintro ⟨hl, hlt⟩
    exact ⟨Icc_subset_Icc le_rfl (min_le_left _ _), fun he ↦
      hlt.not_ge ((he (right_mem_Icc.mpr hl)).2.trans (min_le_right _ _))⟩

end Scalar
end ControlAffineSystem

open ControlAffineSystem

namespace OCP.CBFData

variable {P : OCP E U ι} (D : P.CBFData) (α : ℕ → ℝ → ℝ) (n : ℕ)
  (lo : U) (αf : ℝ → ℝ)

/-- Free CLF slack eliminates only the soft row. The remaining input
must satisfy the direct residual and the HOCBF row simultaneously. -/
theorem highPointwise_residual_iff (t : ℝ) (x : E) :
    (D.highPointwise α n (fun z (_ : Unit) ↦
      P.sys.residualRow (P.sys.autonomousPsi P.b α n) (α n) lo αf z) x).IsFeasible ↔
      (P.sys.highResidualInputs P.b α n lo αf t x).Nonempty := by
  rw [highPointwise_isFeasible_iff D α n _ t]
  exact ⟨fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, hr ()⟩, fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, fun _ ↦ hr⟩⟩

/-- For a fixed admissible path, keep the same slack. The precise
extra hypothesis on the unaugmented problem is a comparison of values. -/
theorem highFeasible_residual_iff {y : ℝ → E} {u : ℝ → U} {δ : ℝ → ℝ} :
    D.HighFeasible α n (fun z (_ : Unit) ↦
      P.sys.residualRow (P.sys.autonomousPsi P.b α n) (α n) lo αf z) y u δ ↔
    D.HighFeasible α n (fun _ (i : Empty) ↦ nomatch i) y u δ ∧
      ∀ t ∈ Icc 0 P.T, P.sys.hocbfValue (P.b ∘ Prod.snd) α (n + 1) (t, y t) (u t) ≤
        P.sys.cbfValue (P.sys.highFeasibilityBarrier P.b α n lo) αf (y t) (u t) := by
  constructor
  · intro h
    refine ⟨⟨h.toAdmissible, h.high, fun _ _ i ↦ isEmptyElim i, h.relaxed⟩, fun t ht ↦ ?_⟩
    exact (mem_highResidualInputs_iff.mp ⟨h.high t ht, h.extra t ht ()⟩).2
  · rintro ⟨h, hle⟩
    refine ⟨h.toAdmissible, h.high, fun t ht _ ↦ ?_, h.relaxed⟩
    exact (mem_highResidualInputs_iff.mpr ⟨h.high t ht, hle t ht⟩).2

/-- Replacing the direct residual by the auxiliary inequality preserves
feasibility of the very same state, input and slack trajectories. -/
theorem highFeasible_auxiliary_of_residual {y : ℝ → E} {u : ℝ → U} {δ : ℝ → ℝ}
    (hd : D.HighFeasible α n (fun z (_ : Unit) ↦
      P.sys.residualRow (P.sys.autonomousPsi P.b α n) (α n) lo αf z) y u δ) :
    D.HighFeasible α n (fun z (_ : Unit) ↦
      P.sys.cbfRow (P.sys.highFeasibilityBarrier P.b α n lo) αf z) y u δ := by
  have hle := ((D.highFeasible_residual_iff α n lo αf).mp hd).2
  exact ⟨hd.toAdmissible, hd.high, fun t ht _ ↦ mem_cbfRow_iff.mpr
    ((hd.high t ht).2.trans (hle t ht)), hd.relaxed⟩

/-- An infeasible point problem at the prescribed initial state rules
out every full trajectory, irrespective of the control and slack. -/
theorem not_exists_highFeasible_of_initial {κ : Type*} {R : E → κ → AffineConstraint U}
    (h : ¬ (D.highPointwise α n R P.initial).IsFeasible) :
    ¬ ∃ y u δ, D.HighFeasible α n R y u δ := by
  rintro ⟨y, u, δ, hy⟩
  apply h
  rw [← hy.start]
  exact ⟨_, hy.pointwise (left_mem_Icc.mpr P.T_pos.le)⟩

end OCP.CBFData
end SafeAutonomyCBF
