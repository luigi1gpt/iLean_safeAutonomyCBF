module

public import ILeanSafeAutonomyCBF.Constraints.BoxSupport
public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
public import ILeanSafeAutonomyCBF.Recovery.PositiveDegree
public import ILeanSafeAutonomyCBF.Recovery.Robust
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Input authority at the highest recovery layer

The slack of one affine row measures the highest rate left after the disturbance
allowance. This pointwise calculation applies to a drift iterate. Identifying its
rate with the highest derivative of the original output along a solution needs
additional hypotheses on the lower projections.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.Recovery

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- For order m ≥ 1, the zero-floor row for the last drift iterate, with the
norm-ball allowance of (8.35). Its slack is the net rate available at input u. -/
def topRow (S : ControlAffineSystem E U) (b : E → ℝ) (m : ℕ) (x : E) (W : ℝ) :
    AffineConstraint U where
  linear := -S.lieG (S.iteratedLieF b (m - 1)) x
  bound := S.lieF (S.iteratedLieF b (m - 1)) x -
    ‖fderiv ℝ (S.iteratedLieF b (m - 1)) x‖ * W

variable {S : ControlAffineSystem E U} {b : E → ℝ} {m : ℕ} {x : E} {u : U} {W c : ℝ}

/-- Exact for the full ball at this row. Restricting the disturbances further
to preserve lower layers can make the full-ball test conservative. -/
theorem robust_top_iff (hW : 0 ≤ W) :
    RobustLower S (S.iteratedLieF b (m - 1)) x u {z | ‖z‖ ≤ W} c ↔
      c ≤ (topRow S b m x W).slack u := by
  rw [robustLower_ball_iff _ _ _ _ _ hW, nominal_eq]
  simp only [AffineConstraint.slack, topRow, neg_apply]
  constructor <;> intro h <;> linarith only [h]

/-- Strict slack is equivalent to a positive floor common to every disturbance. -/
theorem positive_top_iff (hW : 0 ≤ W) :
    (∃ ε > 0, RobustLower S (S.iteratedLieF b (m - 1)) x u {z | ‖z‖ ≤ W} ε) ↔
      0 < (topRow S b m x W).slack u := by
  simp only [robust_top_iff (b := b) (m := m) hW]
  exact ⟨fun ⟨_, hp, he⟩ ↦ hp.trans_le he, fun hp ↦ ⟨_, hp, le_rfl⟩⟩

/-- Exact test over a nonempty compact set A, e.g. the admissible inputs
intersected with the other hard constraints at this state. -/
theorem positive_margin_iff {A : Set U} (hc : IsCompact A) (hne : A.Nonempty) (hW : 0 ≤ W) :
    (∃ v ∈ A, ∃ ε > 0, RobustLower S (S.iteratedLieF b (m - 1)) x v {z | ‖z‖ ≤ W} ε) ↔
      0 < (topRow S b m x W).margin A := by
  constructor
  · rintro ⟨v, hv, ε, hp, he⟩
    exact hp.trans_le (((topRow S b m x W).le_margin_iff hc hne).mpr
      ⟨v, hv, (robust_top_iff (b := b) (m := m) hW).mp he⟩)
  · intro hp
    obtain ⟨v, hv, he⟩ := ((topRow S b m x W).le_margin_iff hc hne).mp le_rfl
    exact ⟨v, hv, _, hp, (robust_top_iff (b := b) (m := m) hW).mpr he⟩

/-- A finite nonempty family needs a single admissible input. The smallest
positive slack at this input supplies a common floor at the given state. -/
theorem common_top_iff {ι : Type*} [Finite ι] [Nonempty ι] (B : ι → E → ℝ)
    (order : ι → ℕ) (hW : 0 ≤ W) :
    (∃ v ∈ S.inputs, ∃ ε > 0, ∀ i,
      RobustLower S (S.iteratedLieF (B i) (order i - 1)) x v {z | ‖z‖ ≤ W} ε) ↔
    ∃ v ∈ S.inputs, ∀ i, 0 < (topRow S (B i) (order i) x W).slack v := by
  constructor
  · rintro ⟨v, hv, ε, hp, he⟩
    exact ⟨v, hv, fun i ↦ (positive_top_iff (b := B i) (m := order i) hW).mp ⟨ε, hp, he i⟩⟩
  · rintro ⟨v, hv, hp⟩
    obtain ⟨j, _, hj⟩ := Set.exists_min_image univ
      (fun i ↦ (topRow S (B i) (order i) x W).slack v) finite_univ univ_nonempty
    exact ⟨v, hv, _, hp j, fun i ↦
      (robust_top_iff (b := B i) (m := order i) hW).mpr (hj i (mem_univ _))⟩

/-- Drift iterates below m, and the last one's executed derivative at m.
Only indices up to m participate in the recovery chain. -/
def executedJet (S : ControlAffineSystem E U) (b : E → ℝ) (m : ℕ) (p : ℝ → E)
    (k : ℝ × E → U) (w : ℝ → E) (i : ℕ) (t : ℝ) : ℝ :=
  if i = m then actual S (S.iteratedLieF b (m - 1)) (p t) (k (t, p t)) (w t)
  else S.iteratedLieF b i (p t)

variable {p w : ℝ → E} {k : ℝ × E → U} {a d : ℝ} {D : Set E}

/-- Sufficient compatibility for the actual derivative chain. A bound on
the disturbance magnitude alone does not establish the zero projections. -/
theorem jetOn_of_zero_lower (hdeg : S.HasRelativeDegreeOn b D m)
    (hx : IsSolutionOn (fun q ↦ S.closedLoop k q + w q.1) p (Icc a d))
    (hD : MapsTo p (Icc a d) D)
    (hw : ∀ i, i + 1 < m → ∀ t ∈ Icc a d, fderiv ℝ (S.iteratedLieF b i) (p t) (w t) = 0) :
    JetOn m (executedJet S b m p k w) a d := by
  intro i hi t ht
  have hd := actual_deriv (b := S.iteratedLieF b i) hx
    (fun s hs ↦ hdeg.smooth i hi _ (hD hs)) t ht
  rw [show executedJet S b m p k w i = S.iteratedLieF b i ∘ p by
    funext s; simp [executedJet, hi.ne]]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with he | hl
  · rw [executedJet, ite_eq_left (show i + 1 = m from he), show m - 1 = i by omega]
    exact hd
  · rw [actual, nominal_eq, hdeg.lower i hl _ (hD ht), zero_apply,
      add_zero, hw i hl t ht, add_zero] at hd
    rw [executedJet, ite_eq_right (show i + 1 ≠ m from hl.ne),
      ControlAffineSystem.iteratedLieF_succ]
    exact hd

/-- A common floor across time transfers to the executed top level, even with
a time-varying disturbance bound. Use with jetOn_of_zero_lower for recovery. -/
theorem jet_top_lower {R : ℝ → ℝ} (hw : ∀ t ∈ Icc a d, ‖w t‖ ≤ R t)
    (hu : ∀ t ∈ Icc a d, c ≤ (topRow S b m (p t) (R t)).slack (k (t, p t))) :
    ∀ t ∈ Icc a d, c ≤ executedJet S b m p k w m t := by
  intro t ht
  rw [executedJet, ite_eq_left rfl]
  exact (robust_top_iff (b := b) (m := m) ((norm_nonneg _).trans (hw t ht))).mpr
    (hu t ht) _ (hw t ht)

end SafeAutonomyCBF.Recovery
