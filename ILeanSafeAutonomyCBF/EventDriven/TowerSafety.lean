module

public import ILeanSafeAutonomyCBF.Dynamics.DegreeBracket
public import ILeanSafeAutonomyCBF.EventDriven.HighestTower

set_option linter.style.header false

/-! # Strict improvement for canonical levels in Theorem 7.2 -/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ModelMatching

namespace SafeAutonomyCBF.EventDriven

variable {E U ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {m : ℕ} {P : HighData E U ι κ m}
  {x y : ℝ → E} {t : ℝ} {T : Set ℝ}

/-- The evaluated coefficient uses the physical state even with nonzero error. -/
theorem HighData.highest_at_jet (hm : 0 < m) (hl : ∀ i < m, P.level i = P.tower i)
    (hs : ∀ i < m, DifferentiableAt ℝ (P.level i) (jetAt m x y T t)) :
    P.highest (jetAt m x y T t) = fderiv ℝ P.b (x t) := by
  rw [highest_eq_of_tower hm hl hs, errorZero_jetAt hm]
  change fderiv ℝ P.b (y t + stateError x y t) = _
  rw [add_stateError]

/-- The affine system witnessing regularity may be different from the adaptive
model. The degree must hold around the reconstructed state. -/
theorem HighData.highest_ne_zero_of_degree {z : Jet E m} {D : Set E}
    {S : ControlAffineSystem E U} (hd : S.HasRelativeDegreeOn P.b D m)
    (hx : z.1 + errorZero z ∈ interior D)
    (hb : ContDiffAt ℝ m P.b (z.1 + errorZero z))
    (hf : ContDiffAt ℝ m S.f (z.1 + errorZero z))
    (hg : ContDiffAt ℝ m S.g (z.1 + errorZero z))
    (hl : ∀ i < m, P.level i = P.tower i)
    (hs : ∀ i < m, DifferentiableAt ℝ (P.level i) z) : P.highest z ≠ 0 :=
  highest_ne_zero_of_tower hd.pos hl hs (hd.output_regular hx hb hf hg)

variable [Finite ι] [Fintype κ] {R : Envelope κ} {a b : ℝ} {F : E → U → E}

/-- A direct one-hold test with physical gradients. The drift tower must
still agree with the true low-order recursion under the selected command. -/
theorem HighBound.on_hold_of_tower {u : κ → ℝ} (hm : 0 < m) (hab : a < b)
    (h : HighBound P R) (hr : 0 ≤ R.row u)
    (hy : MapsTo y (Icc a b) P.X) (hc : P.center = y a)
    (run : IsJointRunOn F P.A (fun _ ↦ command P.dir u) x y (Icc a b))
    (he : ContDiffOn ℝ m (stateError x y) (Icc a b))
    (tower : ∀ i < m, P.level i = P.tower i)
    (hl : ∀ t ∈ Icc a b, P.Consistent (jetAt m x y (Icc a b) t) (command P.dir u)
      (iteratedDerivWithin m (stateError x y) (Icc a b) t))
    (hL : ∀ t ∈ Ico a b, 0 < R.row u ∨ fderiv ℝ P.b (x t) ≠ 0)
    (hs : ∀ i < m, ∀ z < (0 : ℝ), P.α i z ≤ 0) (hz : P.α (m - 1) 0 = 0)
    (hinit : P.Safe (jetAt m x y (Icc a b) a))
    (hi : ∀ t ∈ Ico a b, (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Inside t)
    (hw : ∀ t ∈ Icc a b, (highObserve (m := m) P.c x y (Icc a b) a P.w P.v P.s).Within t) :
    ∀ t ∈ Icc a b, 0 ≤ P.b (x t) ∧ P.Safe (jetAt m x y (Icc a b) t) ∧
      0 ≤ P.terminal (jetAt m x y (Icc a b) t) (command P.dir u)
        (iteratedDerivWithin m (stateError x y) (Icc a b) t) := by
  refine h.on_hold hm hab hr hy hc run he hl ?_ hs hz hinit hi hw
  intro t ht
  rw [HighData.highest_at_jet hm tower (hl t (Ico_subset_Icc_self ht)).smooth]
  exact hL t ht

end SafeAutonomyCBF.EventDriven
