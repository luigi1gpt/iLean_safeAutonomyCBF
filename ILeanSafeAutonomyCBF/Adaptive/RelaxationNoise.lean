module

public import ILeanSafeAutonomyCBF.Adaptive.RACBF
public import ILeanSafeAutonomyCBF.Foundations.Nonnegative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-! # Remark 6.6: safety reserves for noisy dynamics

The auxiliary chain is recomputed for r − ra. The physical chain still
starts at b − r. A disturbance of the plant velocity changes the rate of
each nominal level by a directional derivative. Bounds are needed on these
terms along the actual solution. No differentiation of the noise is used.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

/-- A measurement error is in output units. At a boundary reported as ra,
all errors up to η preserve the sign exactly when ra covers η. -/
theorem output_reserve_iff {η ra : ℝ} (hη : 0 ≤ η) :
    (∀ b reported : ℝ, ra ≤ reported → |reported - b| ≤ η → 0 ≤ b) ↔ η ≤ ra := by
  constructor
  · intro h
    have he : |ra - (ra - η)| ≤ η := by rw [sub_sub_cancel, abs_of_nonneg hη]
    exact sub_nonneg.mp (h _ _ le_rfl he)
  · intro hr b reported ht he
    linarith [(abs_le.mp he).2]

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V} {D : Data E Z}
  {a d ra : ℝ} {y : ℝ → E × Z} {k : ℝ × E × Z → U × V} {w : ℝ → E}
  {B ρ : ℕ → ℝ}

/-- A positive safety reserve shifts only the auxiliary output. -/
def Data.reserve (D : Data E Z) (ra : ℝ) (p : ℝ × Z) : ℝ := D.r p.2 - ra

/-- Add a velocity error to the plant, leaving the auxiliary equation intact. -/
def disturbed (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V)
    (k : ℝ × E × Z → U × V) (w : ℝ → E) (p : ℝ × E × Z) : E × Z :=
  (joint S A).closedLoop k p + (w p.1, 0)

/-- The loss tolerated at level i is B i. The true last input row is
enforced without loss at level m. -/
def Covers (D : Data E Z) (B ρ : ℕ → ℝ) : Prop :=
  B D.m = 0 ∧ ∀ i < D.m, ∀ s < -B i, D.α i s ≤ -(ρ i + B (i + 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- For a first-order linear gain this is simply ρ₀ ≤ c₀ B₀. -/
theorem covers_linear {c : ℕ → ℝ} (hc : ∀ i < D.m, 0 ≤ c i)
    (hg : ∀ i < D.m, ∀ s, D.α i s = c i * s)
    (hm : B D.m = 0) (hb : ∀ i < D.m, ρ i + B (i + 1) ≤ c i * B i) :
    Covers D B ρ := by
  refine ⟨hm, fun i hi s hs ↦ ?_⟩
  rw [hg i hi s]
  exact (mul_le_mul_of_nonneg_left hs.le (hc i hi)).trans
    (by rw [mul_neg]; exact neg_le_neg (hb i hi))

/-- The reserve itself follows from the shifted auxiliary HOCBF, its full
initial set and actual auxiliary decisions on the disturbed joint solution. -/
theorem reserve_on (h : A.HasHOCBFChain (D.reserve ra) D.β D.m a)
    (hs : ∀ i < D.m, ∀ s < (0 : ℝ), D.β i s ≤ 0)
    (hx : IsSolutionOn (disturbed S A k w) y (Icc a d))
    (ha : (y a).2 ∈ A.hocbfRegion (D.reserve ra) D.β D.m a)
    (hu : ∀ t ∈ Icc a d, (k (t, y t)).2 ∈
      A.hocbfInputs (D.reserve ra) D.β D.m (t, (y t).2)) :
    ∀ t ∈ Icc a d, ra ≤ D.r (y t).2 := by
  have hz : IsSolutionOn (A.closedLoop (auxFeedback k y)) (fun s ↦ (y s).2) (Icc a d) := by
    intro t ht
    have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := y t)).comp_hasDerivWithinAt t (hx t ht)
    change HasDerivWithinAt (fun s ↦ (y s).2)
      (A.closedLoop (auxFeedback k y) (t, (y t).2) + 0) (Icc a d) t at hd
    rwa [add_zero] at hd
  intro t ht
  have hm := h.mem_on le_rfl hz ha (fun i hi _ _ ↦ hs i hi _)
    (fun s hst _ ↦ (hu s hst).2) t ht
  exact sub_nonneg.mp (hm 0 h.degree.pos)

/-- Change in the rate of nominal level i due solely to plant disturbance. -/
def rateError (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V) (D : Data E Z)
    (i : ℕ) (p : ℝ × E × Z) (e : E) : ℝ :=
  fderiv ℝ (psi S A D i) p (0, e, 0)

/-- Restrict the derivative to the plant channel before estimating its norm. -/
def plantSensitivity (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V)
    (D : Data E Z) (i : ℕ) (p : ℝ × E × Z) : E →L[ℝ] ℝ :=
  (fderiv ℝ (psi S A D i) p).comp
    ((ContinuousLinearMap.inr ℝ ℝ (E × Z)).comp (ContinuousLinearMap.inl ℝ E Z))

/-- An error bound on the dynamics gives loss L ε at this level when
the physical state derivative of the level has operator norm at most L. -/
theorem rateError_bound {i : ℕ} {p : ℝ × E × Z} {e : E} {L ε : ℝ}
    (hl : ‖plantSensitivity S A D i p‖ ≤ L) (he : ‖e‖ ≤ ε) :
    |rateError S A D i p e| ≤ L * ε := by
  rw [← Real.norm_eq_abs]
  exact ((plantSensitivity S A D i p).le_opNorm e).trans
    (mul_le_mul hl he (norm_nonneg _) ((norm_nonneg _).trans hl))

private theorem perturbed_derivative
    (h : (joint S A).HasHOCBFChain D.margin D.α D.m a)
    (hx : IsSolutionOn (disturbed S A k w) y (Icc a d))
    {i : ℕ} (hi : i < D.m) {t : ℝ} (ht : t ∈ Icc a d) :
    HasDerivWithinAt (fun s ↦ psi S A D i (s, y s))
      (psi S A D (i + 1) (t, y t) +
        (joint S A).timeLieG (psi S A D i) (t, y t) (k (t, y t)) -
        D.α i (psi S A D i (t, y t)) + rateError S A D i (t, y t) (w t)) (Icc a d) t := by
  have hb := h.regular i hi t ht.1 (y t)
  have hd := hx.hasDerivWithinAt_totalDerivative ht hb
  have he : totalDerivative (disturbed S A k w) (psi S A D i) (t, y t) =
      totalDerivative ((joint S A).closedLoop k) (psi S A D i) (t, y t) +
        rateError S A D i (t, y t) (w t) := by
    rw [totalDerivative, totalDerivative, rateError, ← map_add]
    simp only [disturbed, Prod.mk_add_mk, add_zero]
  unfold psi at he ⊢
  rw [he, totalDerivative_closedLoop k hb] at hd
  rw [hocbfPsi_succ, add_right_comm, add_sub_cancel_right]
  exact hd

/-- Backward propagation of the loss budgets along a disturbed solution.
The hard row uses the same controller as the differential equation. -/
theorem levels_on (h : (joint S A).HasHOCBFChain D.margin D.α D.m a)
    (hx : IsSolutionOn (disturbed S A k w) y (Icc a d))
    (ha : y a ∈ region S A D a) (hb : ∀ i < D.m, 0 ≤ B i) (hc : Covers D B ρ)
    (hw : ∀ i < D.m, ∀ t ∈ Icc a d, -ρ i ≤ rateError S A D i (t, y t) (w t))
    (hu : ∀ t ∈ Icc a d, 0 ≤ value S A D t (y t) (k (t, y t))) :
    ∀ i < D.m, ∀ t ∈ Icc a d, -B i ≤ psi S A D i (t, y t) := by
  let v := fun i t ↦ if i < D.m then psi S A D i (t, y t)
    else value S A D t (y t) (k (t, y t))
  have hbound (j : ℕ) (hj : j ≤ D.m) : ∀ t ∈ Icc a d, -B j ≤ v j t := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro t ht
      simpa only [v, ite_eq_right (lt_irrefl D.m), hc.1, neg_zero] using hu t ht
    | of_succ i hi ih =>
      let z := fun s ↦ psi S A D i (s, y s)
      let dz := fun s ↦ v (i + 1) s - D.α i (z s) + rateError S A D i (s, y s) (w s)
      have hd (s : ℝ) (hs : s ∈ Icc a d) :
          HasDerivWithinAt (fun t ↦ z t + B i) (dz s) (Icc a d) s := by
        have hp := (perturbed_derivative h hx hi hs).add_const (B i)
        by_cases hl : i + 1 < D.m
        · simp only [dz, v, ite_eq_left hl]
          unfold psi at hp
          rw [h.lower i hl s hs.1, zero_apply, add_zero] at hp
          exact hp
        · have he : i + 1 = D.m := by omega
          simp only [dz, v, ite_eq_right hl, value, hocbfValue, show D.m - 1 = i by omega]
          rw [he] at hp
          exact hp
      have hn := nonneg_of_deriv_nonneg_of_neg_on (y := fun s ↦ z s + B i) (dy := dz)
        (a := a) (b := d) (add_nonneg (ha i hi) (hb i hi)) hd
      intro t ht
      have hp := hn (fun s hs hz ↦ by
        have hg := hc.2 i hi (z s) (by change z s + B i < 0 at hz; linarith)
        unfold dz
        linarith [hw i hi s hs, ih s hs]) t ht
      simpa only [v, ite_eq_left hi] using (show -B i ≤ z t by linarith)
  intro i hi
  simpa only [v, ite_eq_left hi] using hbound i hi.le

/-- The reserve ra pays for the zeroth-level deficit B₀. The lower bound
on the auxiliary output can be supplied by `reserve_on`. -/
theorem physical_of_reserve (h : (joint S A).HasHOCBFChain D.margin D.α D.m a)
    (hx : IsSolutionOn (disturbed S A k w) y (Icc a d))
    (ha : y a ∈ region S A D a) (hb : ∀ i < D.m, 0 ≤ B i) (hc : Covers D B ρ)
    (hw : ∀ i < D.m, ∀ t ∈ Icc a d, -ρ i ≤ rateError S A D i (t, y t) (w t))
    (hu : ∀ t ∈ Icc a d, 0 ≤ value S A D t (y t) (k (t, y t)))
    (hr : ∀ t ∈ Icc a d, ra ≤ D.r (y t).2) (hrb : B 0 ≤ ra) :
    ∀ t ∈ Icc a d, 0 ≤ D.b (y t).1 := by
  intro t ht
  have hg : -B 0 ≤ D.b (y t).1 - D.r (y t).2 :=
    levels_on h hx ha hb hc hw hu 0 h.degree.pos t ht
  linarith [hr t ht]

end SafeAutonomyCBF.RACBF
