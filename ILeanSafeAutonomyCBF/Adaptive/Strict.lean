module

public import ILeanSafeAutonomyCBF.Adaptive.PACBF
public import ILeanSafeAutonomyCBF.Adaptive.WeightSelection

set_option linter.style.header false

/-!
# Strict safety and terminal-weight selection on a PACBF trajectory

All decisions and dynamic weights refer to the same solution. To preserve
strictness at level j, we need a finite-prefix bound on the weight at j
alone. For a dynamic weight this follows from its auxiliary dynamics.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.PACBF

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {S : ControlAffineSystem E U} {A : ControlAffineSystem Z V} {D : Data E Z}
  {a d : ℝ} {y : ℝ → E × Z} {r : ℝ → ℝ}
  {k : ℝ × (E × Z) → U × V} {row : E × Z → ℝ → U × V → ℝ}

/-- The first state of each auxiliary block is continuous along the joint
solution. No extra upper bound on the auxiliary inputs is needed. -/
theorem IsPACBFWith.weight_continuousOn (h : IsPACBFWith S A D row a)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    {j : ℕ} (hj : j + 1 < D.m) :
    ContinuousOn (fun s ↦ D.p j (y s).2) (Icc a d) := by
  have hz : IsSolutionOn (A.closedLoop (auxFeedback k y)) (fun s ↦ (y s).2) (Icc a d) :=
    solutionOn_augment_snd (S := S) (A := A) (R := ContinuousLinearMap.id ℝ U)
      (J := 0) (Un := S.inputs) (hUn := S.closed_inputs) hx
  intro t ht
  exact ((h.aux j hj).chain.hasDerivWithinAt hz
    (show 0 < D.m - (j + 1) by omega) ht ht.1).continuousWithinAt

/-- Preserve any initially strict level. The other levels need only start
nonnegative. An arbitrary implemented row may be used if it is a lower
bound along the decisions executed by this solution. -/
theorem IsPACBFWith.level_pos_on_of_le (h : IsPACBFWith S A D row a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) {j : ℕ} (hj : j < D.m)
    (hi : 0 < psi S A D j (y a))
    (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hb : j + 1 = D.m → ∃ M : ℝ, ∀ t ∈ Icc a d, r t ≤ M)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D row t (y t) (r t))
    (hle : ∀ t ∈ Icc a d, row (y t) (r t) (k (t, y t)) ≤ value S A D (y t) (r t) (k (t, y t))) :
    ∀ t ∈ Icc a d, 0 < psi S A D j (y t) := by
  let v := fun t ↦ (joint S A).lieF (psi S A D j) (y t) +
    (joint S A).lieG (psi S A D j) (y t) (k (t, y t))
  have hd : ∀ t ∈ Icc a d,
      HasDerivWithinAt (fun s ↦ psi S A D j (y s)) (v t) (Icc a d) t :=
    fun _ ht ↦ hasDerivWithinAt_output hx ht (hreg.diff j hj _)
  by_cases hj' : j + 1 < D.m
  · have hm := h.mem_on_of_le hreg hs hx ha hr hu hle
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (h.weight_continuousOn hx hj')
    apply positive_on (p := fun s ↦ D.p j (y s).2) hi hd (h.gain j hj)
      (fun s hst ↦ (safe_outputs h.degree.pos (hm s hst)).2 j hj')
      ⟨M, fun s hst ↦ hM (mem_image_of_mem _ hst)⟩
    intro t ht
    have hn := (hm t ht).1 (j + 1) hj'
    simpa only [psi, v, hreg.lower j hj', zero_apply, add_zero] using hn
  · apply positive_on hi hd (h.gain j hj) hr (hb (by omega))
    intro t ht
    have hn := (hu t ht).2.trans (hle t ht)
    simpa only [value, show D.m - 1 = j by omega] using hn

/-- Strict physical safety, on the given ray. At order two and above it
is the dynamic first weight that controls approach to the boundary. -/
theorem IsPACBFWith.physical_pos (h : IsPACBFWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionFrom ((joint S A).closedLoop k) y a)
    (ha : y a ∈ safe S A D a) (hi : 0 < D.b (y a).1)
    (hr : ∀ t ≥ a, 0 ≤ r t) (hb : D.m = 1 → BoundedWeight a r)
    (hu : ∀ t ≥ a, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    ∀ t ≥ a, 0 < D.b (y t).1 := by
  intro t ht
  exact h.level_pos_on_of_le hreg hs
    (IsSolutionOn.mono (T := Ici a) (T' := Icc a t) hx Icc_subset_Ici_self)
    ha h.degree.pos hi (fun s hst ↦ hr s hst.1)
    (fun he ↦ hb he.symm t ht) (fun s hst ↦ hu s hst.1)
    (fun _ _ ↦ le_rfl) t (right_mem_Icc.mpr ht)

/-- A repaired equivalence for a fixed augmented path and fixed decisions.
All constrained main levels must start strictly positive. Only the terminal
multiplier is free. The derivative of the last level must be continuous
for the explicit continuous selection. -/
theorem IsPACBFWith.strict_iff (h : IsPACBFWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionFrom ((joint S A).closedLoop k) y a)
    (ha : (y a).2 ∈ auxRegion A D a)
    (hi : ∀ j < D.m, 0 < psi S A D j (y a))
    (hu : ∀ t ≥ a, k (t, y t) ∈ decisions S A D t (y t).2)
    (hv : ContinuousOn (fun t ↦ value S A D (y t) 0 (k (t, y t))) (Ici a)) :
    (∀ t ≥ a, ∀ j < D.m, 0 < psi S A D j (y t)) ↔
    ∃ r : ℝ → ℝ, ContinuousOn r (Ici a) ∧
      ∀ t ≥ a, 0 ≤ r t ∧ k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t) := by
  have hm := h.degree.pos
  have hj : D.m - 1 < D.m := by omega
  constructor
  · intro hall
    have hd : ∀ t ≥ a, HasDerivWithinAt (fun s ↦ psi S A D (D.m - 1) (y s))
        (value S A D (y t) 0 (k (t, y t))) (Ici a) t := by
      intro t ht
      simpa only [value, zero_mul, add_zero, Function.comp_def] using
        (hasDerivWithinAt_output (T := Ici a) hx (mem_Ici.mpr ht) (hreg.diff _ hj _))
    obtain ⟨p, hc, hp⟩ := (positive_iff_continuous_weight (hi _ hj) hd (h.gain _ hj)
      hv).mp (fun t ht ↦ hall t ht _ hj)
    refine ⟨p, hc, fun t ht ↦ ⟨(hp t ht).1, hu t ht, ?_⟩⟩
    simpa only [value, zero_mul, add_zero] using (hp t ht).2
  · rintro ⟨p, hc, hp⟩ t ht j hj'
    exact h.level_pos_on_of_le hreg hs
      (IsSolutionOn.mono (T := Ici a) (T' := Icc a t) hx Icc_subset_Ici_self)
      ⟨fun i h' ↦ (hi i h').le, ha⟩ hj' (hi _ hj') (r := p)
      (fun s hst ↦ (hp s hst.1).1) (fun _ ↦ boundedWeight_of_continuousOn hc t ht)
      (fun s hst ↦ (hp s hst.1).2) (fun _ _ ↦ le_rfl) t (right_mem_Icc.mpr ht)

end SafeAutonomyCBF.PACBF
