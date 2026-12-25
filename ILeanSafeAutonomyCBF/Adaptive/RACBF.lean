module

public import ILeanSafeAutonomyCBF.Dynamics.Augmentation
public import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance

set_option linter.style.header false

/-! # Relaxation-adaptive control barrier functions (Definition 6.2)

The output r represents the first coordinate of the auxiliary plant.
E and Z are the plant and auxiliary state spaces. Both chains use the
same order m. The auxiliary admissible set is evaluated at the current
auxiliary state, even outside its high-order region.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.RACBF

/-- Fixed gains for the gap and the auxiliary HOCBF, numbered from zero. -/
structure Data (E Z : Type*) where
  m : ℕ
  b : E → ℝ
  r : Z → ℝ
  α : ℕ → ℝ → ℝ
  β : ℕ → ℝ → ℝ

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V) (D : Data E Z)

/-- (6.24) as an autonomous output on the joint state space. -/
def Data.margin (D : Data E Z) (p : ℝ × E × Z) : ℝ := D.b p.2.1 - D.r p.2.2

/-- (6.25) is A with output D.r. (6.26) is the block-diagonal plant. -/
def joint : ControlAffineSystem (E × Z) (U × V) :=
  S.augment A (ContinuousLinearMap.id ℝ U) 0 S.inputs S.closed_inputs

/-- (6.27), retaining the auxiliary plant's own input restriction. -/
def auxInputs (t : ℝ) (z : Z) : Set V :=
  A.hocbfInputs (D.r ∘ Prod.snd) D.β D.m (t, z)

/-- (6.28), levels strictly below m. The last level uses the actual control. -/
def psi := (joint S A).hocbfPsi D.margin D.α

/-- Exactly the intersection (6.29), without imposing any auxiliary initial levels. -/
def region := (joint S A).hocbfRegion D.margin D.α D.m

/-- Auxiliary initial levels, including r itself. -/
def auxRegion := A.hocbfRegion (D.r ∘ Prod.snd) D.β D.m

/-- Joint region used for the strengthened safety theorem. -/
def safe (t : ℝ) : Set (E × Z) := {y ∈ region S A D t | y.2 ∈ auxRegion A D t}

/-- Domain of the supremum in (6.30). -/
def decisions (t : ℝ) (z : Z) : Set (U × V) := S.inputs ×ˢ auxInputs A D t z

/-- (6.30), using the actual last derivative of the margin. -/
def value (t : ℝ) (y : E × Z) := (joint S A).hocbfValue D.margin D.α D.m (t, y)

/-- A single executable decision satisfies both rows. -/
def inputs (t : ℝ) (y : E × Z) : Set (U × V) :=
  {w ∈ decisions S A D t y.2 | 0 ≤ value S A D t y w}

/-- Definition 6.2 with fixed gains and explicit derivative hypotheses.
The supremum is over U × U₀ on the original region, not just safe starts. -/
structure IsRACBFWith (a : ℝ) : Prop where
  degree : S.HasRelativeDegreeOn D.b univ D.m
  aux : A.IsHOCBFWith (D.r ∘ Prod.snd) D.β D.m a
  main : (joint S A).HasHOCBFChain D.margin D.α D.m a
  smooth : ∀ i, i + 1 < D.m → ContDiffOn ℝ (D.m - (i + 1)) (D.α i) (Ici 0)
  sup_nonneg : ∀ t ≥ a, ∀ y ∈ region S A D t, (0 : EReal) ≤
    ⨆ w : decisions S A D t y.2, (value S A D t y w : EReal)

/-- Definition 6.2 with existential gain witnesses. -/
def IsRACBF (b : E → ℝ) (r : Z → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ α β, IsRACBFWith S A ⟨m, b, r, α, β⟩ a

/-- A sufficient negative-side condition on both gain families. -/
structure Signs (D : Data E Z) : Prop where
  main : ∀ i < D.m, ∀ s < (0 : ℝ), D.α i s ≤ 0
  aux : ∀ i < D.m, ∀ s < (0 : ℝ), D.β i s ≤ 0

variable {S A D} {a t : ℝ} {y : E × Z} {w : U × V}

/-- A selected pair is also admissible for the ordinary joint HOCBF. -/
theorem mem_inputs_iff :
    w ∈ inputs S A D t y ↔
    w ∈ (joint S A).hocbfInputs D.margin D.α D.m (t, y) ∧ w.2 ∈ auxInputs A D t y.2 := by
  exact ⟨fun h ↦ ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, h.1.2⟩,
    fun h ↦ ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩⟩

theorem sup_nonneg_of_mem (hw : w ∈ inputs S A D t y) :
    (0 : EReal) ≤ ⨆ v : decisions S A D t y.2, (value S A D t y v : EReal) :=
  le_iSup_of_le (⟨w, hw.1⟩ : decisions S A D t y.2) (EReal.coe_nonneg.mpr hw.2)

/-- With a compact joint decision set, the supremum gives an attaining
pair. This is a pointwise conclusion and need not give a feedback. -/
theorem IsRACBFWith.exists_isMaxOn (h : IsRACBFWith S A D a) (ht : a ≤ t)
    (hy : y ∈ region S A D t) (hc : IsCompact (decisions S A D t y.2)) :
    ∃ v ∈ inputs S A D t y, IsMaxOn (value S A D t y) (decisions S A D t y.2) v := by
  have hs := h.sup_nonneg t ht y hy
  obtain ⟨v, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hcont : Continuous (value S A D t y) :=
    continuous_const.add ((joint S A).timeLieG _ _).continuous
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨v, v.property⟩ hcont.continuousOn
  exact ⟨u, ⟨hu, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun w : decisions S A D t y.2 ↦
      EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm w w.property)))⟩, hm⟩

/-- Dropping the auxiliary row enlarges the joint input domain. -/
theorem IsRACBFWith.margin_hocbf (h : IsRACBFWith S A D a) :
    (joint S A).IsHOCBFWith D.margin D.α D.m a := by
  refine ⟨h.main, fun t ht y hy ↦ (h.sup_nonneg t ht y hy).trans ?_⟩
  refine iSup_le fun v ↦ ?_
  exact le_iSup (fun u : (joint S A).inputs ↦
    ((joint S A).hocbfValue D.margin D.α D.m (t, y) u : EReal))
    ⟨v.val, v.property.1, v.property.2.1⟩

/-- Derivatives needed to split O into the autonomous lower-order Lie terms. -/
def Expandable (B : ControlAffineSystem E U) (c : E → ℝ) (γ : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ i j, i + j + 1 < m →
    Differentiable ℝ (B.iteratedLieF (γ i ∘ B.autonomousPsi c γ i) j)

/-- For autonomous data the recursive last row is the Lie expansion of
(6.27) and (6.30), with no time terms in O. -/
theorem value_eq_expansion {c : E → ℝ} {γ : ℕ → ℝ → ℝ} {m : ℕ}
    (h : S.HasHOCBFChain (c ∘ Prod.snd) γ m a) (he : Expandable S c γ m)
    (ht : a ≤ t) (x : E) (u : U) :
    S.hocbfValue (c ∘ Prod.snd) γ m (t, x) u = S.autonomousValue c γ m x u := by
  have hd (j : ℕ) (hj : j < m) : Differentiable ℝ (S.iteratedLieF c j) := by
    intro z
    have hp := h.degree.smooth j hj (a, z) ⟨le_rfl, mem_univ _⟩
    rw [iteratedTotalF_autonomous] at hp
    exact hp.comp (f := fun w : E ↦ (a, w)) (g := S.iteratedLieF c j ∘ Prod.snd) z
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a z).differentiableAt
  rw [← bookValue_autonomous S c γ h.degree.pos (t, x) u]
  apply hocbfValue_autonomous_eq_bookValue hd he _ h.degree.pos
  rw [h.last t ht, iteratedTotalF_autonomous]
  rfl

/-- The exact test for an implemented pair of expanded rows. -/
theorem IsRACBFWith.expanded_iff (h : IsRACBFWith S A D a)
    (he : Expandable (joint S A) (fun y ↦ D.b y.1 - D.r y.2) D.α D.m)
    (hr : Expandable A D.r D.β D.m) (ht : a ≤ t) :
    w ∈ inputs S A D t y ↔
      w.1 ∈ S.inputs ∧ w.2 ∈ A.inputs ∧
      0 ≤ A.autonomousValue D.r D.β D.m y.2 w.2 ∧
      0 ≤ (joint S A).autonomousValue (fun z ↦ D.b z.1 - D.r z.2) D.α D.m y w := by
  rw [← value_eq_expansion h.aux.chain hr ht, ← value_eq_expansion h.main he ht]
  exact ⟨fun hw ↦ ⟨hw.1.1, hw.1.2.1, hw.1.2.2, hw.2⟩,
    fun hw ↦ ⟨⟨hw.1, hw.2.1, hw.2.2.1⟩, hw.2.2.2⟩⟩
end SafeAutonomyCBF.RACBF
