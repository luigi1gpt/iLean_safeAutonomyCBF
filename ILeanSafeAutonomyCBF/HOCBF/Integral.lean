module

public import ILeanSafeAutonomyCBF.Dynamics.Augmentation
public import ILeanSafeAutonomyCBF.Dynamics.ChannelDegree
public import ILeanSafeAutonomyCBF.HOCBF.AuxiliaryBounds

set_option linter.style.header false

/-!
# Integral high order barriers (Definition 3.5)

Use the recursion on the actual augmented field, including the dependence
of its drift on the integrated controls. This specifies the remainder of
(3.16) without a formal order symbol. The domain in (3.19) varies with the
auxiliary state. It is not the fixed input set of the augmented system.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A choice of auxiliary dynamics, direct input domain and original channel
reconstruction. Compatibility with the original input bounds is explicit. -/
structure IntegralExtension (S : ControlAffineSystem E U) (Z N V ι : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  aux : ControlAffineSystem Z V
  direct : Set N
  closed : IsClosed direct
  R : N →L[ℝ] U
  J : Z →L[ℝ] U
  bounds : AuxiliaryBounds Z ι
  admissible : ∀ n ∈ direct, ∀ z ∈ bounds.box, R n + J z ∈ S.inputs

/-- Lift the original output, ignoring time and the auxiliary coordinates. -/
def integralOutput {Z : Type*} (b : E → ℝ) (p : ℝ × E × Z) : ℝ := b p.2.1

variable {Z N V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {S : ControlAffineSystem E U}

namespace IntegralExtension

variable (W : IntegralExtension S Z N V ι)

/-- Dynamics of (2.11) and (3.15) with decision variables (uₙ, ν). -/
def system : ControlAffineSystem (E × Z) (N × V) :=
  S.augment W.aux W.R W.J W.direct W.closed

/-- The exact decision domain in (3.19), before testing the main barrier. -/
def domain (p : ℝ × E × Z) : Set (N × V) :=
  W.direct ×ˢ W.bounds.inputs W.aux (p.1, p.2.2)

/-- The selected pair must pass the full (3.16), not just its supremum. -/
def inputs (b : E → ℝ) (α : ℕ → ℝ → ℝ) (m : ℕ) (p : ℝ × E × Z) : Set (N × V) :=
  {w ∈ W.domain p | 0 ≤ W.system.hocbfValue (integralOutput b) α m p w}

/-- Definition 3.5 with witnesses retained. The order of the lifted output
and each bound chain must actually be verified on the augmented and auxiliary
dynamics respectively. No inference of these orders from channel counts. -/
structure IsIHOCBFWith (b : E → ℝ) (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop where
  chain : W.system.HasHOCBFChain (integralOutput b) α m a
  bounds : W.bounds.HasChains W.aux a
  shorter : ∀ j, W.bounds.order j < m
  sup_nonneg : ∀ t ≥ a, ∀ y ∈ W.system.hocbfRegion (integralOutput b) α m t,
    (0 : EReal) ≤ ⨆ w : W.domain (t, y),
      (W.system.hocbfValue (integralOutput b) α m (t, y) w : EReal)

variable {W} {b : E → ℝ} {α : ℕ → ℝ → ℝ} {m : ℕ} {a t : ℝ}
  {y : E × Z} {p : ℝ × E × Z}

/-- The usual augmented HOCBF input test is a necessary part of the joint test. -/
theorem inputs_subset :
    W.inputs b α m p ⊆ W.system.hocbfInputs (integralOutput b) α m p :=
  fun _ h ↦ ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-- In (3.16) the *new* controls are affine. Neither the drift nor the
coefficient of the integrated input may be held fixed during differentiation. -/
theorem value_split (W : IntegralExtension S Z N V ι) (b : E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E × Z) (n : N) (v : V) :
    W.system.hocbfValue (integralOutput b) α m p (n, v) =
      W.system.hocbfPsi (integralOutput b) α m p +
      W.system.timeLieG (W.system.hocbfPsi (integralOutput b) α (m - 1)) p (n, 0) +
      W.system.timeLieG (W.system.hocbfPsi (integralOutput b) α (m - 1)) p (0, v) := by
  rw [ControlAffineSystem.hocbfValue, add_assoc, ← map_add]
  simp

/-- Actual joint choices on the whole intersection imply (3.19). -/
theorem isIHOCBFWith_of_inputs
    (hc : W.system.HasHOCBFChain (integralOutput b) α m a)
    (hb : W.bounds.HasChains W.aux a) (hl : ∀ j, W.bounds.order j < m)
    (hsel : ∀ t ≥ a, ∀ y ∈ W.system.hocbfRegion (integralOutput b) α m t,
      ∃ w, w ∈ W.inputs b α m (t, y)) : W.IsIHOCBFWith b α m a := by
  refine ⟨hc, hb, hl, fun s hs z hz ↦ ?_⟩
  obtain ⟨u, hu, hv⟩ := hsel s hs z hz
  exact le_iSup_of_le (⟨u, hu⟩ : W.domain (s, z)) (EReal.coe_nonneg.mpr hv)

/-- Compactness is required only for this particular state-dependent decision
domain. No regularity of the maximizing choice as a feedback follows. -/
theorem IsIHOCBFWith.exists_isMaxOn (h : W.IsIHOCBFWith b α m a)
    (ht : a ≤ t) (hy : y ∈ W.system.hocbfRegion (integralOutput b) α m t)
    (hc : IsCompact (W.domain (t, y))) :
    ∃ w ∈ W.inputs b α m (t, y),
      IsMaxOn (W.system.hocbfValue (integralOutput b) α m (t, y)) (W.domain (t, y)) w := by
  have hs := h.sup_nonneg t ht y hy
  obtain ⟨u, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hcont : Continuous (W.system.hocbfValue (integralOutput b) α m (t, y)) :=
    continuous_const.add (W.system.timeLieG _ _).continuous
  obtain ⟨v, hv, hm⟩ := hc.exists_isMaxOn ⟨u, u.property⟩ hcont.continuousOn
  exact ⟨v, ⟨hv, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun r : W.domain (t, y) ↦
      EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm r r.property)))⟩, hm⟩

/-- The supremum over the possibly smaller domain of (3.19) suffices for
the ordinary certificate on the augmentation. The converse loses (3.18). -/
theorem IsIHOCBFWith.toHOCBFWith (h : W.IsIHOCBFWith b α m a) :
    W.system.IsHOCBFWith (integralOutput b) α m a := by
  refine ⟨h.chain, fun s hs z hz ↦ (h.sup_nonneg s hs z hz).trans (iSup_le fun u ↦ ?_)⟩
  exact le_iSup_of_le (⟨u.val, u.property.1, u.property.2.1⟩ : W.system.inputs) le_rfl

end IntegralExtension

/-- Definition 3.5 for a specified family of direct and integrated channels.
The maximal order is checked on the original domain. Each integrated channel
has the indicated deficit. The extension, auxiliary gains and main gains are
existential witnesses. Use the witness form for statements about controllers. -/
def ControlAffineSystem.IsIHOCBF (S : ControlAffineSystem E U)
    (Z N V : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    (b : E → ℝ) (D : Set E) (dirs : κ ⊕ ι → U) (m : ℕ) (a : ℝ) : Prop :=
  ∃ (r : κ ⊕ ι → ℕ) (W : IntegralExtension S Z N V ι) (α : ℕ → ℝ → ℝ),
    S.HasRelativeDegreeSetOn b D dirs r ∧ IsGreatest (range r) m ∧
    (∀ j, r (.inl j) = m) ∧ (∀ j, r (.inr j) + W.bounds.order j = m) ∧
    (∃ c : κ → N → ℝ, ∀ n, W.R n = ∑ j, c j n • dirs (.inl j)) ∧
    (∀ z, W.J z = ∑ j, W.bounds.coord j z • dirs (.inr j)) ∧
    W.IsIHOCBFWith b α m a

/-- In the original channel family of Definition 3.5 the maximum is attained.
An integrated channel has a positive auxiliary order, so the maximum must be
attained by a direct channel. This does not assert that its direction is
retained by the chosen reconstruction. -/
theorem ControlAffineSystem.IsIHOCBF.exists_direct_channel
    {S : ControlAffineSystem E U} {Z N V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    {b : E → ℝ} {D : Set E} {dirs : κ ⊕ ι → U} {m : ℕ} {a : ℝ}
    (h : S.IsIHOCBF Z N V b D dirs m a) :
    ∃ j : κ, S.HasChannelDegreeOn b D (dirs (.inl j)) m := by
  obtain ⟨r, W, _, hd, hmax, _, hdepth, _, _, hc⟩ := h
  obtain ⟨j, hj⟩ := hmax.1
  cases j with
  | inl j => exact ⟨j, hj ▸ hd (.inl j)⟩
  | inr j =>
    have hpos := (hc.bounds j false).degree.pos
    exact False.elim ((Nat.lt_add_of_pos_right hpos).ne ((hdepth j).trans hj.symm).symm)

end SafeAutonomyCBF
