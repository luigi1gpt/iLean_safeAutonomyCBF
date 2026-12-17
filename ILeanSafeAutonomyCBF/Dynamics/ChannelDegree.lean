module

public import ILeanSafeAutonomyCBF.Dynamics.RelativeDegree
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Set.Finite.Lemmas

set_option linter.style.header false

/-!
# Relative degree by input channel (Definition 3.4)

The degree of a direction `e` records the first nonzero coefficient of that
direction in the drift iterates. It describes the output for an isolated
channel. Once another input has appeared, taking further time derivatives
in the full system can produce additional terms, including derivatives of
that input. No such terms are discarded by a formula for the full system here.

The ordered family `orders : ι → ℕ` retains channel labels and repetitions.
For coordinate controls use the coordinate directions indexed by `Fin q`.
A missing or degenerate channel need not admit a positive uniform order.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The drift rows of orders below `m` vanish in direction `e`, and row
`m` is nonzero in that direction everywhere in the nonempty region `D`. -/
structure HasChannelDegreeOn (S : ControlAffineSystem E U) (b : E → ℝ)
    (D : Set E) (e : U) (m : ℕ) : Prop where
  nonempty : D.Nonempty
  pos : 0 < m
  smooth : ∀ i < m, ∀ z ∈ D, DifferentiableAt ℝ (S.iteratedLieF b i) z
  lower : ∀ i, i + 1 < m → ∀ z ∈ D, S.lieG (S.iteratedLieF b i) z e = 0
  leading : ∀ z ∈ D, S.lieG (S.iteratedLieF b (m - 1)) z e ≠ 0

/-- Definition 3.4 for the specified family of input directions. A subfamily
can describe selected controls. To recover Definition 3.1 from the minimum,
the directions must detect the whole row. An empty family imposes no conditions. -/
def HasRelativeDegreeSetOn (S : ControlAffineSystem E U) (b : E → ℝ)
    (D : Set E) (dirs : ι → U) (orders : ι → ℕ) : Prop :=
  ∀ j, S.HasChannelDegreeOn b D (dirs j) (orders j)

variable {S : ControlAffineSystem E U} {b : E → ℝ} {D D' : Set E}
  {e : U} {m n i : ℕ} {dirs : ι → U} {orders : ι → ℕ}

namespace HasChannelDegreeOn

/-- Restrict a channel degree certificate to a nonempty subregion. -/
theorem mono (h : S.HasChannelDegreeOn b D e m) (hsub : D' ⊆ D) (hne : D'.Nonempty) :
    S.HasChannelDegreeOn b D' e m :=
  ⟨hne, h.pos, fun i hi z hz ↦ h.smooth i hi z (hsub hz),
    fun i hi z hz ↦ h.lower i hi z (hsub hz), fun z hz ↦ h.leading z (hsub hz)⟩

/-- Among the first `m` rows, exactly the last detects the chosen direction. -/
theorem input_ne_zero_iff (h : S.HasChannelDegreeOn b D e m) {z : E} (hz : z ∈ D)
    (hi : i < m) : S.lieG (S.iteratedLieF b i) z e ≠ 0 ↔ i + 1 = m := by
  constructor
  · intro hne
    exact le_antisymm hi (le_of_not_gt fun hlt ↦ hne (h.lower i hlt z hz))
  · intro he
    rw [show i = m - 1 by omega]
    exact h.leading z hz

/-- Two different scalar settings of one channel change the affine row exactly
at its first active order. Both inputs are ambient, possibly inadmissible. -/
theorem perturb_iff (h : S.HasChannelDegreeOn b D e m) {z : E} (hz : z ∈ D)
    (hi : i < m) (u : U) {a c : ℝ} (hac : a ≠ c) :
    let q := S.iteratedLieF b i
    S.lieF q z + S.lieG q z (u + a • e) ≠
      S.lieF q z + S.lieG q z (u + c • e) ↔ i + 1 = m := by
  intro q
  rw [← h.input_ne_zero_iff hz hi]
  simp only [map_add, map_smul, smul_eq_mul, ne_eq, add_right_inj]
  exact ⟨fun hne he ↦ hne (by rw [he, mul_zero, mul_zero]),
    fun hne he ↦ hac (mul_right_cancel₀ hne he)⟩

/-- The same channel has a unique degree even when certificates are given
on different regions meeting at just one point. -/
theorem unique_of_mem (h : S.HasChannelDegreeOn b D e m)
    (h' : S.HasChannelDegreeOn b D' e n) {z : E} (hz : z ∈ D) (hz' : z ∈ D') :
    m = n := by
  have hm := h.pos
  have hn := h'.pos
  rcases lt_trichotomy m n with hlt | he | hgt
  · exact False.elim (h.leading z hz (h'.lower (m - 1) (by omega) z hz'))
  · exact he
  · exact False.elim (h'.leading z hz' (h.lower (n - 1) (by omega) z hz))

/-- The degree of the chosen channel on a fixed region is unique. -/
theorem unique (h : S.HasChannelDegreeOn b D e m) (h' : S.HasChannelDegreeOn b D e n) :
    m = n := by
  obtain ⟨z, hz⟩ := h.nonempty
  exact h.unique_of_mem h' hz hz

variable {k : ℝ × E → ℝ} {x : ℝ → E} {T : Set ℝ} {t : ℝ}

/-- With only this channel active the actual derivatives below its degree
agree with the drift iterates along the given solution segment. -/
theorem iteratedDerivWithin_eq (h : S.HasChannelDegreeOn b D e m)
    (hx : IsSolutionOn (S.closedLoop (fun p ↦ k p • e)) x T) (hD : MapsTo x T D)
    (hT : UniqueDiffOn ℝ T) (hi : i < m) :
    EqOn (iteratedDerivWithin i (b ∘ x) T) (S.iteratedLieF b i ∘ x) T := by
  induction i with
  | zero =>
    rw [iteratedDerivWithin_zero, iteratedLieF_zero]
    exact fun _ _ ↦ rfl
  | succ i ih =>
    have he := ih (by omega)
    intro s hs
    rw [iteratedDerivWithin_succ, derivWithin_congr he (he hs)]
    have hd := hasDerivWithinAt_output hx hs (h.smooth i (by omega) _ (hD hs))
    rw [map_smul, h.lower i hi _ (hD hs), smul_zero, add_zero] at hd
    exact hd.derivWithin (hT s hs)

/-- The actual leading derivative for an isolated channel. The formula makes
no assertion about higher derivatives when other channels are also active. -/
theorem iteratedDerivWithin_leading (h : S.HasChannelDegreeOn b D e m)
    (hx : IsSolutionOn (S.closedLoop (fun p ↦ k p • e)) x T) (hD : MapsTo x T D)
    (hT : UniqueDiffOn ℝ T) (ht : t ∈ T) :
    iteratedDerivWithin m (b ∘ x) T t =
      S.iteratedLieF b m (x t) +
        S.lieG (S.iteratedLieF b (m - 1)) (x t) e * k (t, x t) := by
  have hm := h.pos
  have he := h.iteratedDerivWithin_eq hx hD hT (show m - 1 < m by omega)
  have hd := hasDerivWithinAt_output hx ht (h.smooth (m - 1) (by omega) _ (hD ht))
  rw [← iteratedLieF_succ, Nat.sub_add_cancel hm, map_smul, smul_eq_mul, mul_comm] at hd
  have hlast := (hd.congr he (he ht)).derivWithin (hT t ht)
  rwa [← iteratedDerivWithin_succ, Nat.sub_add_cancel hm] at hlast

end HasChannelDegreeOn

/-- Any certified channel order bounds the full row order from above, even
when only a proper subspace of inputs is inspected. -/
theorem HasRelativeDegreeOn.le_channel_degree (h : S.HasRelativeDegreeOn b D m)
    (hc : S.HasChannelDegreeOn b D e n) : m ≤ n := by
  obtain ⟨z, hz⟩ := h.nonempty
  have hn := hc.pos
  by_contra! hlt
  exact hc.leading z hz (by rw [h.lower (n - 1) (by omega) z hz, zero_apply])

namespace HasRelativeDegreeSetOn

/-- With the same channel labels, all entries are uniquely determined. -/
theorem unique {orders' : ι → ℕ} (h : S.HasRelativeDegreeSetOn b D dirs orders)
    (h' : S.HasRelativeDegreeSetOn b D dirs orders') : orders = orders' :=
  funext fun j ↦ (h j).unique (h' j)

private theorem row_zero (hspan : Submodule.span ℝ (range dirs) = ⊤)
    {L : U →L[ℝ] ℝ} (h : ∀ j, L (dirs j) = 0) : L = 0 := by
  have hker : Submodule.span ℝ (range dirs) ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  rw [hspan] at hker
  exact ContinuousLinearMap.ext fun u ↦ hker (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ U))

/-- Definition 3.1 is exactly the least order in Definition 3.4 when the
selected directions span the ambient input space. -/
theorem hasRelativeDegreeOn_iff_isLeast (h : S.HasRelativeDegreeSetOn b D dirs orders)
    (hspan : Submodule.span ℝ (range dirs) = ⊤) :
    S.HasRelativeDegreeOn b D m ↔ IsLeast (range orders) m := by
  constructor
  · intro hd
    have hle : ∀ j, m ≤ orders j := fun j ↦ hd.le_channel_degree (h j)
    refine ⟨?_, by rintro _ ⟨j, rfl⟩; exact hle j⟩
    obtain ⟨z, hz⟩ := hd.nonempty
    have hm := hd.pos
    by_contra hnot
    apply hd.leading z hz
    apply row_zero hspan
    intro j
    have hlt := lt_of_le_of_ne (hle j) (fun he ↦ hnot ⟨j, he.symm⟩)
    exact (h j).lower (m - 1) (by omega) z hz
  · rintro ⟨⟨j, rfl⟩, hmin⟩
    refine ⟨(h j).nonempty, (h j).pos, (h j).smooth, ?_, ?_⟩
    · intro i hi z hz
      exact row_zero hspan fun l ↦
        (h l).lower i (hi.trans_le (hmin (mem_range_self l))) z hz
    · intro z hz he
      exact (h j).leading z hz (by rw [he, zero_apply])

/-- For a finite nonempty family, the minimum gives the full row order under
spanning, and the maximum is an attained positive target order for (3.15). -/
theorem extrema [Finite ι] [Nonempty ι] (h : S.HasRelativeDegreeSetOn b D dirs orders)
    (hspan : Submodule.span ℝ (range dirs) = ⊤) :
    ∃ l r : ι, S.HasRelativeDegreeOn b D (orders l) ∧
      IsLeast (range orders) (orders l) ∧ IsGreatest (range orders) (orders r) := by
  obtain ⟨l, _, hl⟩ := Set.exists_min_image univ orders finite_univ univ_nonempty
  obtain ⟨r, _, hr⟩ := Set.exists_max_image univ orders finite_univ univ_nonempty
  have hmin : IsLeast (range orders) (orders l) := by
    refine ⟨mem_range_self l, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hl j (mem_univ _)
  refine ⟨l, r, (h.hasRelativeDegreeOn_iff_isLeast hspan).mpr hmin, hmin, mem_range_self r, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hr j (mem_univ _)

/-- For the choice of integrator depth `M - orders j`, precisely the channels
below the maximum need a positive depth, and every depth is less than `M`.
These arithmetic bounds alone do not certify a lifted system's degree. -/
theorem auxiliary_depth {M : ℕ} (h : S.HasRelativeDegreeSetOn b D dirs orders)
    (hmax : IsGreatest (range orders) M) (j : ι) :
    orders j + (M - orders j) = M ∧ M - orders j < M ∧
      (0 < M - orders j ↔ orders j < M) := by
  have hj := (h j).pos
  have hle := hmax.2 (mem_range_self j)
  omega

/-- With no labels the channel condition is vacuous, even on the empty region. -/
theorem of_isEmpty [IsEmpty ι] : S.HasRelativeDegreeSetOn b D dirs orders :=
  fun j ↦ isEmptyElim j

/-- A channel certificate witnesses a nonempty region as soon as a label exists. -/
theorem region_nonempty [Nonempty ι] (h : S.HasRelativeDegreeSetOn b D dirs orders) :
    D.Nonempty := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (h j).nonempty

/-- Positivity for any attained order, including a minimum or a maximum.
The membership witness supplies a label without a separate nonemptiness assumption. -/
theorem order_pos (h : S.HasRelativeDegreeSetOn b D dirs orders) (hm : m ∈ range orders) :
    0 < m := by
  obtain ⟨j, rfl⟩ := hm
  exact (h j).pos

end HasRelativeDegreeSetOn

end SafeAutonomyCBF.ControlAffineSystem
