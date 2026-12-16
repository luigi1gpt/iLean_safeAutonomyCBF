module

public import ILeanSafeAutonomyCBF.Dynamics.TotalDerivative
public import ILeanSafeAutonomyCBF.HOCBF.Chain
public import ILeanSafeAutonomyCBF.Invariance.TimeVarying
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.LeftRightNhds

set_option linter.style.header false

/-!
# High order barrier functions (Definition 3.2 and Theorem 3.1)

We use space-time points (t, z). Gain α i corresponds to the book's α_{i+1}.
The last inequality in the definition is imposed only on the intersection.
Its persistence along an actual solution is a separate question.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace SafeAutonomyCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equation (3.3). Gains are total representatives, with class K properties
required only on their specified nonnegative domains. -/
def hobfPsi (F : ℝ × E → E) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ) : ℕ → ℝ × E → ℝ
  | 0 => b
  | i + 1 => fun p ↦ totalDerivative F (hobfPsi F b α i) p + α i (hobfPsi F b α i p)

/-- In (3.4) the set with index i + 1 is defined by ψᵢ, not ψᵢ₊₁. -/
def hobfSet (F : ℝ × E → E) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) :
    Set E := {z | 0 ≤ hobfPsi F b α i (t, z)}

/-- Intersection of the m sets in (3.4), with no sign constraint on ψₘ. -/
def hobfIntersection (F : ℝ × E → E) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ) (m : ℕ)
    (t : ℝ) : Set E := {z | ∀ i < m, z ∈ hobfSet F b α i t}

/-- Definition 3.2 with specified gains. Work with a C^m representative of b
at every time t ≥ a. Each differentiated level is explicitly differentiable
there, even if F lacks higher regularity. The bounded class K option covers
all nonnegative arguments encountered at the corresponding level. -/
structure IsHOBFWith (F : ℝ × E → E) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (a : ℝ) : Prop where
  pos : 0 < m
  smooth : ∀ t ≥ a, ∀ z, ContDiffAt ℝ m b (t, z)
  gain : ∀ i < m,
    (∃ d, IsClassK (α i) d ∧ DifferentiableOn ℝ (α i) (Ico 0 d) ∧
      ∀ t ≥ a, ∀ z, hobfPsi F b α i (t, z) < d) ∨
    (ClassKOn (α i) (Ici 0) ∧ DifferentiableOn ℝ (α i) (Ici 0))
  regular : ∀ i < m, ∀ t ≥ a, ∀ z, DifferentiableAt ℝ (hobfPsi F b α i) (t, z)
  top : ∀ t ≥ a, ∀ z ∈ hobfIntersection F b α m t, 0 ≤ hobfPsi F b α m (t, z)

/-- Existential version of Definition 3.2. The intersection depends on the
same witnesses and cannot be transferred to arbitrary different gains. -/
def IsHOBF (F : ℝ × E → E) (b : ℝ × E → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ α, IsHOBFWith F b α m a

variable {F : ℝ × E → E} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {m i : ℕ} {a t u : ℝ} {x : ℝ → E} {z : E}

/-- Initial level of the HOBF chain. -/
@[simp] theorem hobfPsi_zero : hobfPsi F b α 0 = b := rfl

/-- Unfold one step of the space-time recursion. -/
theorem hobfPsi_succ : hobfPsi F b α (i + 1) =
    fun p ↦ totalDerivative F (hobfPsi F b α i) p + α i (hobfPsi F b α i p) := rfl

/-- Membership tests exactly levels 0 through m − 1 at the given time. -/
theorem mem_hobfIntersection_iff :
    z ∈ hobfIntersection F b α m t ↔ ∀ i < m, 0 ≤ hobfPsi F b α i (t, z) := Iff.rfl

/-- The intersection of positive order implies the original output constraint. -/
theorem hobf_nonneg_of_mem (hm : 0 < m) (hz : z ∈ hobfIntersection F b α m t) :
    0 ≤ b (t, z) := hz 0 hm

namespace IsHOBFWith

/-- Normalization at zero holds on either class K domain. -/
theorem gain_zero (h : IsHOBFWith F b α m a) (hi : i < m) : α i 0 = 0 := by
  rcases h.gain i hi with ⟨_, hk, _⟩ | ⟨hk, _⟩
  · exact hk.2.zero
  · exact hk.zero

/-- Chain rule for a single level on any solution segment after the initial time. -/
theorem hasDerivWithinAt (h : IsHOBFWith F b α m a) {T : Set ℝ}
    (hx : IsSolutionOn F x T) (hi : i < m) (ht : t ∈ T) (hat : a ≤ t) :
    HasDerivWithinAt (fun s ↦ hobfPsi F b α i (s, x s))
      (hobfPsi F b α (i + 1) (t, x t) - α i (hobfPsi F b α i (t, x t))) T t := by
  rw [hobfPsi_succ, add_sub_cancel_right]
  exact hx.hasDerivWithinAt_totalDerivative ht (h.regular i hi t hat _)

/-- The interval version does not assume that the path remains in the intersection.
Only the values of the gains actually used below zero need a sign condition. -/
theorem mem_on (h : IsHOBFWith F b α m a) (hat : a ≤ t)
    (hx : IsSolutionOn F x (Icc t u)) (ht : x t ∈ hobfIntersection F b α m t)
    (hsign : ∀ i < m, ∀ s ∈ Icc t u, hobfPsi F b α i (s, x s) < 0 →
      α i (hobfPsi F b α i (s, x s)) ≤ 0)
    (htop : ∀ s ∈ Icc t u, 0 ≤ hobfPsi F b α m (s, x s)) :
    ∀ s ∈ Icc t u, x s ∈ hobfIntersection F b α m s := by
  have hall := hobf_chain_nonneg (y := fun i s ↦ hobfPsi F b α i (s, x s)) (α := α)
    (fun i hi s hs ↦ h.hasDerivWithinAt hx hi hs (hat.trans hs.1))
    (mem_hobfIntersection_iff.mp ht) hsign htop
  exact fun s hs i hi ↦ hall i hi s hs

/-- A sufficient version of Theorem 3.1. The last inequality holds along
each entire solution with the specified initial membership. -/
theorem forwardInvariant_of_along (h : IsHOBFWith F b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (htop : ∀ x, IsSolutionFrom F x a → x a ∈ hobfIntersection F b α m a →
      ∀ s ≥ a, 0 ≤ hobfPsi F b α m (s, x s)) :
    IsTimeVaryingInvariantFrom F (hobfIntersection F b α m) a := by
  intro x hx ha u hu
  exact h.mem_on le_rfl (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self) ha
    (fun i hi _ _ ↦ hsign i hi _) (fun s hs ↦ htop x hx ha s hs.1) u (right_mem_Icc.mpr hu)

/-- With signed extensions, the whole-path test is also necessary, by (3.5).
Quantification is restricted to the same safe-start solutions in both directions. -/
theorem forwardInvariant_iff_along (h : IsHOBFWith F b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0) :
    IsTimeVaryingInvariantFrom F (hobfIntersection F b α m) a ↔
      ∀ x, IsSolutionFrom F x a → x a ∈ hobfIntersection F b α m a →
        ∀ s ≥ a, 0 ≤ hobfPsi F b α m (s, x s) :=
  ⟨fun hsafe x hx ha s hs ↦ h.top s hs _ (hsafe x hx ha s hs),
    h.forwardInvariant_of_along hsign⟩

/-- Membership along a solution is closed on every finite prefix, since
only differentiable levels occur in the intersection. -/
theorem isClosed_membership (h : IsHOBFWith F b α m a) (hx : IsSolutionFrom F x a)
    (u : ℝ) : IsClosed {s | s ∈ Icc a u ∧ x s ∈ hobfIntersection F b α m s} := by
  have he : {s | s ∈ Icc a u ∧ x s ∈ hobfIntersection F b α m s} =
      ⋂ i : Fin m, {s | s ∈ Icc a u ∧ 0 ≤ hobfPsi F b α i.val (s, x s)} := by
    ext s
    rw [mem_iInter]
    constructor
    · rintro ⟨hs, hz⟩ i
      exact ⟨hs, hz i.val i.isLt⟩
    · intro hs
      exact ⟨(hs ⟨0, h.pos⟩).1, fun i hi ↦ (hs ⟨i, hi⟩).2⟩
  rw [he]
  refine isClosed_iInter fun i ↦ isClosed_Icc.isClosed_le continuousOn_const ?_
  intro s hs
  exact (h.hasDerivWithinAt (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    i.isLt hs hs.1).continuousWithinAt

private theorem right_nonneg {y : ℝ → ℝ} {v : ℝ}
    (hd : HasDerivWithinAt y v (Ici t) t)
    (hy : 0 < y t ∨ (y t = 0 ∧ 0 < v)) :
    ∃ u > t, ∀ s ∈ Icc t u, 0 ≤ y s := by
  rcases hy with hpos | ⟨hz, hpos⟩
  · obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (hd.continuousWithinAt (Ioi_mem_nhds hpos))
    exact ⟨w, hw, fun s hs ↦ (show 0 < y s from hsub hs).le⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hd
    obtain ⟨w, hw, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hd (Ioi_mem_nhds hpos))
    refine ⟨w, hw, fun s hs ↦ ?_⟩
    rcases hs.1.eq_or_lt with he | hlt
    · exact he ▸ hz.ge
    · have hslope : 0 < slope y t s := hsub ⟨hlt, hs.2⟩
      exact hz.ge.trans ((slope_nonneg_iff_of_le hlt.le).mp hslope.le)

/-- Exact local criterion for Theorem 3.1. Only lower gains (indices below
m − 1) need a sign rule. At a contact of the last constrained level, (3.5)
rules out a negative derivative, and a positive one gives immediate entry.
At a zero derivative the last level must persist locally on the right.
This is a trajectory criterion, not a purely pointwise Lie test. -/
theorem forwardInvariant_iff_tangency (h : IsHOBFWith F b α m a)
    (hsign : ∀ i < m - 1, ∀ r < (0 : ℝ), α i r ≤ 0) :
    IsTimeVaryingInvariantFrom F (hobfIntersection F b α m) a ↔
      ∀ x, IsSolutionFrom F x a → x a ∈ hobfIntersection F b α m a →
        ∀ t ≥ a, x t ∈ hobfIntersection F b α m t →
          hobfPsi F b α (m - 1) (t, x t) = 0 → hobfPsi F b α m (t, x t) = 0 →
            ∃ u > t, ∀ s ∈ Icc t u, 0 ≤ hobfPsi F b α (m - 1) (s, x s) := by
  have hm := h.pos
  have hlast : m - 1 < m := by omega
  constructor
  · intro hinv x hx ha t ht _ _ _
    obtain ⟨u, hu⟩ := exists_gt t
    exact ⟨u, hu, fun s hs ↦ hinv x hx ha s (ht.trans hs.1) _ hlast⟩
  · intro htan
    refine (isTimeVaryingInvariantFrom_iff_right_local
      (fun _ hx _ u _ ↦ h.isClosed_membership hx u)).mpr ?_
    intro x hx ha t ht hmem
    have hd := h.hasDerivWithinAt (IsSolutionOn.mono (T := Ici a) hx (Ici_subset_Ici.mpr ht))
      hlast (self_mem_Ici (a := t)) ht
    have hnear : ∃ u > t, ∀ s ∈ Icc t u, 0 ≤ hobfPsi F b α (m - 1) (s, x s) := by
      rcases (mem_hobfIntersection_iff.mp hmem _ hlast).eq_or_lt with hz | hp
      · rcases (h.top t ht _ hmem).eq_or_lt with he | hp
        · exact htan x hx ha t ht hmem hz.symm he.symm
        · refine right_nonneg hd (.inr ⟨hz.symm, ?_⟩)
          rwa [Nat.sub_add_cancel hm, ← hz, h.gain_zero hlast, sub_zero]
      · exact right_nonneg hd (.inl hp)
    obtain ⟨u, hu, hlastOn⟩ := hnear
    have hx' := IsSolutionOn.mono (T := Ici a) hx
      (show Icc t u ⊆ Ici a from fun _ hs ↦ ht.trans hs.1)
    have lower := hobf_chain_nonneg (m := m - 1)
      (y := fun i s ↦ hobfPsi F b α i (s, x s)) (α := α)
      (fun i hi _ hs ↦ h.hasDerivWithinAt hx' (hi.trans hlast) hs (ht.trans hs.1))
      (fun i hi ↦ hmem i (hi.trans hlast)) (fun i hi _ _ ↦ hsign i hi _) hlastOn
    refine ⟨u, hu, fun s hs i hi ↦ ?_⟩
    by_cases hlt : i < m - 1
    · exact lower i hlt s hs
    · obtain rfl : i = m - 1 := by omega
      exact hlastOn s hs

/-- Strict positivity of the top expression only where the last constrained
level is active removes all ambiguous contacts. It is sufficient, not necessary. -/
theorem forwardInvariant_of_strict (h : IsHOBFWith F b α m a)
    (hsign : ∀ i < m - 1, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hstrict : ∀ t ≥ a, ∀ z ∈ hobfIntersection F b α m t,
      hobfPsi F b α (m - 1) (t, z) = 0 → 0 < hobfPsi F b α m (t, z)) :
    IsTimeVaryingInvariantFrom F (hobfIntersection F b α m) a := by
  apply (h.forwardInvariant_iff_tangency hsign).mpr
  intro x _ _ t ht hmem hz he
  exact False.elim ((hstrict t ht _ hmem hz).ne' he)

/-- A local sufficient test that allows equality at a contact. Only near
simultaneous zeros of the last two levels do we ask for (3.5) beyond the
intersection, and only for times on or after the contact. -/
theorem forwardInvariant_of_local (h : IsHOBFWith F b α m a)
    (hsign : ∀ i < m, ∀ r < (0 : ℝ), α i r ≤ 0)
    (hlocal : ∀ t ≥ a, ∀ z ∈ hobfIntersection F b α m t,
      hobfPsi F b α (m - 1) (t, z) = 0 → hobfPsi F b α m (t, z) = 0 →
      ∀ᶠ p in 𝓝 (t, z), t ≤ p.1 → 0 ≤ hobfPsi F b α m p) :
    IsTimeVaryingInvariantFrom F (hobfIntersection F b α m) a := by
  have hlast : m - 1 < m := Nat.sub_lt h.pos Nat.zero_lt_one
  apply (h.forwardInvariant_iff_tangency fun i hi ↦ hsign i (hi.trans hlast)).mpr
  intro x hx _ t ht hmem hz he
  have hx' := IsSolutionOn.mono (T := Ici a) hx (Ici_subset_Ici.mpr ht)
  have hc : ContinuousWithinAt (fun s ↦ (s, x s)) (Ici t) t :=
    continuousWithinAt_id.prodMk (hx' t self_mem_Ici).continuousWithinAt
  have hev : ∀ᶠ s in 𝓝[≥] t, t ≤ s → 0 ≤ hobfPsi F b α m (s, x s) :=
    hc.eventually (hlocal t ht _ hmem hz he)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hev
  refine ⟨u, hu, fun s hs ↦ ?_⟩
  have hstay := h.mem_on ht (hx'.mono (show Icc t u ⊆ Ici t from Icc_subset_Ici_self))
    hmem (fun i hi _ _ ↦ hsign i hi _) (fun _ hr ↦ hsub hr hr.1)
  exact hstay s hs _ hlast

end IsHOBFWith

end SafeAutonomyCBF
