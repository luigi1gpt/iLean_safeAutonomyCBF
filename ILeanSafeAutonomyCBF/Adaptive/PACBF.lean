module

public import ILeanSafeAutonomyCBF.Adaptive.WeightedChain
public import ILeanSafeAutonomyCBF.Dynamics.Augmentation
public import ILeanSafeAutonomyCBF.HOCBF.ForwardInvariance
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Parameter-adaptive control barrier functions (Section 6.2)

The auxiliary plant A collects the blocks of (6.9). Output j reads the first
coordinate of block j, or any output of the same certified relative degree.
The last weight r is a parameter, not a state to be differentiated. The
printed expansion and the actual derivative have distinct interfaces.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.PACBF

/-- Zero-based data. Only p₀ through p_{m-2} have auxiliary dynamics;
β j is the complete auxiliary HOCBF gain family for output p j. -/
structure Data (E Z : Type*) where
  m : ℕ
  b : E → ℝ
  p : ℕ → Z → ℝ
  α : ℕ → ℝ → ℝ
  β : ℕ → ℕ → ℝ → ℝ

variable {E U Z V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (S : ControlAffineSystem E U) (A : ControlAffineSystem Z V) (D : Data E Z)

/-- (6.10). Keep the plant input and the entire auxiliary decision separate. -/
def joint : ControlAffineSystem (E × Z) (U × V) :=
  S.augment A (ContinuousLinearMap.id ℝ U) 0 S.inputs S.closed_inputs

/-- (6.6) below the last row. Drift differentiation acts on both components.
Only levels strictly below m are used. -/
def psi : ℕ → E × Z → ℝ
  | 0 => D.b ∘ Prod.fst
  | j + 1 => fun y ↦ (joint S A).lieF (psi j) y + D.p j y.2 * D.α j (psi j y)

/-- (6.7) on one state space, pulling C₁ back by the first projection. -/
def region : Set (E × Z) := {y | ∀ j < D.m, 0 ≤ psi S A D j y}

/-- Every lower auxiliary level, including the penalty itself. -/
def auxRegion (t : ℝ) : Set Z :=
  {z | ∀ j, j + 1 < D.m →
    z ∈ A.hocbfRegion (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) t}

/-- Joint safe starts used in the repaired theorem. -/
def safe (t : ℝ) : Set (E × Z) := {y ∈ region S A D | y.2 ∈ auxRegion A D t}

/-- (6.11) with full auxiliary derivatives. The same ν must pass every test. -/
def decisions (t : ℝ) (z : Z) : Set (U × V) :=
  {w | w.1 ∈ S.inputs ∧ w.2 ∈ A.inputs ∧ ∀ j, j + 1 < D.m →
    w.2 ∈ A.hocbfInputs (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) (t, z)}

/-- True last derivative plus the last weighted gain in (6.6). -/
def value (y : E × Z) (r : ℝ) (w : U × V) : ℝ :=
  let q := psi S A D (D.m - 1)
  (joint S A).lieF q y + (joint S A).lieG q y w + r * D.α (D.m - 1) (q y)

/-- The physical and auxiliary drift terms displayed outside O in (6.12). -/
def leadingDrift (y : E × Z) : ℝ :=
  S.iteratedLieF D.b D.m y.1 + ∑ j ∈ Finset.range (D.m - 1),
    A.iteratedLieF (D.p j) (D.m - (j + 1)) y.2 * D.α j (psi S A D j y)

/-- The displayed input terms in (6.12). For separate blocks the auxiliary
row reads only its own coordinate of ν. -/
def leadingInput (y : E × Z) (w : U × V) : ℝ :=
  S.lieG (S.iteratedLieF D.b (D.m - 1)) y.1 w.1 +
    ∑ j ∈ Finset.range (D.m - 1),
      A.lieG (A.iteratedLieF (D.p j) (D.m - (j + 2))) y.2 w.2 * D.α j (psi S A D j y)

/-- Canonical drift-only remainder. An independently expanded O must be
checked against this function; it cannot absorb a missing control term. -/
def remainder (y : E × Z) : ℝ :=
  (joint S A).lieF (psi S A D (D.m - 1)) y - leadingDrift S A D y

/-- (6.12) and (6.14) with an explicitly supplied drift remainder. -/
def printed (O : E × Z → ℝ) (y : E × Z) (r : ℝ) (w : U × V) : ℝ :=
  leadingDrift S A D y + leadingInput S A D y w + O y +
    r * D.α (D.m - 1) (psi S A D (D.m - 1) y)

/-- The reading of (6.13) with the same lower recursion and the same last
gain, after grouping the auxiliary terms. Its final factor is one. -/
def unweighted (O : E × Z → ℝ) (y : E × Z) (w : U × V) : ℝ :=
  printed S A D O y 1 w

/-- (6.14) for a specified terminal parameter and a specified row. -/
def inputs (row : E × Z → ℝ → U × V → ℝ) (t : ℝ) (y : E × Z) (r : ℝ) : Set (U × V) :=
  {w ∈ decisions S A D t y.2 | 0 ≤ row y r w}

/-- Definition 6.1 with fixed witnesses. Quantify over *every* r ≥ 0.
Use the original intersection for the supremum, not the narrower safe starts.
The gains here use the entire nonnegative ray. -/
structure IsPACBFWith (row : E × Z → ℝ → U × V → ℝ) (a : ℝ) : Prop where
  degree : S.HasRelativeDegreeOn D.b univ D.m
  aux : ∀ j, j + 1 < D.m →
    A.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) a
  gain : ∀ j < D.m, ClassKOn (D.α j) (Ici 0)
  smooth : ∀ j, j + 1 < D.m → ContDiffOn ℝ (D.m - (j + 1)) (D.α j) (Ici 0)
  sup_nonneg : ∀ t ≥ a, ∀ y ∈ region S A D, ∀ r : ℝ, 0 ≤ r →
    (0 : EReal) ≤ ⨆ w : decisions S A D t y.2, (row y r w : EReal)

/-- Restricted variant of Definition 6.1. Only the supremum domain changes:
all lower auxiliary levels must hold as well as (6.7). Keep the gains,
decision set and universal quantifier over terminal weights unchanged. -/
structure IsPACBFOnSafeWith (row : E × Z → ℝ → U × V → ℝ) (a : ℝ) : Prop where
  degree : S.HasRelativeDegreeOn D.b univ D.m
  aux : ∀ j, j + 1 < D.m →
    A.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) a
  gain : ∀ j < D.m, ClassKOn (D.α j) (Ici 0)
  smooth : ∀ j, j + 1 < D.m → ContDiffOn ℝ (D.m - (j + 1)) (D.α j) (Ici 0)
  sup_nonneg : ∀ t ≥ a, ∀ y ∈ safe S A D t, ∀ r : ℝ, 0 ≤ r →
    (0 : EReal) ≤ ⨆ w : decisions S A D t y.2, (row y r w : EReal)

/-- (6.12) for fixed gain witnesses and an independently specified O.
Use the row identity or the domination theorem to transfer safety. -/
def IsBookPACBFWith (O : E × Z → ℝ) (a : ℝ) : Prop :=
  IsPACBFWith S A D (printed S A D O) a

/-- Existential gain formulation using the actual recursive derivative. -/
def IsPACBF (b : E → ℝ) (p : ℕ → Z → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ α β, let W : Data E Z := ⟨m, b, p, α, β⟩; IsPACBFWith S A W (value S A W) a

/-- Analytic conditions for the recursive drift levels to represent the
true lower derivatives. No input cancellation is required on the last row. -/
structure Regular : Prop where
  diff : ∀ j < D.m, Differentiable ℝ (psi S A D j)
  lower : ∀ j, j + 1 < D.m → ∀ y, (joint S A).lieG (psi S A D j) y = 0

/-- Correct sign extensions for the plant and all auxiliary gains. -/
structure Signs (D : Data E Z) : Prop where
  main : ∀ j < D.m, ∀ x : ℝ, x < 0 → D.α j x ≤ 0
  aux : ∀ j, j + 1 < D.m → ∀ i < D.m - (j + 1), ∀ x : ℝ, x < 0 → D.β j i x ≤ 0

variable {S A D} {a d t : ℝ} {y : ℝ → E × Z} {r : ℝ → ℝ}
  {k : ℝ × (E × Z) → U × V} {row : E × Z → ℝ → U × V → ℝ}

/-- Restriction preserves the chosen gains and the tested row. -/
theorem IsPACBFWith.onSafe (h : IsPACBFWith S A D row a) :
    IsPACBFOnSafeWith S A D row a :=
  ⟨h.degree, h.aux, h.gain, h.smooth, fun t ht z hz ↦ h.sup_nonneg t ht z hz.1⟩

/-- Extending a restricted certificate requires exactly the missing tests
where an auxiliary lower level fails, with the same gains and row. -/
theorem IsPACBFOnSafeWith.full_iff (h : IsPACBFOnSafeWith S A D row a) :
    IsPACBFWith S A D row a ↔
      ∀ t ≥ a, ∀ z ∈ region S A D, z.2 ∉ auxRegion A D t → ∀ c : ℝ, 0 ≤ c →
        (0 : EReal) ≤ ⨆ w : decisions S A D t z.2, (row z c w : EReal) := by
  refine ⟨fun H t ht z hz _ ↦ H.sup_nonneg t ht z hz, fun outside ↦
    ⟨h.degree, h.aux, h.gain, h.smooth, ?_⟩⟩
  intro t ht z hz
  by_cases ha : z.2 ∈ auxRegion A D t
  · exact h.sup_nonneg t ht z ⟨hz, ha⟩
  · exact outside t ht z hz ha

/-- (6.12) equals the recursive row for all ambient decisions exactly when
both the drift remainder and the displayed input row are correct. -/
theorem printed_eq_value_iff (O : E × Z → ℝ) (z : E × Z) (c : ℝ) :
    (∀ w, printed S A D O z c w = value S A D z c w) ↔
    O z = remainder S A D z ∧
    ∀ w, leadingInput S A D z w = (joint S A).lieG (psi S A D (D.m - 1)) z w := by
  have hzero : leadingInput S A D z 0 = 0 := by simp [leadingInput]
  simp only [printed, value, remainder]
  constructor
  · intro h
    have hz := h 0
    rw [hzero, map_zero] at hz
    have he := add_right_cancel hz
    rw [add_zero, add_zero] at he
    refine ⟨eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he), fun w ↦ ?_⟩
    have hw := add_right_cancel (h w)
    rw [add_right_comm, he] at hw
    exact add_left_cancel hw
  · rintro ⟨he, hw⟩ w
    rw [he, hw w]
    ring

/-- In the same-gain reading of (6.13), omitting the last weight changes
the value unless the weight is one or the terminal gain vanishes. -/
theorem unweighted_eq_printed_iff (O : E × Z → ℝ) (z : E × Z) (c : ℝ) (w : U × V) :
    unweighted S A D O z w = printed S A D O z c w ↔
    c = 1 ∨ D.α (D.m - 1) (psi S A D (D.m - 1) z) = 0 := by
  simp only [unweighted, printed, add_right_inj]
  rw [← sub_eq_zero, ← sub_mul, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- A single actual choice witnesses the supremum at that point. -/
theorem sup_nonneg_of_mem {z : E × Z} {c : ℝ} {w : U × V}
    (hw : w ∈ inputs S A D row t z c) :
    (0 : EReal) ≤ ⨆ v : decisions S A D t z.2, (row z c v : EReal) :=
  le_iSup_of_le (⟨w, hw.1⟩ : decisions S A D t z.2) (EReal.coe_nonneg.mpr hw.2)

/-- Compactness and continuity suffice for a maximizing joint decision.
This is pointwise and gives neither a feedback nor a solution. -/
theorem IsPACBFWith.exists_isMaxOn (h : IsPACBFWith S A D row a)
    {z : E × Z} {c : ℝ} (ht : a ≤ t) (hz : z ∈ region S A D) (hc : 0 ≤ c)
    (hcompact : IsCompact (decisions S A D t z.2))
    (hcont : ContinuousOn (row z c) (decisions S A D t z.2)) :
    ∃ w ∈ inputs S A D row t z c, IsMaxOn (row z c) (decisions S A D t z.2) w := by
  have hs := h.sup_nonneg t ht z hz c hc
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  obtain ⟨u, hu, hm⟩ := hcompact.exists_isMaxOn ⟨w, w.property⟩ hcont
  exact ⟨u, ⟨hu, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun v : decisions S A D t z.2 ↦
      EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property)))⟩, hm⟩

/-- Every safe augmented state has safe physical output and nonnegative
auxiliary penalties. Each auxiliary chain has positive order. -/
theorem safe_outputs (hm : 0 < D.m) {z : E × Z} (hz : z ∈ safe S A D t) :
    0 ≤ D.b z.1 ∧ ∀ j, j + 1 < D.m → 0 ≤ D.p j z.2 := by
  refine ⟨hz.1 0 hm, fun j hj ↦ ?_⟩
  exact mem_hocbfRegion_iff.mp (hz.2 j hj) 0 (by omega)

private theorem aux_on_of_chains
    (haux : ∀ j, j + 1 < D.m →
      A.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) a)
    (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : (y a).2 ∈ auxRegion A D a)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ decisions S A D t (y t).2) :
    ∀ t ∈ Icc a d, (y t).2 ∈ auxRegion A D t := by
  have hz : IsSolutionOn (A.closedLoop (auxFeedback k y)) (fun s ↦ (y s).2) (Icc a d) :=
    solutionOn_augment_snd (S := S) (A := A) (R := ContinuousLinearMap.id ℝ U)
      (J := 0) (Un := S.inputs) (hUn := S.closed_inputs) hx
  intro t ht j hj
  exact (haux j hj).chain.mem_on le_rfl hz (ha j hj)
    (fun i hi _ _ ↦ hs.aux j hj i hi _) (fun s hst _ ↦ ((hu s hst).2.2 j hj).2) t ht

/-- The full set of auxiliary initials and the executed (6.11) preserve
every auxiliary level, even when some penalties reach zero. -/
theorem IsPACBFWith.aux_on (h : IsPACBFWith S A D row a) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : (y a).2 ∈ auxRegion A D a)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ decisions S A D t (y t).2) :
    ∀ t ∈ Icc a d, (y t).2 ∈ auxRegion A D t :=
  aux_on_of_chains h.aux hs hx ha hu

/-- Safety on a given interval with the true last row. Differentiate each
lower level along the joint solution and propagate from m down to zero. -/
theorem Regular.region_on (h : Regular S A D) (hm : 0 < D.m) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ region S A D)
    (hp : ∀ j, j + 1 < D.m → ∀ t ∈ Icc a d, 0 ≤ D.p j (y t).2)
    (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, 0 ≤ value S A D (y t) (r t) (k (t, y t))) :
    ∀ t ∈ Icc a d, y t ∈ region S A D := by
  let Y := fun j t ↦ if j < D.m then psi S A D j (y t)
    else value S A D (y t) (r t) (k (t, y t))
  let P := fun j t ↦ if j + 1 < D.m then D.p j (y t).2 else r t
  let dy := fun j t ↦ (joint S A).lieF (psi S A D j) (y t) +
    (joint S A).lieG (psi S A D j) (y t) (k (t, y t))
  have hder : ∀ j < D.m, ∀ t ∈ Icc a d, HasDerivWithinAt (Y j) (dy j t) (Icc a d) t := by
    intro j hj t ht
    simp only [Y, ite_eq_left hj]
    exact hasDerivWithinAt_output hx ht (h.diff j hj _)
  have hstep : ∀ j < D.m, ∀ t ∈ Icc a d,
      Y (j + 1) t = dy j t + P j t * D.α j (Y j t) := by
    intro j hj t _
    by_cases hj' : j + 1 < D.m
    · simp only [Y, P, dy, ite_eq_left hj, ite_eq_left hj', h.lower j hj', zero_apply, add_zero]
      rw [psi]
    · simp only [Y, P, dy, ite_eq_left hj, ite_eq_right hj']
      rw [show j = D.m - 1 by omega]
      rfl
  have hall := weightedChain_nonneg (p := P)
    (fun j hj ↦ by simpa only [Y, ite_eq_left hj] using ha j hj) hder hs.main
    (fun j _ s ht ↦ by
      dsimp only [P]
      split
      · exact hp j ‹_› s ht
      · exact hr s ht) hstep
    (fun s ht ↦ by simpa only [Y, ite_eq_right (lt_irrefl D.m)] using hu s ht)
  intro t ht j hj
  simpa only [Y, ite_eq_left hj] using hall j hj t ht

/-- Safety depends on actual execution, independently of the supremum.
Require the rows along the supplied path without first assuming that
this path stays in the very set under consideration. -/
theorem Regular.safe_on_of_le (hreg : Regular S A D) (hm : 0 < D.m)
    (haux : ∀ j, j + 1 < D.m →
      A.IsHOCBFWith (D.p j ∘ Prod.snd) (D.β j) (D.m - (j + 1)) a)
    (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D row t (y t) (r t))
    (hle : ∀ t ∈ Icc a d, row (y t) (r t) (k (t, y t)) ≤ value S A D (y t) (r t) (k (t, y t))) :
    ∀ t ∈ Icc a d, y t ∈ safe S A D t := by
  have hz := aux_on_of_chains haux hs hx ha.2 (fun s hst ↦ (hu s hst).1)
  have hp : ∀ j, j + 1 < D.m → ∀ s ∈ Icc a d, 0 ≤ D.p j (y s).2 :=
    fun j hj s hst ↦ mem_hocbfRegion_iff.mp (hz s hst j hj) 0 (by omega)
  exact fun s hst ↦ ⟨hreg.region_on hm hs hx ha.1 hp hr
    (fun t ht ↦ (hu t ht).2.trans (hle t ht)) s hst, hz s hst⟩

/-- A certified implementation can underestimate the true row on the executed path. -/
theorem IsPACBFWith.mem_on_of_le (h : IsPACBFWith S A D row a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D row t (y t) (r t))
    (hle : ∀ t ∈ Icc a d, row (y t) (r t) (k (t, y t)) ≤ value S A D (y t) (r t) (k (t, y t))) :
    ∀ t ∈ Icc a d, y t ∈ safe S A D t :=
  hreg.safe_on_of_le h.degree.pos h.aux hs hx ha hr hu hle

/-- Theorem 6.1 on a finite interval. The implementation uses the same pair
of decisions for (6.11) and the actual last inequality. -/
theorem IsPACBFWith.mem_on (h : IsPACBFWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    ∀ t ∈ Icc a d, y t ∈ safe S A D t :=
  h.mem_on_of_le hreg hs hx ha hr hu (fun _ _ ↦ le_rfl)

/-- Theorem 6.1 on the ray. This quantifies over solutions, without
assuming that a supremum supplies a controller or that solutions exist. -/
theorem IsPACBFWith.forwardInvariant (h : IsPACBFWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D) (hr : ∀ t ≥ a, 0 ≤ r t)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) a := by
  intro x hx ha s hst
  exact h.mem_on hreg hs (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun t ht ↦ hr t ht.1) (fun t ht ↦ hu x hx ha t ht.1) s (right_mem_Icc.mpr hst)

/-- All nonnegative terminal parameters in Definition 6.1 reduce to the
zero parameter for the *same* admissible decision set on the intersection.
The implication holds even when no maximizer exists. -/
theorem sup_all_iff_zero (hm : 0 < D.m) {z : E × Z} (hz : z ∈ region S A D)
    (hg : ClassKOn (D.α (D.m - 1)) (Ici 0)) :
    (∀ c : ℝ, 0 ≤ c → (0 : EReal) ≤
      ⨆ w : decisions S A D t z.2, (value S A D z c w : EReal)) ↔
    (0 : EReal) ≤ ⨆ w : decisions S A D t z.2, (value S A D z 0 w : EReal) := by
  refine ⟨fun h ↦ h 0 le_rfl, fun h c hc ↦ h.trans (iSup_mono fun w ↦ ?_)⟩
  have hn := hz (D.m - 1) (by omega)
  have hg' := hg.increasing.monotoneOn (show (0 : ℝ) ∈ Ici 0 from le_rfl) (mem_Ici.mpr hn) hn
  rw [hg.zero] at hg'
  exact EReal.coe_le_coe_iff.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hg'))

/-- Projection is along the particular joint solution, with its auxiliary
history supplied to the physical feedback. No arbitrary auxiliary initial
state is inferred from membership of x alone in C₁. -/
theorem IsPACBFWith.project_on (h : IsPACBFWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    IsSolutionOn (S.closedLoop (liftedInput (ContinuousLinearMap.id ℝ U) 0 k y))
        (fun s ↦ (y s).1) (Icc a d) ∧
    ∀ t ∈ Icc a d, 0 ≤ D.b (y t).1 ∧ ∀ j, j + 1 < D.m → 0 ≤ D.p j (y t).2 :=
  ⟨solutionOn_augment_fst (A := A) (Un := S.inputs) (hUn := S.closed_inputs) hx,
    fun s ht ↦ safe_outputs h.degree.pos (h.mem_on hreg hs hx ha hr hu s ht)⟩

/-- Apply Theorem 6.1 using (6.14) or another implemented row. It suffices
to bound that row by the actual derivative on the decisions executed
along safe-start solutions. No maximizer or solution is postulated. -/
theorem IsPACBFWith.forwardInvariant_of_le (h : IsPACBFWith S A D row a)
    (hreg : Regular S A D) (hs : Signs D) (hr : ∀ t ≥ a, 0 ≤ r t)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D row t (y t) (r t))
    (hle : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, row (y t) (r t) (k (t, y t)) ≤ value S A D (y t) (r t) (k (t, y t))) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) a := by
  intro x hx ha s hst
  exact h.mem_on_of_le hreg hs (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun t ht ↦ hr t ht.1) (fun t ht ↦ hu x hx ha t ht.1)
    (fun t ht ↦ hle x hx ha t ht.1) s (right_mem_Icc.mpr hst)

/-- The displayed formula (6.14) suffices if its O term and input
coefficients agree with the derivatives in the joint system. -/
theorem IsBookPACBFWith.forwardInvariant {O : E × Z → ℝ} (h : IsBookPACBFWith S A D O a)
    (hreg : Regular S A D) (hs : Signs D)
    (hO : ∀ z, O z = remainder S A D z)
    (hrow : ∀ z w, leadingInput S A D z w = (joint S A).lieG (psi S A D (D.m - 1)) z w)
    (hr : ∀ t ≥ a, 0 ≤ r t)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D (printed S A D O) t (y t) (r t)) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) a := by
  refine IsPACBFWith.forwardInvariant_of_le h hreg hs hr hu ?_
  intro x _ _ t _
  exact le_of_eq ((printed_eq_value_iff O (x t) (r t)).mpr ⟨hO _, hrow _⟩ _)

/-- Theorem 6.1 on a given interval with the restricted certificate. -/
theorem IsPACBFOnSafeWith.mem_on (h : IsPACBFOnSafeWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    ∀ t ∈ Icc a d, y t ∈ safe S A D t :=
  hreg.safe_on_of_le h.degree.pos h.aux hs hx ha hr hu (fun _ _ ↦ le_rfl)

/-- All safe-start solutions satisfying the actual rows remain safe. -/
theorem IsPACBFOnSafeWith.forwardInvariant (h : IsPACBFOnSafeWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D) (hr : ∀ t ≥ a, 0 ≤ r t)
    (hu : ∀ y, IsSolutionFrom ((joint S A).closedLoop k) y a → y a ∈ safe S A D a →
      ∀ t ≥ a, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    IsTimeVaryingInvariantFrom ((joint S A).closedLoop k) (safe S A D) a := by
  intro x hx ha s hst
  exact h.mem_on hreg hs (IsSolutionOn.mono (T := Ici a) hx Icc_subset_Ici_self)
    ha (fun t ht ↦ hr t ht.1) (fun t ht ↦ hu x hx ha t ht.1) s (right_mem_Icc.mpr hst)

/-- Project a restricted-certificate solution to the plant and all penalty outputs. -/
theorem IsPACBFOnSafeWith.project_on (h : IsPACBFOnSafeWith S A D (value S A D) a)
    (hreg : Regular S A D) (hs : Signs D)
    (hx : IsSolutionOn ((joint S A).closedLoop k) y (Icc a d))
    (ha : y a ∈ safe S A D a) (hr : ∀ t ∈ Icc a d, 0 ≤ r t)
    (hu : ∀ t ∈ Icc a d, k (t, y t) ∈ inputs S A D (value S A D) t (y t) (r t)) :
    IsSolutionOn (S.closedLoop (liftedInput (ContinuousLinearMap.id ℝ U) 0 k y))
        (fun s ↦ (y s).1) (Icc a d) ∧
    ∀ t ∈ Icc a d, 0 ≤ D.b (y t).1 ∧ ∀ j, j + 1 < D.m → 0 ≤ D.p j (y t).2 :=
  ⟨solutionOn_augment_fst (A := A) (Un := S.inputs) (hUn := S.closed_inputs) hx,
    fun s ht ↦ safe_outputs h.degree.pos (h.mem_on hreg hs hx ha hr hu s ht)⟩

end SafeAutonomyCBF.PACBF
