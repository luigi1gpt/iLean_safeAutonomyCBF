module

public import ILeanSafeAutonomyCBF.CLF.Basic
public import ILeanSafeAutonomyCBF.HOCBF.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow

set_option linter.style.header false

/-!
# Scalar auxiliary inputs and tracking in (6.18)–(6.20)

The hard row acts on one scalar auxiliary channel. The soft tracking row
allows a general auxiliary system, including several blocks sharing inputs.
-/

@[expose] public noncomputable section

open Set SafeAutonomyCBF.ControlAffineSystem

namespace SafeAutonomyCBF.PACBF

/-- (6.18) with full drift residual d and scalar leading coefficient g.
The lower bound in the book uses the positive branch. -/
def auxBound (d g ν : ℝ) : Prop :=
  if 0 < g then -d / g ≤ ν else if g < 0 then ν ≤ -d / g else 0 ≤ d

/-- The exact scalar row, including negative and degenerate channels. -/
theorem auxBound_iff (d g ν : ℝ) : auxBound d g ν ↔ 0 ≤ d + g * ν := by
  unfold auxBound
  rcases lt_trichotomy 0 g with hg | rfl | hg
  · rw [ite_eq_left hg, div_le_iff₀' hg, neg_le_iff_add_nonneg']
  · simp
  · rw [ite_eq_right hg.not_gt, ite_eq_left hg, le_div_iff_of_neg' hg, neg_le_iff_add_nonneg']

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

section Scalar

variable {A : ControlAffineSystem Z ℝ} {p : Z → ℝ} {β : ℕ → ℝ → ℝ} {d : ℕ} {a t : ℝ}

private theorem scalar_apply (f : ℝ →L[ℝ] ℝ) (ν : ℝ) : f ν = f 1 * ν := by
  simpa only [smul_eq_mul, mul_one, mul_comm] using f.map_smul ν (1 : ℝ)

/-- For an autonomous block of order d = m − i the HOCBF recursion supplies
all drift terms, including the gain terms. Keep the original input set. -/
theorem mem_auxInputs_iff (h : A.HasHOCBFChain (p ∘ Prod.snd) β d a)
    (ht : a ≤ t) (z : Z) (ν : ℝ) :
    ν ∈ A.hocbfInputs (p ∘ Prod.snd) β d (t, z) ↔ ν ∈ A.inputs ∧
      auxBound (A.hocbfPsi (p ∘ Prod.snd) β d (t, z))
        (A.lieG (A.iteratedLieF p (d - 1)) z 1) ν := by
  rw [mem_hocbfInputs_iff, hocbfValue, h.last t ht z, iteratedTotalF_autonomous,
    scalar_apply _ ν, auxBound_iff]
  rfl

/-- A nonzero scalar channel can attain equality with unbounded inputs.
This constructs a witness for one block only. -/
theorem auxInputs_nonempty (h : A.HasHOCBFChain (p ∘ Prod.snd) β d a)
    (hu : A.inputs = univ) (ht : a ≤ t) (z : Z) :
    (A.hocbfInputs (p ∘ Prod.snd) β d (t, z)).Nonempty := by
  let g := A.lieG (A.iteratedLieF p (d - 1)) z
  have hg : g 1 ≠ 0 := by
    intro he
    apply h.last_ne_zero ht z
    rw [h.last t ht z, iteratedTotalF_autonomous]
    change g = 0
    apply ContinuousLinearMap.ext
    intro ν
    rw [scalar_apply g ν, he, zero_mul]
    rfl
  let r := A.hocbfPsi (p ∘ Prod.snd) β d (t, z)
  refine ⟨-r / g 1, (mem_auxInputs_iff h ht z _).mpr ⟨hu.symm ▸ mem_univ _, ?_⟩⟩
  rw [auxBound_iff, mul_div_cancel₀ _ hg, add_neg_cancel]

end Scalar

variable {n : ℕ}

/-- (6.19) for d = m − i = n + 1 auxiliary coordinates, numbered from zero.
For d = 1 the direct target is p*. For d = 2 only the position error enters.
For d ≥ 3 use all lower coordinates. The formula itself allows arbitrary
gains. A choice of stabilizing gains is a separate design condition. -/
def trackingTarget (π : Fin (n + 1) → Z → ℝ) (k : Fin n → ℝ) (pStar : ℝ) (z : Z) : ℝ :=
  if n = 0 then pStar else
    -∑ j : Fin n, k j * (π j.castSucc z - if j.val = 0 then pStar else 0)

/-- Tracking error of the last coordinate, including direct tracking at i = m − 1. -/
def trackingError (π : Fin (n + 1) → Z → ℝ) (k : Fin n → ℝ) (pStar : ℝ) (z : Z) : ℝ :=
  π (Fin.last n) z - trackingTarget π k pStar z

/-- Smoothness of all coordinates suffices to differentiate the state-dependent target. -/
theorem differentiableAt_trackingError {π : Fin (n + 1) → Z → ℝ} {z : Z}
    (hπ : ∀ j, DifferentiableAt ℝ (π j) z) (k : Fin n → ℝ) (pStar : ℝ) :
    DifferentiableAt ℝ (trackingError π k pStar) z := by
  unfold trackingError trackingTarget
  apply (hπ _).sub
  by_cases hn : n = 0
  · simp only [ite_eq_left hn]
    exact differentiableAt_const _
  simp only [ite_eq_right hn]
  exact (DifferentiableAt.fun_sum fun j _ ↦
    ((hπ j.castSucc).sub (differentiableAt_const _)).const_mul (k j)).neg

/-- Candidate Vᵢ in (6.20), without assuming positive definiteness on the full state. -/
def trackingCLF (e : Z → ℝ) (z : Z) : ℝ := e z ^ 2

variable (A : ControlAffineSystem Z V) {e : Z → ℝ} {z : Z}

private theorem tracking_deriv (he : DifferentiableAt ℝ e z) (w : Z) :
    fderiv ℝ (trackingCLF e) z w = 2 * e z * fderiv ℝ e z w := by
  unfold trackingCLF
  rw [(he.hasFDerivAt.pow 2).fderiv]
  simp [two_smul, two_mul]

/-- (6.20) compares this expression to δ. The derivative includes the
variation of the target through the entire error e. -/
theorem trackingCLF_value (he : DifferentiableAt ℝ e z) (ε : ℝ) (ν : V) :
    A.clfValue (trackingCLF e) ε z ν =
      2 * e z * (A.lieF e z + A.lieG e z ν) + ε * e z ^ 2 := by
  unfold clfValue lieF lieG
  rw [ContinuousLinearMap.comp_apply, tracking_deriv he, tracking_deriv he,
    ContinuousLinearMap.comp_apply, mul_add]
  rfl

/-- The squared error loses its input coefficient at exact tracking,
even when the underlying error has relative degree one. -/
theorem trackingCLF_lieG_eq_zero_iff (he : DifferentiableAt ℝ e z) :
    A.lieG (trackingCLF e) z = 0 ↔ e z = 0 ∨ A.lieG e z = 0 := by
  have hν (ν : V) : A.lieG (trackingCLF e) z ν = 2 * e z * A.lieG e z ν :=
    tracking_deriv he _
  constructor
  · intro h
    by_cases hz : e z = 0
    · exact Or.inl hz
    right
    ext ν
    exact (mul_eq_zero.mp ((hν ν).symm.trans (DFunLike.congr_fun h ν))).resolve_left
      (mul_ne_zero two_ne_zero hz)
  · intro h
    ext ν
    rw [hν]
    rcases h with h | h <;> simp [h]

/-- The Lie derivative in (6.20) is the actual derivative on an existing trajectory. -/
theorem trackingCLF_hasDerivWithinAt {x : ℝ → Z} {T : Set ℝ} {t : ℝ} {k : ℝ × Z → V}
    (hx : IsSolutionOn (A.closedLoop k) x T) (ht : t ∈ T)
    (he : DifferentiableAt ℝ e (x t)) (ε : ℝ) :
    HasDerivWithinAt (trackingCLF e ∘ x)
      (A.clfValue (trackingCLF e) ε (x t) (k (t, x t)) - ε * trackingCLF e (x t)) T t := by
  rw [clfValue, add_sub_cancel_right]
  exact hasDerivWithinAt_output hx ht (he.hasFDerivAt.pow 2).differentiableAt

/-- For residual r in (6.20), the least squared slack is attained at max 0 r.
With a free slack the row always has a witness, regardless of the target. -/
theorem exists_trackingSlack_iff (r B : ℝ) :
    (∃ δ : ℝ, r ≤ δ ∧ δ ^ 2 ≤ B) ↔ (max 0 r) ^ 2 ≤ B := by
  constructor
  · rintro ⟨δ, hr, hb⟩
    apply le_trans _ hb
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (le_max_left 0 r)]
    exact max_le (abs_nonneg _) (hr.trans (le_abs_self _))
  · exact fun h ↦ ⟨max 0 r, le_max_right _ _, h⟩

end SafeAutonomyCBF.PACBF
