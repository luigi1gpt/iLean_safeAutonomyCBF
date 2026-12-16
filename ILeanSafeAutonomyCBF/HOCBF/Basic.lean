module

public import ILeanSafeAutonomyCBF.Dynamics.TimeVaryingRelativeDegree
public import ILeanSafeAutonomyCBF.HOCBF.HOBF
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option linter.style.header false

/-!
# High order control barrier functions via the full derivative

The lower levels are generated along the drift. Their vanishing input
coefficients are checked separately. Only the last derivative uses a
control value. See HOCBF.Book for the literal spatial plus time expansion.
-/

@[expose] public noncomputable section

open Set

namespace SafeAutonomyCBF.ControlAffineSystem

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The recursion (3.3) along (1, f), with gains numbered from zero. -/
def hocbfPsi (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ) :
    ℕ → ℝ × E → ℝ := hobfPsi S.timeDrift b α

/-- Time-dependent intersection from (3.4), testing levels 0 through m − 1. -/
def hocbfRegion (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) : ℝ → Set E := hobfIntersection S.timeDrift b α m

/-- The actual last level from the full derivative, including the applied input. -/
def hocbfValue (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E) (u : U) : ℝ :=
  S.hocbfPsi b α m p + S.timeLieG (S.hocbfPsi b α (m - 1)) p u

/-- Version of (3.7) using the full derivative. -/
def hocbfInputs (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (α : ℕ → ℝ → ℝ)
    (m : ℕ) (p : ℝ × E) : Set U := {u ∈ S.inputs | 0 ≤ S.hocbfValue b α m p u}

/-- Common hypotheses for both versions of Definition 3.3. The degree is
uniform on the time ray times the state space. Require differentiability
where derivatives are taken, and check input coefficients of the gain
recursion as well as the raw drift iterates. -/
structure HasHOCBFChain (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop where
  degree : S.HasTimeRelativeDegreeOn b (Ici a ×ˢ univ) m
  smooth : ∀ t ≥ a, ∀ z, ContDiffAt ℝ m b (t, z)
  gain : ∀ i < m,
    (∃ d, IsClassK (α i) d ∧ DifferentiableOn ℝ (α i) (Ico 0 d) ∧
      ∀ t ≥ a, ∀ z, S.hocbfPsi b α i (t, z) < d) ∨
    (ClassKOn (α i) (Ici 0) ∧ DifferentiableOn ℝ (α i) (Ici 0))
  regular : ∀ i < m, ∀ t ≥ a, ∀ z, DifferentiableAt ℝ (S.hocbfPsi b α i) (t, z)
  lower : ∀ i, i + 1 < m → ∀ t ≥ a, ∀ z, S.timeLieG (S.hocbfPsi b α i) (t, z) = 0
  last : ∀ t ≥ a, ∀ z, S.timeLieG (S.hocbfPsi b α (m - 1)) (t, z) =
    S.timeLieG (S.iteratedTotalF b (m - 1)) (t, z)

/-- Definition 3.3 with the recursive last derivative. A supremum need
not be attained. Its input domain is the original admissible set. -/
structure IsHOCBFWith (S : ControlAffineSystem E U) (b : ℝ × E → ℝ)
    (α : ℕ → ℝ → ℝ) (m : ℕ) (a : ℝ) : Prop where
  chain : S.HasHOCBFChain b α m a
  sup_nonneg : ∀ t ≥ a, ∀ z ∈ S.hocbfRegion b α m t, (0 : EReal) ≤
    ⨆ u : S.inputs, (S.hocbfValue b α m (t, z) u : EReal)

/-- Existence of gains for the recursive HOCBF condition. -/
def IsHOCBF (S : ControlAffineSystem E U) (b : ℝ × E → ℝ) (m : ℕ) (a : ℝ) : Prop :=
  ∃ α, S.IsHOCBFWith b α m a

variable {S : ControlAffineSystem E U} {b : ℝ × E → ℝ} {α : ℕ → ℝ → ℝ}
  {i m : ℕ} {a t : ℝ} {z : E} {p : ℝ × E} {u : U}

/-- Start at the specified output. -/
@[simp] theorem hocbfPsi_zero : S.hocbfPsi b α 0 = b := rfl

/-- Take a full space-time derivative along the drift before adding the gain. -/
theorem hocbfPsi_succ : S.hocbfPsi b α (i + 1) =
    fun p ↦ totalDerivative S.timeDrift (S.hocbfPsi b α i) p + α i (S.hocbfPsi b α i p) := rfl

/-- All constrained levels use the same gain witnesses. -/
theorem mem_hocbfRegion_iff :
    z ∈ S.hocbfRegion b α m t ↔ ∀ i < m, 0 ≤ S.hocbfPsi b α i (t, z) := Iff.rfl

/-- The corrected admissibility test at one point. -/
theorem mem_hocbfInputs_iff :
    u ∈ S.hocbfInputs b α m p ↔ u ∈ S.inputs ∧ 0 ≤ S.hocbfValue b α m p u := Iff.rfl

/-- The last input row is nonzero, in particular on the zero level of b. -/
theorem HasHOCBFChain.last_ne_zero (h : S.HasHOCBFChain b α m a) (ht : a ≤ t) (z : E) :
    S.timeLieG (S.hocbfPsi b α (m - 1)) (t, z) ≠ 0 := by
  rw [h.last t ht z]
  exact h.degree.leading _ ⟨ht, mem_univ z⟩

/-- An actual admissible choice witnesses the extended-real supremum condition. -/
theorem isHOCBFWith_of_inputs (h : S.HasHOCBFChain b α m a)
    (hchoose : ∀ t ≥ a, ∀ z ∈ S.hocbfRegion b α m t, ∃ u, u ∈ S.hocbfInputs b α m (t, z)) :
    S.IsHOCBFWith b α m a := by
  refine ⟨h, fun t ht z hz ↦ ?_⟩
  obtain ⟨u, hu, hv⟩ := hchoose t ht z hz
  exact le_iSup_of_le (⟨u, hu⟩ : S.inputs) (EReal.coe_nonneg.mpr hv)

/-- Compactness closes the gap between a nonnegative supremum and an
admissible maximizer. No regularity of a choice across states follows. -/
theorem IsHOCBFWith.exists_isMaxOn (h : S.IsHOCBFWith b α m a) (hc : IsCompact S.inputs)
    (ht : a ≤ t) (hz : z ∈ S.hocbfRegion b α m t) :
    ∃ u ∈ S.hocbfInputs b α m (t, z), IsMaxOn (S.hocbfValue b α m (t, z)) S.inputs u := by
  have hs := h.sup_nonneg t ht z hz
  obtain ⟨w, _⟩ := lt_iSup_iff.mp (EReal.bot_lt_zero.trans_le hs)
  have hcont : Continuous (S.hocbfValue b α m (t, z)) :=
    continuous_const.add (S.timeLieG _ _).continuous
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn ⟨w, w.property⟩ hcont.continuousOn
  exact ⟨u, ⟨hu, EReal.coe_nonneg.mp
    (hs.trans (iSup_le fun v : S.inputs ↦
      EReal.coe_le_coe_iff.mpr (isMaxOn_iff.mp hm v v.property)))⟩, hm⟩

/-- A sufficient way to check the input rows in HasHOCBFChain. A differentiable
correction depending only on the earlier full drift iterates cannot change
the row at level i. The representation is needed only on the fixed time slice. -/
theorem HasTimeRelativeDegreeOn.row_of_lower_terms {D : Set (ℝ × E)}
    (h : S.HasTimeRelativeDegreeOn b D m) (hp : (t, z) ∈ D) (hi : i < m)
    (φ : (Fin i → ℝ) → ℝ) (hd : DifferentiableAt ℝ φ
      (fun j ↦ S.iteratedTotalF b j.val (t, z)))
    (he : (fun w ↦ S.hocbfPsi b α i (t, w)) =
      fun w ↦ S.iteratedTotalF b i (t, w) + φ (fun j ↦ S.iteratedTotalF b j.val (t, w))) :
    S.timeLieG (S.hocbfPsi b α i) (t, z) = S.timeLieG (S.iteratedTotalF b i) (t, z) := by
  let Y : E → Fin i → ℝ := fun w j ↦ S.iteratedTotalF b j.val (t, w)
  have hs (j : ℕ) (hj : j < m) :
      DifferentiableAt ℝ (fun w ↦ S.iteratedTotalF b j (t, w)) z :=
    ((h.smooth j hj _ hp).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).differentiableAt
  have hy : DifferentiableAt ℝ Y z :=
    differentiableAt_pi.mpr fun j ↦ hs j.val (j.isLt.trans hi)
  have he' : (fun w ↦ S.hocbfPsi b α i (t, w)) =
      (fun w ↦ S.iteratedTotalF b i (t, w)) + φ ∘ Y := he
  ext u
  have hz : fderiv ℝ Y z (S.g z u) = 0 := by
    funext j
    have hj := h.lower j.val (lt_of_le_of_lt j.isLt hi) _ hp
    have hx := DFunLike.congr_fun hj u
    change fderiv ℝ (fun w ↦ Y w j) z (S.g z u) = (0 : ℝ) at hx
    rw [fderiv_apply hy j] at hx
    exact hx
  change fderiv ℝ (fun w ↦ S.hocbfPsi b α i (t, w)) z (S.g z u) =
    fderiv ℝ (fun w ↦ S.iteratedTotalF b i (t, w)) z (S.g z u)
  rw [he', fderiv_add (hs i hi) (hd.comp z hy), fderiv_comp z hd hy,
    add_apply, ContinuousLinearMap.comp_apply, hz, map_zero, add_zero]

end SafeAutonomyCBF.ControlAffineSystem
